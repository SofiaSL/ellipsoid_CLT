import solution

import Lean.DeclarationRange
import Lean.Util.CollectAxioms

/-! Read the blueprint declarations from the elaborated Lean environment.
The caller builds the named modules before running this file. An admission
appears in the axiom list even when it is hidden several proof steps away. -/

open Lean Elab Command

private def projectModule (n : Name) : Bool :=
  [`Ellipsoid, `main, `solution, `challenge, `definitions, `tighter, `graph, `linalg, `model,
    `proof, `quantitative, `random_matrix, `roadmap].contains n.getRoot

private def moduleOf? (env : Environment) (n : Name) : Option Name := do
  return env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!

/-- Find the first displayed declarations encountered along proof or type
dependencies. Mathlib and Lean cannot import any module of this project. -/
private def firstDisplayed (env : Environment) (selected : NameSet) (root : Name) :
    CommandElabM (Array Name) := do
  let some rootDecl := env.find? root | throwError "Unknown declaration {root}"
  let mut pending := rootDecl.getUsedConstantsAsSet.toList
  let mut visited : NameSet := ({} : NameSet).insert root
  let mut found : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if visited.contains name then continue
    visited := visited.insert name
    if selected.contains name then
      found := found.insert name
      continue
    let some mod := moduleOf? env name | continue
    unless projectModule mod do continue
    let some decl := env.find? name | throwError "Cannot read {name} in {mod}"
    pending := decl.getUsedConstantsAsSet.toList ++ pending
  return found.toList.toArray.qsort Name.lt

run_cmd do
  let some input ← IO.getEnv "ELLIPSOID_BLUEPRINT_NAMES" | throwError "Missing declaration list"
  let some output ← IO.getEnv "ELLIPSOID_BLUEPRINT_AUDIT" | throwError "Missing output path"
  let raw ← IO.FS.readFile input
  let names := (raw.splitOn "\n").map (fun s => s.trimAscii.toString.toName)
    |>.filter fun n => !n.isAnonymous
  let selected : NameSet := .ofList names
  let env := (← getEnv).setExporting false
  let mut rows := #[]
  for name in names do
    let some decl := env.find? name | throwError "Unknown blueprint declaration {name}"
    let some mod := moduleOf? env name | throwError "Missing source module for {name}"
    let axioms ← collectAxioms name
    let deps ← firstDisplayed env selected name
    let ranges ← findDeclarationRanges? name
    let type ← liftTermElabM <| Meta.ppExpr decl.type
    rows := rows.push <| Json.mkObj [
      ("name", toJson name.toString), ("module", toJson mod.toString),
      ("type", toJson (toString type)), ("axioms", toJson (axioms.map Name.toString)),
      ("dependencies", toJson (deps.map Name.toString)),
      ("line", toJson (ranges.map (·.range.pos.line))),
      ("endLine", toJson (ranges.map (·.range.endPos.line)))]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut audited := 0
  let mut dependent := 0
  let mut direct := #[]
  for (name, decl) in env.constants.toList do
    let some mod := moduleOf? env name | continue
    unless projectModule mod do continue
    audited := audited + 1
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun ax => !allowed.contains ax
    if forbidden.isEmpty then continue
    dependent := dependent + 1
    let used := decl.getUsedConstantsAsSet
    if forbidden.any (fun ax => ax == name || used.contains ax) then
      direct := direct.push name.toString
  let modules := env.header.moduleNames.filter projectModule
  IO.FS.writeFile output (Json.mkObj [
    ("declarations", Json.arr rows), ("modules", toJson (modules.map Name.toString)),
    ("projectDeclarations", toJson audited), ("dependentDeclarations", toJson dependent),
    ("directAdmissions", toJson (direct.qsort (· < ·)))]).compress
