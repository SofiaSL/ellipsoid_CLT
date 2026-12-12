import Lean
import Lean.Replay

/-!
# Replay the CLT in a Mathlib environment

Run with `lake env lean --run scripts/check_kernel.lean` after the build.
The challenge and solution use the same names for their public definitions.
Read the two modules separately, compare their interfaces and replay the
solution with its entire project import tree in the Lean kernel.
This local check assumes a trusted checkout and compiled dependencies.
-/

open Lean

private def readLocal (n : Name) : IO ModuleData := do
  let (data, _) ← readModuleData (← findOLean n)
  return data

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let result := `EllipsoidFittingChallenge.ellipsoid_threshold_CLT
  let mut pending := [`solution]
  let mut seen : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name || name.getRoot == `Mathlib || name.getRoot == `Init then continue
    unless [`Ellipsoid, `solution, `main].contains name.getRoot do
      throw <| IO.userError s!"Unexpected project dependency {name}"
    seen := seen.insert name
    let mod ← readLocal name
    for dep in mod.imports do pending := dep.module :: pending
    for c in mod.constants do
      if c.isUnsafe || c.isPartial then continue
      decls := decls.insert c.name c
  let mut compared : Nat := 0
  let mut found := false
  for c in (← readLocal `challenge).constants do
    let n := c.name
    unless (`EllipsoidFittingChallenge).isPrefixOf n do continue
    let some other := decls[n]? | throw <| IO.userError s!"Missing declaration {n}"
    unless c.type == other.type do throw <| IO.userError s!"Type mismatch at {n}"
    if n == result then found := true
    else if c.value? != other.value? then throw <| IO.userError s!"Definition mismatch at {n}"
    compared := compared + 1
  unless found do throw <| IO.userError "No CLT in the challenge"
  let math ← importModules #[{module := `Mathlib}] {}
  let checked ← math.toKernelEnv.replay decls
  unless (checked.find? result).isSome do throw <| IO.userError "Missing CLT after replay"
  IO.println s!"Matched {compared} public declarations. Kernel replay passed for {decls.size} declarations."
