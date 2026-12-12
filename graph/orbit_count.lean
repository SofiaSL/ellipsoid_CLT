import graph.embedded_chain
import graph.outgoing

/-!
# Orbit count

This module collects the following parts, each in its own section:

- `reconstruction`: Reconstruction from the outgoing orientations
- `orbit_count`: The concrete cactus orbit bound
-/

/-! ## `reconstruction` -/

section

/-!
# Reconstruction from the outgoing orientations

The rooted graph and one ordered outgoing port at each square determine its
entire ordered square tree and every vertex of its embedding. This is the
injectivity statement behind the orientation count: graph symmetries are
counted together with derivations, rather than discarded by assuming that
the ordered derivation itself is intrinsic.
-/

namespace EllipsoidFitting.Graph.SquareTree
open BipartiteShape

/-- Two embedded ordered trees choose the same first descendant port at
every common square of the ambient graph. -/
def PortAgreement {G : BipartiteShape} {t u : SquareTree}
    (e : PieceEmbedding t.encode.toShape G) (f : PieceEmbedding u.encode.toShape G) : Prop :=
  ∀ a b, e.square a = f.square b →
    e.circle (outgoingAssignment t a).first = f.circle (outgoingAssignment u b).first

theorem PortAgreement.firstCircle {G : BipartiteShape} {t u : SquareTree}
    {e : PieceEmbedding t.encode.toShape G} {f : PieceEmbedding u.encode.toShape G}
    (h : PortAgreement e f) (hr : e.square t.root = f.square u.root) :
    e.circle t.firstCircle = f.circle u.firstCircle := by
  simpa only [outgoingAssignment_root_firstCircle] using h t.root u.root hr

theorem PortAgreement.child {G : BipartiteShape} {ts us : List SquareTree}
    {hts : ts ≠ []} {hus : us ≠ []}
    {e : PieceEmbedding (SquareTree.node ts : SquareTree).encode.toShape G}
    {f : PieceEmbedding (SquareTree.node us : SquareTree).encode.toShape G}
    (h : PortAgreement e f) {p q : EmbeddedPiece G}
    (hp : p ∈ nodePieces ts hts e) (hq : q ∈ nodePieces us hus f) :
    PortAgreement p.2 q.2 := by
  intro a b hab
  obtain ⟨a', ha', hc⟩ := nodePieces_outgoing_first ts hts e p hp a
  obtain ⟨b', hb', hd⟩ := nodePieces_outgoing_first us hus f q hq b
  exact hc.trans ((h a' b' (ha'.symm.trans (hab.trans hb'))).trans hd.symm)

private theorem list_eq_of_signatures {α β : Type*} (signature : α → β)
    (ps qs : List α) (he : ps.map signature = qs.map signature)
    (hunique : ∀ p ∈ ps, ∀ q ∈ qs, signature p = signature q → p = q) : ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs => simp at he
  | cons p ps ih =>
    cases qs with
    | nil => simp at he
    | cons q qs =>
      have hh := List.cons.inj he
      have hpq := hunique p (by simp) q (by simp) hh.1
      have htail := ih qs hh.2 (fun p hp q hq =>
        hunique p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
      rw [hpq, htail]

private theorem leafPiece_ext {G : BipartiteShape}
    {e f : PieceEmbedding (SquareTree.node [] : SquareTree).encode.toShape G}
    (hs : e.square (SquareTree.node []).root = f.square (SquareTree.node []).root)
    (hl : e.circle (SquareTree.node [] : SquareTree).encode.toShape.left =
      f.circle (SquareTree.node [] : SquareTree).encode.toShape.left)
    (hr : e.circle (SquareTree.node [] : SquareTree).encode.toShape.right =
      f.circle (SquareTree.node [] : SquareTree).encode.toShape.right)
    (hc : e.circle (SquareTree.node []).firstCircle = f.circle (SquareTree.node []).firstCircle) : e = f := by
  apply PieceEmbedding.ext
  · intro a
    have ha : a = (SquareTree.node [] : SquareTree).root := by
      apply Fin.ext
      change (a : ℕ) = 0
      have := a.isLt
      change (a : ℕ) < 1 at this
      omega
    simpa only [ha] using hs
  · intro c
    have hb : (c : ℕ) < 3 := c.isLt
    have hcases : c = (SquareTree.node [] : SquareTree).encode.toShape.left ∨
        c = (SquareTree.node [] : SquareTree).encode.toShape.right ∨ c = (SquareTree.node [] : SquareTree).firstCircle := by
      by_cases h0 : (c : ℕ) = 0
      · exact Or.inl (Fin.ext h0)
      by_cases h1 : (c : ℕ) = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by change (c : ℕ) = 2; omega)))
    rcases hcases with rfl | rfl | rfl
    · exact hl
    · exact hr
    · exact hc

/-- A graph realization together with its outgoing orientations reconstructs
the ordered tree and its complete vertex embedding uniquely. -/
theorem embeddedPiece_unique {G : BipartiteShape}
    (hcol : G.H1NeighborsUnique) (hp : G.ParentPairs)
    (t u : SquareTree) (e : PieceEmbedding t.encode.toShape G)
    (f : PieceEmbedding u.encode.toShape G)
    (hroot : e.square t.root = f.square u.root)
    (hleft : e.circle t.encode.toShape.left = f.circle u.encode.toShape.left)
    (hright : e.circle t.encode.toShape.right = f.circle u.encode.toShape.right)
    (hports : PortAgreement e f) :
    (⟨t, e⟩ : EmbeddedPiece G) = ⟨u, f⟩ := by
  have hfirst := hports.firstCircle hroot
  cases t with
  | node ts =>
    cases u with
    | node us =>
      have hindex : (if ts = [] then 2 else 1 : ℕ) = if us = [] then 2 else 1 := by
        rw [← root_first_index ts, ← root_first_index us, ← e.edge, ← f.edge, hroot, hfirst]
      by_cases hts : ts = []
      · subst ts
        have hus : us = [] := by split_ifs at hindex <;> simp_all
        subst us
        have he := leafPiece_ext hroot hleft hright hfirst
        subst f
        rfl
      have hus : us ≠ [] := by intro hu; subst us; simp [hts] at hindex
      have hsig := nodePieces_signatures_unique hcol hp ts us hts hus e f hroot hfirst
      have hpieces : nodePieces ts hts e = nodePieces us hus f := by
        apply list_eq_of_signatures pieceSignature _ _ hsig
        intro p hpmem q hqmem hpsig
        have hs : p.2.square p.1.root = q.2.square q.1.root := congrArg Prod.fst hpsig
        have hl : p.2.circle p.1.encode.toShape.left = q.2.circle q.1.encode.toShape.left :=
          congrArg (fun x => x.2.1) hpsig
        have hr : p.2.circle p.1.encode.toShape.right = q.2.circle q.1.encode.toShape.right :=
          congrArg (fun x => x.2.2) hpsig
        exact embeddedPiece_unique hcol hp p.1 q.1 p.2 q.2 hs hl hr (hports.child hpmem hqmem)
      have htsus := congrArg (List.map Sigma.fst) hpieces
      simp only [nodePieces_sources] at htsus
      subst us
      have he : e = f := by
        cases ts with
        | nil => contradiction
        | cons t ts =>
          apply FramedShape.wrapPiece_ext (chainFrame (t :: ts)) hroot hleft hright
          exact chainPieces_injective (t :: ts) (by simp) hpieces
      subst f
      rfl
termination_by t.size
decreasing_by
  subst t
  apply size_lt_parent
  have hmem := List.mem_map_of_mem (f := Sigma.fst) hpmem
  simpa only [nodePieces_sources] using hmem

/-! ### Injecting ordered graph realizations into local orientations -/

theorem iso_preserves_root {t u : SquareTree}
    (e : Iso t.encode.toShape u.encode.toShape) : e.square t.root = u.root := by
  have he := e.edge t.root t.encode.toShape.left
  rw [e.left] at he
  change u.encode.edge (e.square t.root).val 0 = t.encode.edge 0 0 at he
  rw [(encode_rootedBoundary u _).1, (encode_rootedBoundary t 0).1] at he
  simp only [ite_true] at he
  have hz : (e.square t.root).val = 0 := by
    by_contra h
    simp at he
    exact h he
  exact Fin.ext hz

/-- An ordered tree together with an actual boundary-preserving realization
in a fixed graph. Both tree multiplicities and graph automorphisms are kept. -/
def Realization (G : BipartiteShape) := Σ t : SquareTree, Iso t.encode.toShape G

def Realization.toPiece {G : BipartiteShape} (r : Realization G) : EmbeddedPiece G :=
  ⟨r.1, PieceEmbedding.ofIso r.2⟩

theorem Realization.toPiece_injective {G : BipartiteShape} :
    Function.Injective (@Realization.toPiece G) := by
  rintro ⟨t, e⟩ ⟨u, f⟩ h
  have htu : t = u := congrArg Sigma.fst h
  subst u
  have hef : PieceEmbedding.ofIso e = PieceEmbedding.ofIso f := eq_of_heq (Sigma.mk.inj h).2
  have hiso : e = f := by
    apply Iso.ext
    · apply Equiv.ext
      intro a
      exact congrArg (fun p => p.square a) hef
    · apply Equiv.ext
      intro c
      exact congrArg (fun p => p.circle c) hef
  subst f
  rfl

/-- The first outgoing port induced at each ambient square. -/
def Realization.firstPorts {G : BipartiteShape} (r : Realization G) :
    Fin G.squares → Fin G.circles := fun a =>
  r.2.circle (outgoingAssignment r.1 (r.2.square.symm a)).first

/-- Every induced port is one of the two intrinsic outgoing choices. -/
theorem Realization.firstPorts_mem {G : BipartiteShape} (r : Realization G)
    (p : ∀ a, OutgoingPair G a) (a : Fin G.squares) :
    r.firstPorts a = (p a).first ∨ r.firstPorts a = (p a).second := by
  let e := PieceEmbedding.ofIso r.2
  let b := r.2.square.symm a
  let q := e.toEmbedding.mapOutgoingPair e.rowSurjective b (e.exterior_iff b)
    (outgoingAssignment r.1 b)
  have hh := (p (r.2.square b)).eq_or_swap q
  have hq : q.first = r.firstPorts a := rfl
  have hab : r.2.square b = a := r.2.square.apply_symm_apply a
  rcases hh with hh | hh
  · exact Or.inl (hq.symm.trans (hh.1.trans (congrArg (fun x => (p x).first) hab)))
  · exact Or.inr (hq.symm.trans (hh.1.trans (congrArg (fun x => (p x).second) hab)))

/-- Choosing the outgoing orientation at each square encodes every ordered
realization injectively, including its concrete graph isomorphism.

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem Realization.firstPorts_injective {G : BipartiteShape}
    (hcol : G.H1NeighborsUnique) (hp : G.ParentPairs) :
    Function.Injective (@Realization.firstPorts G) := by
  rintro ⟨t, e⟩ ⟨u, f⟩ h
  apply Realization.toPiece_injective
  have hroot : e.square t.root = f.square u.root := by
    have he := iso_preserves_root (e.trans f.symm)
    have hh := congrArg f.square he
    simpa only [Iso.trans, Iso.symm, Equiv.trans_apply, Equiv.apply_symm_apply] using hh
  apply embeddedPiece_unique hcol hp t u (PieceEmbedding.ofIso e) (PieceEmbedding.ofIso f)
    hroot (e.left.trans f.left.symm) (e.right.trans f.right.symm)
  intro a b hab
  change e.square a = f.square b at hab
  have hh := congrFun h (e.square a)
  change e.circle (outgoingAssignment t (e.square.symm (e.square a))).first =
    f.circle (outgoingAssignment u (f.square.symm (e.square a))).first at hh
  rw [e.square.symm_apply_apply] at hh
  rw [hab, f.square.symm_apply_apply] at hh
  exact hh

end EllipsoidFitting.Graph.SquareTree

end

/-! ## `orbit_count` -/

section

/-!
# The concrete cactus orbit bound

An ordered proper derivation together with a graph isomorphism is injected
into the outgoing orientation profile of the fixed target cactus. Repeated
leaf ports contribute one choice, so the Hermite-two normalization cancels
exactly against the missing binary orientation choices.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative BipartiteShape

namespace SquareTree

def Realization.profile {G : BipartiteShape} (p : ∀ a, OutgoingPair G a)
    (r : Realization G) : OutgoingProfile p := fun a =>
  ⟨r.firstPorts a, r.firstPorts_mem p a⟩

theorem Realization.profile_injective {G : BipartiteShape}
    (hcol : G.H1NeighborsUnique) (hp : G.ParentPairs) (p : ∀ a, OutgoingPair G a) :
    Function.Injective (Realization.profile p) := by
  intro r s hrs
  apply Realization.firstPorts_injective hcol hp
  funext a
  exact congrArg Subtype.val (congrFun hrs a)

private def framedIsoCast {τ σ : FramedShape} {G : BipartiteShape}
    (h : τ = σ) (e : Iso τ.toShape G) : Iso σ.toShape G := h ▸ e

private theorem framedIsoCast_injective {τ σ : FramedShape} {G : BipartiteShape}
    (h : τ = σ) : Function.Injective (@framedIsoCast τ σ G h) := by
  cases h
  exact fun _ _ he => he

/-- Re-express a graph isomorphism using the ordinary square expansion. -/
def realizationOfDerivation {G : BipartiteShape} (t : DerivationTree)
    (e : Iso (Cactus.encode t).toShape G) : Realization G :=
  ⟨expand t, framedIsoCast (encode_expand t).symm e⟩

theorem realizationOfDerivation_injective {G : BipartiteShape}
    {α : Type*} (f : α → DerivationTree) (hf : Function.Injective f)
    (hp : ∀ a, Cactus.Proper (f a)) :
    Function.Injective (fun p : Σ a, Iso (Cactus.encode (f a)).toShape G =>
      realizationOfDerivation (f p.1) p.2) := by
  rintro ⟨a, e⟩ ⟨b, g⟩ h
  have he : expand (f a) = expand (f b) := congrArg Sigma.fst h
  have hab : a = b := hf (expand_injective_on_proper (hp a) (hp b) he)
  subst b
  have hiso : e = g := by
    have hh := eq_of_heq (Sigma.mk.inj h).2
    dsimp only [realizationOfDerivation] at hh
    exact framedIsoCast_injective (encode_expand (f a)).symm hh
  subst g
  rfl

end SquareTree

namespace Cactus

/-- The graph-isomorphism row count, with its exact terminal Hermite factor,
is bounded by one binary choice per derivation square. -/
theorem proper_family_iso_count {α : Type*} [Fintype α]
    (t : DerivationTree) (f : α → DerivationTree) (hf : Function.Injective f)
    (hp : ∀ a, Proper (f a)) :
    (∑ a, Fintype.card (Iso (encode (f a)).toShape (encode t).toShape)) *
      2 ^ t.leafCount ≤ 2 ^ t.cost := by
  let p := outgoingAssignment t
  have hinj := (SquareTree.Realization.profile_injective
    (encode_h1NeighborsUnique t) (encode_parentPairs t) p).comp
    (SquareTree.realizationOfDerivation_injective f hf hp)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sigma] at hcard
  calc
    _ ≤ Fintype.card (OutgoingProfile p) * 2 ^ t.leafCount := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ t.cost := card_outgoingProfile_mul_leaf_factor t p

/-- The finite proper-family count in the row-sum form that bounds the
leading covariance rows (`Cactus.leadingCovariance_row_le`).

Paper: Quantitative-sharpening note §6: automorphisms and derivation fibers. -/
theorem proper_finset_iso_row_bound (t : DerivationTree) (s : Finset DerivationTree)
    (hs : ∀ u ∈ s, Proper u) :
    (∑ u ∈ s, Fintype.card (Iso (encode t).toShape (encode u).toShape) *
      2 ^ t.leafCount) ≤ 2 ^ t.cost := by
  have h := proper_family_iso_count t (fun u : s => (u : DerivationTree))
    Subtype.val_injective (fun u => hs u u.property)
  rw [Finset.sum_coe_sort s (fun u => Fintype.card (Iso (encode u).toShape (encode t).toShape)),
    Finset.sum_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Iso.card_comm]

end Cactus
end EllipsoidFitting.Graph

end
