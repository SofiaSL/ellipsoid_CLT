import graph.vertical.root.pair.generated.label_equiv
import graph.finite.quotient.boundary_merge

/-!
# Continuation ledger

This module collects the following parts, each in its own section:

- `class_mass`: The genuine generated minimum has its exact signed dimension power
- `pair_cut`: Exact label fiber of a source-disjoint generated two-color cut
- `circle_pair_cut`: Exact coordinate-only label fiber of a generated two-color cut
- `continuation_ledger`: The exact joint row/circle ledger of the genuine mixed word
-/

/-! ## `class_mass` -/

section

/-! # The genuine generated minimum has its exact signed dimension power

The same original matching admits at most all functions on its generated
row and circle classes. Free numerical coincidences are included. Gaussian
normalization then yields the exact aspect factor and signed deficit power;
no positivity or compulsory loss bound for that deficit is imposed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

 theorem generatedClassLabels_card_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (d m : ℕ) :
    Nat.card (GeneratedClassLabels τ k l next P d m)≤
      m^(generatedRowCount τ k l P)*d^(generatedCircleCount τ k l next P):=by
  let enc : GeneratedClassLabels τ k l next P d m →
      (Quotient (generatedRowSetoid τ k l P)→ Fin m)×
        (Quotient (generatedCircleSetoid τ k l next P)→ Fin d):=fun X=>(X.row,X.circle)
  have hi:Function.Injective enc:=by
    intro X Y h
    exact GeneratedClassLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hc:=Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,generatedRowCount,generatedCircleCount] using hc

noncomputable def generatedClassEdgeCount (τ : B→ FramedShape) (l : B→ℕ) : ℕ:=
  ∑b,((τ b).squares+2+l b)

noncomputable def generatedClassDeficit (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : ℤ:=
  2*(generatedClassEdgeCount τ l : ℤ)+1-
    (2*(generatedRowCount τ k l P : ℤ)+(generatedCircleCount τ k l next P : ℤ))

 theorem normalizedGeneratedColorWeight_aspect (E R C d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E)=
      (γ/2)^R*(d : ℝ)^(1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))):=by
  have hd0:(d : ℝ)≠0:=by exact_mod_cast hd.ne'
  have hm:(m : ℝ)=(γ/2)*(d : ℝ)^2:=by
    have hh:(m : ℝ)/(d : ℝ)^2=γ/2:=by linarith
    exact ((div_eq_iff (pow_ne_zero 2 hd0)).mp hh).trans (by ring)
  have hp:(d : ℝ)^(2*R)*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E)=
      (d : ℝ)^(1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))):=by
    calc
      _=(d : ℝ)^((2*R : ℕ) : ℤ)*(d : ℝ)^(C : ℤ)*(d : ℝ)^(-((2*E : ℕ) : ℤ)):=by
        simp only [zpow_natCast,zpow_neg,inv_pow]
      _=(d : ℝ)^(((2*R : ℕ) : ℤ)+(C : ℤ)-((2*E : ℕ) : ℤ)):=by
        rw [←zpow_add₀ hd0,←zpow_add₀ hd0]
        congr 1
      _=_:=by congr 1;push_cast;ring
  rw [hm,mul_pow,←pow_mul]
  calc
    _=(γ/2)^R*((d : ℝ)^(2*R)*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E)):=by ring
    _=_:=by rw [hp]

noncomputable def generatedClassNormalizedMass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (d m : ℕ) : ℝ:=
  (Nat.card (GeneratedClassLabels τ k l next P d m) : ℝ)*(d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)

 theorem generatedClassNormalizedMass_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    generatedClassNormalizedMass τ k l next P d m≤
      (γ/2)^(generatedRowCount τ k l P)*(d : ℝ)^(1-generatedClassDeficit τ k l next P):=by
  have hc:(Nat.card (GeneratedClassLabels τ k l next P d m) : ℝ)≤
      (m : ℝ)^(generatedRowCount τ k l P)*(d : ℝ)^(generatedCircleCount τ k l next P):=by
    exact_mod_cast generatedClassLabels_card_le τ k l next P d m
  unfold generatedClassNormalizedMass generatedClassDeficit
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _)).trans_eq
    (normalizedGeneratedColorWeight_aspect _ _ _ d m hd hcal)

 theorem sameRawNumericLabels_normalized_mass_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (Nat.card (SameRawNumericLabels τ k l next P d m) : ℝ)*
      (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)≤
        (γ/2)^(generatedRowCount τ k l P)*(d : ℝ)^(1-generatedClassDeficit τ k l next P):=by
  rw [sameRawGeneratedLabels_card]
  exact generatedClassNormalizedMass_le τ k l next P d m hd hcal

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `pair_cut` -/

section

/-! # Exact label fiber of a source-disjoint generated two-color cut

The cut is specified by actual class incidence properties. The proof
checks every original source injection and Gram/outer unequal-port
constraint. It gives a finite label equivalence, not a graph decoder or
an assumed cardinality estimate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

noncomputable def generatedGramClass (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) (b : B) (e : Fin (l b)) (u : Fin 2) :
    Quotient (generatedCircleSetoid τ k l next P) := Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩))

structure GeneratedLabelPairCut (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) where
  row : Quotient (generatedRowSetoid τ k l P)
  circle : Fin 2 ↪ Quotient (generatedCircleSetoid τ k l next P)
  sourceRow_ne : ∀ b a, generatedSourceRowClass τ k l P b a≠row
  sourceCircle_ne : ∀ b a u, generatedSourceCircleClass τ k l next P b a≠circle u
  outer_ne : ∀ b s u, Quotient.mk (generatedCircleSetoid τ k l next P)
    (Sum.inr (Sum.inl (b,s)))≠circle u
  gram_anchor : ∃ b, ∃ e : Fin (l b),
    circle 0=generatedGramClass τ k l next P b e 0 ∧ circle 1=generatedGramClass τ k l next P b e 1
  gram_pair_closed : ∀ b e,
    (∃ u, generatedGramClass τ k l next P b e 0=circle u) ↔
      (∃ u, generatedGramClass τ k l next P b e 1=circle u)

section Fixed
variable {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
  {next : B → B} {P : RawPairing τ k l} {d m : ℕ}
  (cut : GeneratedLabelPairCut τ k l next P) (ref : GeneratedClassLabels τ k l next P d m)

abbrev GeneratedLabelPairCut.Fiber :=
  {X : GeneratedClassLabels τ k l next P d m //
    (∀ R, R≠cut.row → X.row R=ref.row R) ∧
    (∀ C, (∀ u, C≠cut.circle u) → X.circle C=ref.circle C)}

noncomputable def GeneratedLabelPairCut.fillRow (y : Fin m)
    (R : Quotient (generatedRowSetoid τ k l P)) : Fin m :=
  if R=cut.row then y else ref.row R

omit [Fintype B] in
omit [Fintype B] in
noncomputable def GeneratedLabelPairCut.fillCircle (f : Fin 2 ↪ Fin d)
    (C : Quotient (generatedCircleSetoid τ k l next P)) : Fin d :=
  if C=cut.circle 0 then f 0 else if C=cut.circle 1 then f 1 else ref.circle C

 omit [Fintype B] in
 theorem GeneratedLabelPairCut.fillCircle_at (f : Fin 2 ↪ Fin d) (u : Fin 2) :
    cut.fillCircle ref f (cut.circle u)=f u := by
  have hn : cut.circle 1≠cut.circle 0 := by
    intro h
    have hv:=congrArg Fin.val (cut.circle.injective h)
    norm_num at hv
  fin_cases u
  · change cut.fillCircle ref f (cut.circle 0)=f 0
    exact ite_eq_left rfl
  · change cut.fillCircle ref f (cut.circle 1)=f 1
    exact (ite_eq_right hn).trans (ite_eq_left rfl)

omit [Fintype B] in
 theorem GeneratedLabelPairCut.fillCircle_outside (f : Fin 2 ↪ Fin d)
    (C : Quotient (generatedCircleSetoid τ k l next P)) (h : ∀ u, C≠cut.circle u) :
    cut.fillCircle ref f C=ref.circle C := by
  simp only [GeneratedLabelPairCut.fillCircle,ite_eq_right (h 0),ite_eq_right (h 1)]

noncomputable def GeneratedLabelPairCut.fromPorts (y : Fin m) (f : Fin 2 ↪ Fin d) :
    cut.Fiber ref := by
  let X : GeneratedClassLabels τ k l next P d m := {
    row := cut.fillRow ref y
    circle := cut.fillCircle ref f
    sourceRow_injective := by
      intro b a c h
      change cut.fillRow ref y (generatedSourceRowClass τ k l P b a)=
        cut.fillRow ref y (generatedSourceRowClass τ k l P b c) at h
      simp only [GeneratedLabelPairCut.fillRow,ite_eq_right (cut.sourceRow_ne b a),
        ite_eq_right (cut.sourceRow_ne b c)] at h
      exact ref.sourceRow_injective b h
    sourceCircle_injective := by
      intro b a c h
      change cut.fillCircle ref f (generatedSourceCircleClass τ k l next P b a)=
        cut.fillCircle ref f (generatedSourceCircleClass τ k l next P b c) at h
      rw [cut.fillCircle_outside ref f _ (cut.sourceCircle_ne b a),
        cut.fillCircle_outside ref f _ (cut.sourceCircle_ne b c)] at h
      exact ref.sourceCircle_injective b h
    outer_distinct := by
      intro b
      rw [cut.fillCircle_outside ref f _ (cut.outer_ne b 0),
        cut.fillCircle_outside ref f _ (cut.outer_ne b 1)]
      exact ref.outer_distinct b
    gram_distinct := by
      intro b e
      change cut.fillCircle ref f (generatedGramClass τ k l next P b e 0)≠
        cut.fillCircle ref f (generatedGramClass τ k l next P b e 1)
      by_cases h0 : ∃ u, generatedGramClass τ k l next P b e 0=cut.circle u
      · obtain ⟨u,hu⟩:=h0
        obtain ⟨v,hv⟩:=(cut.gram_pair_closed b e).mp ⟨u,hu⟩
        rw [hu,hv,cut.fillCircle_at,cut.fillCircle_at]
        intro h
        have huv:=f.injective h
        apply ref.gram_distinct b e
        change ref.circle (generatedGramClass τ k l next P b e 0)=
          ref.circle (generatedGramClass τ k l next P b e 1)
        rw [hu,hv,huv]
      · have h1 : ¬∃ u, generatedGramClass τ k l next P b e 1=cut.circle u :=
          fun h => h0 ((cut.gram_pair_closed b e).mpr h)
        rw [cut.fillCircle_outside ref f _ (fun u h => h0 ⟨u,h⟩),
          cut.fillCircle_outside ref f _ (fun u h => h1 ⟨u,h⟩)]
        exact ref.gram_distinct b e }
  refine ⟨X,?_,?_⟩
  · intro R hR
    exact ite_eq_right hR
  · intro C hC
    exact cut.fillCircle_outside ref f C hC

noncomputable def GeneratedLabelPairCut.toPorts (X : cut.Fiber ref) : Fin m × (Fin 2 ↪ Fin d) :=
  (X.val.row cut.row,{
    toFun := fun u => X.val.circle (cut.circle u)
    inj' := by
      have hn : X.val.circle (cut.circle 0)≠X.val.circle (cut.circle 1) := by
        obtain ⟨b,e,h0,h1⟩:=cut.gram_anchor
        rw [h0,h1]
        exact X.val.gram_distinct b e
      intro u v h
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hn h)
      · exact False.elim (hn h.symm)
      · rfl })

 omit [Fintype B] in
 theorem GeneratedLabelPairCut.fromPorts_toPorts (X : cut.Fiber ref) :
    cut.fromPorts ref (cut.toPorts ref X).1 (cut.toPorts ref X).2=X := by
  apply Subtype.ext
  apply GeneratedClassLabels.ext
  · funext R
    change cut.fillRow ref (X.val.row cut.row) R=X.val.row R
    by_cases hR : R=cut.row
    · subst R
      exact ite_eq_left rfl
    · exact (ite_eq_right hR).trans (X.property.1 R hR).symm
  · funext C
    change cut.fillCircle ref (cut.toPorts ref X).2 C=X.val.circle C
    by_cases h0 : C=cut.circle 0
    · subst C
      exact cut.fillCircle_at ref _ 0
    · by_cases h1 : C=cut.circle 1
      · subst C
        exact cut.fillCircle_at ref _ 1
      · have hC : ∀ u : Fin 2, C≠cut.circle u := by
          intro u
          fin_cases u
          · exact h0
          · exact h1
        exact (cut.fillCircle_outside ref _ C hC).trans (X.property.2 C hC).symm

 omit [Fintype B] in
 theorem GeneratedLabelPairCut.toPorts_fromPorts (y : Fin m) (f : Fin 2 ↪ Fin d) :
    cut.toPorts ref (cut.fromPorts ref y f)=(y,f) := by
  apply Prod.ext
  · exact ite_eq_left rfl
  · apply Function.Embedding.ext
    intro u
    exact cut.fillCircle_at ref f u

noncomputable def GeneratedLabelPairCut.fiberEquiv : cut.Fiber ref ≃ Fin m × (Fin 2 ↪ Fin d) where
  toFun := cut.toPorts ref
  invFun x := cut.fromPorts ref x.1 x.2
  left_inv := cut.fromPorts_toPorts ref
  right_inv x := cut.toPorts_fromPorts ref x.1 x.2

 omit [Fintype B] in
 theorem GeneratedLabelPairCut.fiber_card : Nat.card (cut.Fiber ref)=m*d.descFactorial 2 := by
  rw [Nat.card_congr (cut.fiberEquiv ref),Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
end Fixed

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_pair_cut` -/

section

/-! # Exact coordinate-only label fiber of a generated two-color cut

Every sample label remains fixed. Only the source-disjoint coordinate
pair varies; its actual Gram anchor imposes exactly unequal colors.
This allows one-edge loops whose sample class is an original source class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

structure GeneratedCirclePairCut (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) where
  circle : Fin 2 ↪ Quotient (generatedCircleSetoid τ k l next P)
  sourceCircle_ne : ∀ b a u, generatedSourceCircleClass τ k l next P b a≠circle u
  outer_ne : ∀ b s u, Quotient.mk (generatedCircleSetoid τ k l next P)
    (Sum.inr (Sum.inl (b,s)))≠circle u
  gram_anchor : ∃ b, ∃ e : Fin (l b),
    circle 0=generatedGramClass τ k l next P b e 0 ∧ circle 1=generatedGramClass τ k l next P b e 1
  gram_pair_closed : ∀ b e,
    (∃ u, generatedGramClass τ k l next P b e 0=circle u) ↔
      (∃ u, generatedGramClass τ k l next P b e 1=circle u)

section Fixed
variable {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
  {next : B → B} {P : RawPairing τ k l} {d m : ℕ}
  (cut : GeneratedCirclePairCut τ k l next P) (ref : GeneratedClassLabels τ k l next P d m)

abbrev GeneratedCirclePairCut.Fiber :=
  {X : GeneratedClassLabels τ k l next P d m //
    X.row=ref.row ∧ (∀ C, (∀ u, C≠cut.circle u) → X.circle C=ref.circle C)}

omit [Fintype B] in
omit [Fintype B] in
noncomputable def GeneratedCirclePairCut.fillCircle (f : Fin 2 ↪ Fin d)
    (C : Quotient (generatedCircleSetoid τ k l next P)) : Fin d :=
  if C=cut.circle 0 then f 0 else if C=cut.circle 1 then f 1 else ref.circle C

 omit [Fintype B] in
 theorem GeneratedCirclePairCut.fillCircle_at (f : Fin 2 ↪ Fin d) (u : Fin 2) :
    cut.fillCircle ref f (cut.circle u)=f u := by
  have hn : cut.circle 1≠cut.circle 0 := by
    intro h
    have hv:=congrArg Fin.val (cut.circle.injective h)
    norm_num at hv
  fin_cases u
  · change cut.fillCircle ref f (cut.circle 0)=f 0
    exact ite_eq_left rfl
  · change cut.fillCircle ref f (cut.circle 1)=f 1
    exact (ite_eq_right hn).trans (ite_eq_left rfl)

omit [Fintype B] in
 theorem GeneratedCirclePairCut.fillCircle_outside (f : Fin 2 ↪ Fin d)
    (C : Quotient (generatedCircleSetoid τ k l next P)) (h : ∀ u, C≠cut.circle u) :
    cut.fillCircle ref f C=ref.circle C := by
  simp only [GeneratedCirclePairCut.fillCircle,ite_eq_right (h 0),ite_eq_right (h 1)]

noncomputable def GeneratedCirclePairCut.fromPorts (f : Fin 2 ↪ Fin d) : cut.Fiber ref := by
  let X : GeneratedClassLabels τ k l next P d m := {
    row := ref.row
    circle := cut.fillCircle ref f
    sourceRow_injective := ref.sourceRow_injective
    sourceCircle_injective := by
      intro b a c h
      change cut.fillCircle ref f (generatedSourceCircleClass τ k l next P b a)=
        cut.fillCircle ref f (generatedSourceCircleClass τ k l next P b c) at h
      rw [cut.fillCircle_outside ref f _ (cut.sourceCircle_ne b a),
        cut.fillCircle_outside ref f _ (cut.sourceCircle_ne b c)] at h
      exact ref.sourceCircle_injective b h
    outer_distinct := by
      intro b
      rw [cut.fillCircle_outside ref f _ (cut.outer_ne b 0),
        cut.fillCircle_outside ref f _ (cut.outer_ne b 1)]
      exact ref.outer_distinct b
    gram_distinct := by
      intro b e
      change cut.fillCircle ref f (generatedGramClass τ k l next P b e 0)≠
        cut.fillCircle ref f (generatedGramClass τ k l next P b e 1)
      by_cases h0 : ∃ u, generatedGramClass τ k l next P b e 0=cut.circle u
      · obtain ⟨u,hu⟩:=h0
        obtain ⟨v,hv⟩:=(cut.gram_pair_closed b e).mp ⟨u,hu⟩
        rw [hu,hv,cut.fillCircle_at,cut.fillCircle_at]
        intro h
        have huv:=f.injective h
        apply ref.gram_distinct b e
        change ref.circle (generatedGramClass τ k l next P b e 0)=
          ref.circle (generatedGramClass τ k l next P b e 1)
        rw [hu,hv,huv]
      · have h1 : ¬∃ u, generatedGramClass τ k l next P b e 1=cut.circle u :=
          fun h => h0 ((cut.gram_pair_closed b e).mpr h)
        rw [cut.fillCircle_outside ref f _ (fun u h => h0 ⟨u,h⟩),
          cut.fillCircle_outside ref f _ (fun u h => h1 ⟨u,h⟩)]
        exact ref.gram_distinct b e }
  refine ⟨X,rfl,?_⟩
  intro C hC
  exact cut.fillCircle_outside ref f C hC

noncomputable def GeneratedCirclePairCut.toPorts (X : cut.Fiber ref) : Fin 2 ↪ Fin d := {
  toFun := fun u => X.val.circle (cut.circle u)
  inj' := by
    have hn : X.val.circle (cut.circle 0)≠X.val.circle (cut.circle 1) := by
      obtain ⟨b,e,h0,h1⟩:=cut.gram_anchor
      rw [h0,h1]
      exact X.val.gram_distinct b e
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (hn h)
    · exact False.elim (hn h.symm)
    · rfl }

 omit [Fintype B] in
 theorem GeneratedCirclePairCut.fromPorts_toPorts (X : cut.Fiber ref) :
    cut.fromPorts ref (cut.toPorts ref X)=X := by
  apply Subtype.ext
  apply GeneratedClassLabels.ext
  · exact X.property.1.symm
  · funext C
    change cut.fillCircle ref (cut.toPorts ref X) C=X.val.circle C
    by_cases h0 : C=cut.circle 0
    · subst C
      exact cut.fillCircle_at ref _ 0
    · by_cases h1 : C=cut.circle 1
      · subst C
        exact cut.fillCircle_at ref _ 1
      · have hC : ∀ u : Fin 2, C≠cut.circle u := by
          intro u
          fin_cases u
          · exact h0
          · exact h1
        exact (cut.fillCircle_outside ref _ C hC).trans (X.property.2 C hC).symm

 omit [Fintype B] in
 theorem GeneratedCirclePairCut.toPorts_fromPorts (f : Fin 2 ↪ Fin d) :
    cut.toPorts ref (cut.fromPorts ref f)=f := by
  apply Function.Embedding.ext
  intro u
  exact cut.fillCircle_at ref f u

noncomputable def GeneratedCirclePairCut.fiberEquiv : cut.Fiber ref ≃ (Fin 2 ↪ Fin d) where
  toFun := cut.toPorts ref
  invFun := cut.fromPorts ref
  left_inv := cut.fromPorts_toPorts ref
  right_inv := cut.toPorts_fromPorts ref

 omit [Fintype B] in
 theorem GeneratedCirclePairCut.fiber_card : Nat.card (cut.Fiber ref)=d.descFactorial 2 := by
  rw [Nat.card_congr (cut.fiberEquiv ref),Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
end Fixed

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `continuation_ledger` -/

section

/-! # The exact joint row/circle ledger of the genuine mixed word

All original source sizes and all auxiliary Gram lengths cancel from the
identity. What remains is the true continuation cost and the true singleton
classes of the SAME original mate-generated physical kernels.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type*} [Fintype B]

 theorem properHorizontalShape_balanced {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.Balanced:=by
  obtain ⟨j,hj,ts,_,rfl⟩:=hτ
  have hne : (List.ofFn (fun i=>Cactus.encode (ts i)))≠[]:=by
    intro h
    have hh:=congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  apply FramedShape.chain_balanced hne
  intro σ hσ
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hσ
  exact Cactus.encode_balanced (ts i)

noncomputable def generatedRowContinuationCost (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) : ℕ:=
  quotientContinuationCost (generatedRowSetoid τ k l P)

noncomputable def generatedCircleContinuationCost (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) : ℕ:=
  quotientContinuationCost (generatedCircleSetoid τ k l next P)

noncomputable def generatedSingletonRows (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) :=
  quotientSingletonClasses (generatedRowSetoid τ k l P)

noncomputable def generatedSingletonCircles (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :=
  quotientSingletonClasses (generatedCircleSetoid τ k l next P)

 theorem physicalRow_card (τ : B→ FramedShape) (l : B→ℕ) :
    Fintype.card (PhysicalRow τ l)=
      (∑b : B,(τ b).squares)+Fintype.card B+(∑b : B,l b):=by
  simp only [PhysicalRow,SourceRows,WalkRows,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

 theorem physicalCircle_card (τ : B→ FramedShape) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Fintype.card (PhysicalCircle τ l)=
      2*(∑b : B,(τ b).squares)+5*Fintype.card B+2*(∑b : B,l b):=by
  have hlocal (b : B) : (τ b).interior+4=2*(τ b).squares+3:=by
    have hb:=properHorizontalShape_balanced (hshape b)
    unfold FramedShape.Balanced at hb
    omega
  simp only [PhysicalCircle,SourceCircles,OuterCircles,GramCircles,Fintype.card_sum,
    Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,hlocal,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,←Finset.sum_mul]
  omega

 theorem generatedClassEdgeCount_eq (τ : B→ FramedShape) (l : B→ℕ) :
    generatedClassEdgeCount τ l=(∑b : B,(τ b).squares)+2*Fintype.card B+(∑b : B,l b):=by
  simp only [generatedClassEdgeCount,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  omega

 theorem generatedClassDeficit_continuation_identity (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    2*generatedClassDeficit τ k l next P=(Fintype.card B : ℤ)+2+
      2*(generatedRowContinuationCost τ k l P : ℤ)+
      (generatedCircleContinuationCost τ k l next P : ℤ)-
      2*((generatedSingletonRows τ k l P).card : ℤ)-
      ((generatedSingletonCircles τ k l next P).card : ℤ):=by
  have hR:=quotientContinuationCost_identity (generatedRowSetoid τ k l P)
  have hC:=quotientContinuationCost_identity (generatedCircleSetoid τ k l next P)
  rw [physicalRow_card τ l] at hR
  rw [physicalCircle_card τ l hshape] at hC
  have hRi:=congrArg (fun n : ℕ=>(n : ℤ)) hR
  have hCi:=congrArg (fun n : ℕ=>(n : ℤ)) hC
  change (generatedRowContinuationCost τ k l P+2*generatedRowCount τ k l P : ℕ)=_ at hR
  change (generatedCircleContinuationCost τ k l next P+2*generatedCircleCount τ k l next P : ℕ)=_ at hC
  dsimp only [generatedRowContinuationCost,generatedCircleContinuationCost,
    generatedSingletonRows,generatedSingletonCircles,generatedRowCount,generatedCircleCount] at *
  unfold generatedClassDeficit
  dsimp only [generatedRowCount,generatedCircleCount]
  rw [generatedClassEdgeCount_eq]
  push_cast at hRi hCi ⊢
  omega

 theorem generatedClassDeficit_ge_traceOrder_iff_joint_euler {q : ℕ}
    (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (P : RawPairing τ k l) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (q : ℤ)≤ generatedClassDeficit τ k l OriginalEstimatesProof.nextIndex P ↔
      2*((generatedSingletonRows τ k l P).card : ℤ)+
        ((generatedSingletonCircles τ k l OriginalEstimatesProof.nextIndex P).card : ℤ)≤
      2+2*(generatedRowContinuationCost τ k l P : ℤ)+
        (generatedCircleContinuationCost τ k l OriginalEstimatesProof.nextIndex P : ℤ):=by
  have h:=generatedClassDeficit_continuation_identity τ k l OriginalEstimatesProof.nextIndex P hshape
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
