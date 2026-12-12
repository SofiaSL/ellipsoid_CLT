import graph.offdiag.schur.endpoint.quartic_row_chart
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Sector dimension mass

This module collects the following parts, each in its own section:

- `sector_palette`: A genuine upper palette bound for the original numerical Schur fiber. All accidental coincidences are retained; only the original Gram-port inequalities and original pairing/projector equalities are i
- `numeric_palette_equiv`: Exact original numerical sector labels, with all active projector joins retained, are arbitrary generated-row colors and proper colors of the actual joined-circle quotient. No source injection is impo
- `sector_dimension_mass`: Exact aspect-ratio normalization of the genuine numerical Schur sector. The inactive projector cost is included in the signed integer trace deficit. No lower bound on this deficit is assumed here.
-/

/-! ## `sector_palette` -/

section

/-! A genuine upper palette bound for the original numerical Schur fiber.
All accidental coincidences are retained; only the original Gram-port
inequalities and original pairing/projector equalities are imposed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j : ℕ} {l : Fin j → ℕ} {d m : ℕ}

noncomputable local instance endpointPaletteQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _

structure NumericSectorLabels (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (d m : ℕ) where
  samples : SchurCyclicSamples l m
  gram : SchurCyclicCoordinates l d
  root : SchurCyclicRoot j → Fin d
  gram_distinct : SchurCyclicCoordinateValid gram
  active : SchurCyclicProjectorSector S root
  preserving : Wick.PreservesPartition
    (fun z => schurEndpointCoordinate samples gram root z.1) P

@[ext] theorem NumericSectorLabels.ext {P : SchurEndpointRawPairing l}
    {S : Finset (Fin j)} {X Y : NumericSectorLabels P S d m}
    (hA : X.samples=Y.samples) (hD : X.gram=Y.gram) (hc : X.root=Y.root) : X=Y := by
  cases X
  cases Y
  cases hA
  cases hD
  cases hc
  rfl

noncomputable instance numericSectorLabelsFintype (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) : Fintype (NumericSectorLabels P S d m) :=
  Fintype.ofInjective (fun X => (X.samples,X.gram,X.root)) (by
    intro X Y h
    exact NumericSectorLabels.ext (congrArg Prod.fst h)
      (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h))

noncomputable def NumericSectorLabels.row {P : SchurEndpointRawPairing l}
    {S : Finset (Fin j)} (X : NumericSectorLabels P S d m) :
    Quotient (rowSetoid P) → Fin m :=
  Quotient.lift (fun r : Row l => X.samples r.1 r.2)
    (fun _ _ h => rowSetoid_le_numeric P X.samples X.gram X.root X.preserving h)

noncomputable def NumericSectorLabels.circle {P : SchurEndpointRawPairing l}
    {S : Finset (Fin j)} (X : NumericSectorLabels P S d m) :
    Quotient (sectorCircleSetoid P S) → Fin d :=
  Quotient.lift (circleLabel l X.gram X.root)
    (fun _ _ h => sectorCircleSetoid_le_numeric P X.samples X.gram X.root
      X.preserving S X.active h)

/-- The map forgets ONLY original inequalities; it introduces no label
injectivity. Its injectivity reconstructs each actual numerical label. -/
theorem numericSectorPalette_injective (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) : Function.Injective
    (fun X : NumericSectorLabels P S d m => (X.row,X.circle)) := by
  intro X Y h
  have hr := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  apply NumericSectorLabels.ext
  · funext b q
    exact congrFun hr (Quotient.mk _ (⟨b,q⟩ : Row l))
  · funext b e
    apply Prod.ext
    · have he := congrFun hc (Quotient.mk _ (Sum.inl ⟨b,e,(0 : Fin 2)⟩ : Circle l))
      exact he
    · have he := congrFun hc (Quotient.mk _ (Sum.inl ⟨b,e,(1 : Fin 2)⟩ : Circle l))
      exact he
  · funext b
    exact congrFun hc (Quotient.mk _ (Sum.inr b : Circle l))

/-- Unrestricted colors on the ACTUAL generated row and joined-circle
quotients bound the literal numerical sector from above. -/
theorem numericSectorLabels_card_le_palette (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) :
    Nat.card (NumericSectorLabels P S d m) ≤
      m^(Nat.card (Quotient (rowSetoid P)))*
        d^(Nat.card (Quotient (sectorCircleSetoid P S))) := by
  have h := Nat.card_le_card_of_injective
    (fun X : NumericSectorLabels P S d m => (X.row,X.circle))
    (numericSectorPalette_injective P S)
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

/-- If a projector sector identifies the two original ports of even one
Gram edge, the true numerical sector is empty. -/
theorem numericSectorLabels_card_eq_zero_of_gram_ports_eq
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (b : Fin j) (e : Fin (l b))
    (he : sectorCircleSetoid P S (Sum.inl ⟨b,e,(0 : Fin 2)⟩)
      (Sum.inl ⟨b,e,(1 : Fin 2)⟩)) :
    Nat.card (NumericSectorLabels P S d m)=0 := by
  let : IsEmpty (NumericSectorLabels P S d m) := ⟨fun X => by
    have h := sectorCircleSetoid_le_numeric P X.samples X.gram X.root
      X.preserving S X.active he
    exact X.gram_distinct b e h⟩
  exact Nat.card_of_isEmpty

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `numeric_palette_equiv` -/

section

/-! Exact original numerical sector labels, with all active projector
joins retained, are arbitrary generated-row colors and proper colors of
the actual joined-circle quotient. No source injection is imposed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite
variable {j d m : ℕ}

def JoinedCircleProper {l : Fin j→ℕ} (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (g : Quotient (sectorCircleSetoid P S)→ Fin d) : Prop :=
  ∀b : Fin j,∀e : Fin (l b),
    g (Quotient.mk _ (Sum.inl ⟨b,e,(0 : Fin 2)⟩))≠
      g (Quotient.mk _ (Sum.inl ⟨b,e,(1 : Fin 2)⟩))

abbrev ProperJoinedCircleLabels {l : Fin j→ℕ} (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (d : ℕ) :=
  {g : Quotient (sectorCircleSetoid P S)→ Fin d // JoinedCircleProper P S g}

private def paletteSamples (l : Fin j→ℕ) (P : SchurEndpointRawPairing l)
    (f : Quotient (rowSetoid P)→ Fin m) : SchurCyclicSamples l m :=
  fun b q=>f (Quotient.mk _ (⟨b,q⟩ : Row l))

private def paletteGram (l : Fin j→ℕ) (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (g : Quotient (sectorCircleSetoid P S)→ Fin d) :
    SchurCyclicCoordinates l d :=
  fun b e=>(g (Quotient.mk _ (Sum.inl ⟨b,e,(0 : Fin 2)⟩)),
    g (Quotient.mk _ (Sum.inl ⟨b,e,(1 : Fin 2)⟩)))

private def paletteRoot (l : Fin j→ℕ) (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (g : Quotient (sectorCircleSetoid P S)→ Fin d) :
    SchurCyclicRoot j→ Fin d := fun a=>g (Quotient.mk _ (Sum.inr a))

private theorem paletteCircle_eval (l : Fin j→ℕ) (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (g : Quotient (sectorCircleSetoid P S)→ Fin d) (a : Circle l) :
    circleLabel l (paletteGram l P S g) (paletteRoot l P S g) a=g (Quotient.mk _ a) := by
  cases a with
  | inl a=>rcases a with ⟨b,e,u⟩;fin_cases u <;> rfl
  | inr a=>rfl

private def numericFromPalette (l : Fin j→ℕ) (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j))
    (Y : (Quotient (rowSetoid P)→ Fin m)×ProperJoinedCircleLabels P S d) :
    NumericSectorLabels P S d m where
  samples:=paletteSamples l P Y.1
  gram:=paletteGram l P S Y.2.val
  root:=paletteRoot l P S Y.2.val
  gram_distinct:=Y.2.property
  active b hb:=congrArg Y.2.val (Quotient.sound (sectorCircleSetoid_projector P S b hb))
  preserving:=by
    intro z
    change schurEndpointCoordinate (paletteSamples l P Y.1) (paletteGram l P S Y.2.val)
      (paletteRoot l P S Y.2.val) (P.val z).1 =
        schurEndpointCoordinate (paletteSamples l P Y.1) (paletteGram l P S Y.2.val)
          (paletteRoot l P S Y.2.val) z.1
    rw [coordinate_eq_row_circle_labels,coordinate_eq_row_circle_labels,
      paletteCircle_eval,paletteCircle_eval]
    apply Prod.ext
    · exact congrArg Y.1 (Quotient.sound (rowSetoid_mate P z))
    · exact congrArg Y.2.val (Quotient.sound
        ((le_sup_left : circleSetoid P ≤ sectorCircleSetoid P S) (circleSetoid_mate P z)))

/-- All arbitrary numerical coincidences are retained in both inverse
maps. The only inequalities are the actual Gram-port properness tests. -/
noncomputable def numericSectorProperPaletteEquiv (l : Fin j→ℕ)
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) (d m : ℕ) :
    NumericSectorLabels P S d m ≃
      (Quotient (rowSetoid P)→ Fin m)×ProperJoinedCircleLabels P S d where
  toFun X:=(X.row,⟨X.circle,fun b e=>X.gram_distinct b e⟩)
  invFun:=numericFromPalette l P S
  left_inv X:=by
    apply NumericSectorLabels.ext
    · funext b q
      rfl
    · funext b e
      apply Prod.ext <;> rfl
    · funext a
      rfl
  right_inv Y:=by
    apply Prod.ext
    · funext q
      induction q using Quotient.inductionOn with
      | h a=>rcases a with ⟨b,q⟩;rfl
    · apply Subtype.ext
      funext q
      induction q using Quotient.inductionOn with
      | h a=>
        change circleLabel l (paletteGram l P S Y.2.val) (paletteRoot l P S Y.2.val) a=
          Y.2.val (Quotient.mk _ a)
        exact paletteCircle_eval l P S Y.2.val a

/-- This exact cardinality is stronger than the unrestricted palette
bound. It is valid also for empty color palettes and zero-length blocks. -/
theorem numericSectorLabels_card_eq_proper_palette (l : Fin j→ℕ)
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) (d m : ℕ) :
    Nat.card (NumericSectorLabels P S d m)=
      m^(Nat.card (Quotient (rowSetoid P)))*Nat.card (ProperJoinedCircleLabels P S d) := by
  rw [Nat.card_congr (numericSectorProperPaletteEquiv l P S d m),Nat.card_prod,
    Nat.card_fun,Nat.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `sector_dimension_mass` -/

section

/-! Exact aspect-ratio normalization of the genuine numerical Schur
sector. The inactive projector cost is included in the signed integer
trace deficit. No lower bound on this deficit is assumed here. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
variable {j : ℕ} {l : Fin j → ℕ}

noncomputable def endpointSectorTraceDeficit (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) : ℤ :=
  1+2*((∑b,l b)+j : ℕ)-2*(Nat.card (Quotient (rowSetoid P)) : ℤ)-
    (Nat.card (Quotient (sectorCircleSetoid P S)) : ℤ)+(j-S.card : ℕ)

noncomputable def endpointNumericSectorMass (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (d m : ℕ) : ℝ :=
  (d : ℝ)⁻¹^(j-S.card)*(Nat.card (NumericSectorLabels P S d m) : ℝ)*
    (d : ℝ)⁻¹^(2*((∑b,l b)+j))

/-- The original numerical palette is paid with its actual row count and
its actual projector-joined circle count, with the exact aspect factor. -/
theorem endpointNumericSectorMass_le_dimension (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    endpointNumericSectorMass P S d m ≤
      (γ/2)^(Nat.card (Quotient (rowSetoid P)))*
        (d : ℝ)^(1-endpointSectorTraceDeficit P S) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : (Nat.card (NumericSectorLabels P S d m) : ℝ) ≤
      (m : ℝ)^(Nat.card (Quotient (rowSetoid P)))*
        (d : ℝ)^(Nat.card (Quotient (sectorCircleSetoid P S))) := by
    exact_mod_cast numericSectorLabels_card_le_palette P S
  let E := (∑b,l b)+j
  let R := Nat.card (Quotient (rowSetoid P))
  let C := Nat.card (Quotient (sectorCircleSetoid P S))
  have he := VerticalRootPairGramWick.normalizedGeneratedColorWeight_aspect
    E R C d m hd hcal
  unfold endpointNumericSectorMass
  calc
    _ ≤ (d : ℝ)⁻¹^(j-S.card)*((m : ℝ)^R*(d : ℝ)^C)*
        (d : ℝ)⁻¹^(2*E) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E))*
        (d : ℝ)^(-((j-S.card : ℕ) : ℤ)) := by
      simp only [zpow_neg,zpow_natCast,inv_pow]
      ring
    _ = ((γ/2)^R*(d : ℝ)^(1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))))*
        (d : ℝ)^(-((j-S.card : ℕ) : ℤ)) := by rw [he]
    _ = _ := by
      rw [mul_assoc,←zpow_add₀ hd0]
      congr 1
      congr 1
      unfold endpointSectorTraceDeficit
      dsimp only [E,R,C]
      push_cast
      ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
