import graph.offdiag.schur.endpoint.physical
import graph.wick.matching_edge_chart
import Mathlib.Data.Fintype.Powerset
import graph.offdiag.schur.cyclic.projector
import graph.seeded_quartic_row_map_count

/-!
# Quartic row chart

This module collects the following parts, each in its own section:

- `anchor_record`: A finite H2 endpoint-mate record. Normal original factor colors carry one genuine pairing and one twist bit. Only broken factors store arbitrary original-slot targets. The total decoder claims no reco
- `generated_kernels`: The actual numerical kernels of one original centered-Schur pairing. Projector joins act on the same original endpoint circles, and numerical coincidences between unrelated classes remain allowed.
- `quartic_row_chart`: Every original physical row has its literal two angular halves and four original slots. Zero-length blocks retain both distinct H2 colors. No numerical labels, decoder validity or source shape is assu
-/

/-! ## `anchor_record` -/

section

/-! A finite H2 endpoint-mate record. Normal original factor colors carry
one genuine pairing and one twist bit. Only broken factors store arbitrary
original-slot targets. The total decoder claims no recovery of Gram mates. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
variable {j : ℕ}

abbrev EndpointAnchorNormal (B : Finset (SchurCyclicRoot j)) :=
  {f : SchurCyclicRoot j // f ∉ B}

abbrev EndpointAnchorBroken (B : Finset (SchurCyclicRoot j)) :=
  {f : SchurCyclicRoot j // f ∈ B}

abbrev EndpointAnchorData (l : Fin j → ℕ) (B : Finset (SchurCyclicRoot j)) :=
  Wick.Pairing (id : EndpointAnchorNormal B → EndpointAnchorNormal B) ×
    ((SchurCyclicRoot j → Fin 2) × ((EndpointAnchorBroken B × Fin 2) → Slot l))

/-- This ambient decoder is total, including records not arising from a
numerical original pairing. -/
noncomputable def endpointAnchorDecode (l : Fin j → ℕ)
    (B : Finset (SchurCyclicRoot j)) (R : EndpointAnchorData l B)
    (a : SchurCyclicRoot j × Fin 2) : Slot l :=
  if h : a.1 ∈ B then R.2.2 (⟨a.1,h⟩,a.2)
  else
    let g := R.1.val ⟨a.1,h⟩
    endpointSlot l g.val.1 g.val.2
      (if a.2 = 0 then R.2.1 a.1 else (R.2.1 a.1).rev)

abbrev EndpointAnchorMask (j t : ℕ) :=
  {B : Finset (SchurCyclicRoot j) // B.card ≤ 20*t}

abbrev EndpointAnchorRecord (l : Fin j → ℕ) (t : ℕ) :=
  Σ B : EndpointAnchorMask j t, EndpointAnchorData l B.val

noncomputable def endpointAnchorRecordDecode (l : Fin j → ℕ) (t : ℕ)
    (R : EndpointAnchorRecord l t) : SchurCyclicRoot j × Fin 2 → Slot l :=
  endpointAnchorDecode l R.1.val R.2

private theorem anchor_factor_card (j : ℕ) : Nat.card (SchurCyclicRoot j) = 2*j := by
  simp only [SchurCyclicRoot,Nat.card_prod,Nat.card_fin]
  omega

private theorem anchor_normal_pairing_card_le (hj : 0 < j)
    (B : Finset (SchurCyclicRoot j)) :
    Nat.card (Wick.Pairing (id : EndpointAnchorNormal B → EndpointAnchorNormal B)) ≤
      (2*j)^j := by
  classical
  have hc : Fintype.card (EndpointAnchorNormal B) ≤ 2*j := by
    have h := Fintype.card_subtype_le (fun f : SchurCyclicRoot j => f ∉ B)
    simpa only [← Nat.card_eq_fintype_card,anchor_factor_card] using h
  exact (Wick.pairing_card_le_cap_pow_half
    (id : EndpointAnchorNormal B → EndpointAnchorNormal B) (2*j) hc).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

/-- The two original ordinal mates of each broken factor are the only
arbitrary slot addresses in the record. -/
theorem endpointAnchorData_card_le (l : Fin j → ℕ) (hj : 0 < j)
    (B : Finset (SchurCyclicRoot j)) :
    Nat.card (EndpointAnchorData l B) ≤
      (2*j)^j * (2^(2*j) * (4*((∑ b, l b)+j))^(2*B.card)) := by
  classical
  have htwist : Nat.card (SchurCyclicRoot j → Fin 2) = 2^(2*j) := by
    rw [Nat.card_fun,Nat.card_fin,anchor_factor_card]
  have hbroken : Nat.card ((EndpointAnchorBroken B × Fin 2) → Slot l) =
      (4*((∑ b, l b)+j))^(2*B.card) := by
    rw [Nat.card_fun,slot_card,Nat.card_prod,Nat.card_fin]
    have hc : Nat.card (EndpointAnchorBroken B) = B.card := by
      simp only [EndpointAnchorBroken,Nat.card_eq_fintype_card,Fintype.card_coe]
    rw [hc]
    congr 1
    omega
  change Nat.card (Wick.Pairing (id : EndpointAnchorNormal B → EndpointAnchorNormal B) ×
    ((SchurCyclicRoot j → Fin 2) × ((EndpointAnchorBroken B × Fin 2) → Slot l))) ≤ _
  rw [Nat.card_prod,Nat.card_prod,htwist,hbroken]
  exact Nat.mul_le_mul_right _ (anchor_normal_pairing_card_le hj B)

private theorem anchor_mask_card_le (j t : ℕ) :
    Nat.card (EndpointAnchorMask j t) ≤ 2^(2*j) := by
  classical
  have h := Nat.card_le_card_of_injective
    (fun B : EndpointAnchorMask j t => B.val) Subtype.val_injective
  have hc : Nat.card (Finset (SchurCyclicRoot j)) = 2^(2*j) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_finset]
    have hfactor : Fintype.card (SchurCyclicRoot j) = 2*j := by
      rw [← Nat.card_eq_fintype_card,anchor_factor_card]
    rw [hfactor]
  exact h.trans_eq hc

private theorem anchor_count_power_identity (j K : ℕ) :
    2^(2*j) * ((2*j)^j * (2^(2*j)*K)) = (32*j)^j*K := by
  have htwo : (2 : ℕ)^(2*j) = 4^j := by
    rw [pow_mul]
    norm_num
  rw [htwo]
  have hbase : 4*(2*j)*4 = 32*j := by ring
  calc
    _ = (4^j*(2*j)^j*4^j)*K := by ac_rfl
    _ = ((4*(2*j))^j*4^j)*K := by rw [← mul_pow 4 (2*j) j]
    _ = (4*(2*j)*4)^j*K := by rw [← mul_pow (4*(2*j)) 4 j]
    _ = _ := by rw [hbase]

/-- An actual mask bound spends at most 40 original-slot addresses per
unit of integer slack. The normal-factor pairing retains the half exponent. -/
theorem endpointAnchorRecord_card_le (l : Fin j → ℕ) (hj : 0 < j) (t : ℕ) :
    Nat.card (EndpointAnchorRecord l t) ≤
      (32*j)^j * (4*((∑ b, l b)+j))^(40*t) := by
  classical
  let : Fintype (EndpointAnchorMask j t) := Fintype.ofFinite _
  let C := (2*j)^j * (2^(2*j) * (4*((∑ b, l b)+j))^(40*t))
  have hfiber (B : EndpointAnchorMask j t) : Nat.card (EndpointAnchorData l B.val) ≤ C := by
    refine (endpointAnchorData_card_le l hj B.val).trans ?_
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by omega) (by have h := B.property; omega)
  calc
    _ = ∑ B : EndpointAnchorMask j t, Nat.card (EndpointAnchorData l B.val) := Nat.card_sigma
    _ ≤ ∑ _B : EndpointAnchorMask j t, C := Finset.sum_le_sum (fun B _ => hfiber B)
    _ = Nat.card (EndpointAnchorMask j t) * C := by simp
    _ ≤ 2^(2*j)*C := Nat.mul_le_mul_right _ (anchor_mask_card_le j t)
    _ = _ := anchor_count_power_identity j _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `generated_kernels` -/

section

/-! The actual numerical kernels of one original centered-Schur pairing.
Projector joins act on the same original endpoint circles, and numerical
coincidences between unrelated classes remain allowed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j : ℕ} {l : Fin j → ℕ}

inductive RowStep (P : SchurEndpointRawPairing l) : Row l → Row l → Prop
  | mate (z : Slot l) : RowStep P (slotRow l (P.val z)) (slotRow l z)

inductive CircleStep (P : SchurEndpointRawPairing l) : Circle l → Circle l → Prop
  | mate (z : Slot l) : CircleStep P (slotCircle l (P.val z)) (slotCircle l z)

inductive ProjectorStep (S : Finset (Fin j)) : Circle l → Circle l → Prop
  | active (b : Fin j) (hb : b ∈ S) :
      ProjectorStep S (.inr (b,1)) (.inr (nextIndex b,0))

def rowSetoid (P : SchurEndpointRawPairing l) : Setoid (Row l) :=
  Relation.EqvGen.setoid (RowStep P)

def circleSetoid (P : SchurEndpointRawPairing l) : Setoid (Circle l) :=
  Relation.EqvGen.setoid (CircleStep P)

def projectorSetoid (S : Finset (Fin j)) : Setoid (Circle l) :=
  Relation.EqvGen.setoid (ProjectorStep S)

def sectorCircleSetoid (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) :
    Setoid (Circle l) := circleSetoid P ⊔ projectorSetoid S

theorem rowSetoid_mate (P : SchurEndpointRawPairing l) (z : Slot l) :
    rowSetoid P (slotRow l (P.val z)) (slotRow l z) :=
  Relation.EqvGen.rel _ _ (RowStep.mate z)

theorem circleSetoid_mate (P : SchurEndpointRawPairing l) (z : Slot l) :
    circleSetoid P (slotCircle l (P.val z)) (slotCircle l z) :=
  Relation.EqvGen.rel _ _ (CircleStep.mate z)

theorem sectorCircleSetoid_projector (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (b : Fin j) (hb : b ∈ S) :
    sectorCircleSetoid P S (.inr (b,1)) (.inr (nextIndex b,0)) :=
  (le_sup_right : projectorSetoid S ≤ sectorCircleSetoid P S)
    (Relation.EqvGen.rel _ _ (ProjectorStep.active b hb))

section Numeric
variable {d m : ℕ} (P : SchurEndpointRawPairing l)
  (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
  (c : SchurCyclicRoot j → Fin d)
  (hP : Wick.PreservesPartition (fun z => schurEndpointCoordinate A D c z.1) P)

include hP
theorem rowSetoid_le_numeric : rowSetoid P ≤ Setoid.ker (fun r : Row l => A r.1 r.2) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have h := congrArg Prod.fst (hP z)
    simp only [coordinate_eq_row_circle_labels] at h
    exact h

theorem circleSetoid_le_numeric : circleSetoid P ≤ Setoid.ker (circleLabel l D c) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have h := congrArg Prod.snd (hP z)
    simp only [coordinate_eq_row_circle_labels] at h
    exact h

theorem sectorCircleSetoid_le_numeric (S : Finset (Fin j))
    (hS : SchurCyclicProjectorSector S c) :
    sectorCircleSetoid P S ≤ Setoid.ker (circleLabel l D c) := by
  apply sup_le (circleSetoid_le_numeric P A D c hP)
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | active b hb => exact hS b hb
end Numeric

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `quartic_row_chart` -/

section

/-! Every original physical row has its literal two angular halves and
four original slots. Zero-length blocks retain both distinct H2 colors.
No numerical labels, decoder validity or source shape is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open MatchingEdges
variable {j : ℕ}

def rowAngleForward (l : Fin j → ℕ) (x : Row l × Fin 2) : Angle l :=
  if x.2 = 0 then
    Fin.cases (Sum.inr (x.1.1,0))
      (fun e => Sum.inl ⟨x.1.1,e,1⟩) x.1.2
  else
    Fin.lastCases (Sum.inr (x.1.1,1))
      (fun e => Sum.inl ⟨x.1.1,e,0⟩) x.1.2

def rowAngleBackward (l : Fin j → ℕ) : Angle l → Row l × Fin 2
  | Sum.inl ⟨b,e,t⟩ => if t = 0 then (⟨b,e.castSucc⟩,1) else (⟨b,e.succ⟩,0)
  | Sum.inr (b,t) => if t = 0 then (⟨b,0⟩,0) else (⟨b,Fin.last (l b)⟩,1)

theorem rowAngleBackward_forward (l : Fin j → ℕ) (x : Row l × Fin 2) :
    rowAngleBackward l (rowAngleForward l x) = x := by
  rcases x with ⟨⟨b,q⟩,t⟩
  fin_cases t
  · refine Fin.cases ?_ (fun e => ?_) q
    · rfl
    · rfl
  · refine Fin.lastCases ?_ (fun e => ?_) q
    · change rowAngleBackward l (rowAngleForward l (⟨b,Fin.last (l b)⟩,(1 : Fin 2))) =
        (⟨b,Fin.last (l b)⟩,(1 : Fin 2))
      norm_num [rowAngleForward,rowAngleBackward,Fin.lastCases_last]
    · change rowAngleBackward l (rowAngleForward l (⟨b,e.castSucc⟩,(1 : Fin 2))) =
        (⟨b,e.castSucc⟩,(1 : Fin 2))
      norm_num [rowAngleForward,rowAngleBackward,Fin.lastCases_castSucc]

theorem rowAngleForward_backward (l : Fin j → ℕ) (a : Angle l) :
    rowAngleForward l (rowAngleBackward l a) = a := by
  cases a with
  | inl a =>
    rcases a with ⟨b,e,t⟩
    fin_cases t
    · change rowAngleForward l (⟨b,e.castSucc⟩,(1 : Fin 2)) = Sum.inl ⟨b,e,(0 : Fin 2)⟩
      change (Fin.lastCases (Sum.inr (b,(1 : Fin 2)))
        (fun a : Fin (l b) => Sum.inl ⟨b,a,(0 : Fin 2)⟩) e.castSucc : Angle l) =
          Sum.inl ⟨b,e,(0 : Fin 2)⟩
      rw [Fin.lastCases_castSucc]
    · rfl
  | inr a =>
    rcases a with ⟨b,t⟩
    fin_cases t
    · rfl
    · change rowAngleForward l (⟨b,Fin.last (l b)⟩,(1 : Fin 2)) = Sum.inr (b,(1 : Fin 2))
      change (Fin.lastCases (Sum.inr (b,(1 : Fin 2)))
        (fun a : Fin (l b) => Sum.inl ⟨b,a,(0 : Fin 2)⟩) (Fin.last (l b)) : Angle l) =
          Sum.inr (b,(1 : Fin 2))
      rw [Fin.lastCases_last]

def rowAngleEquiv (l : Fin j → ℕ) : Row l × Fin 2 ≃ Angle l where
  toFun := rowAngleForward l
  invFun := rowAngleBackward l
  left_inv := rowAngleBackward_forward l
  right_inv := rowAngleForward_backward l

theorem rowAngleBackward_row (l : Fin j → ℕ) (a : Angle l) :
    (rowAngleBackward l a).1 = angleRow l a := by
  cases a with
  | inl a => rcases a with ⟨b,e,t⟩;fin_cases t <;> rfl
  | inr a => rcases a with ⟨b,t⟩;fin_cases t <;> rfl

theorem rowAngleEquiv_row (l : Fin j → ℕ) (r : Row l) (t : Fin 2) :
    angleRow l (rowAngleEquiv l (r,t)) = r := by
  change angleRow l (rowAngleForward l (r,t)) = r
  rw [← rowAngleBackward_row, rowAngleBackward_forward]

noncomputable def rowSlotsEquiv (l : Fin j → ℕ) : Row l × QuarticRowPort ≃ Slot l :=
  ((Equiv.prodAssoc (Row l) (Fin 2) (Fin 2)).symm.trans
    (Equiv.prodCongr (rowAngleEquiv l) (Equiv.refl (Fin 2)))).trans (angleSlotEquiv l)

theorem rowSlotsEquiv_row (l : Fin j → ℕ) (r : Row l) (p : QuarticRowPort) :
    slotRow l (rowSlotsEquiv l (r,p)) = r := by
  change slotRow l (angleSlotEquiv l (rowAngleEquiv l (r,p.1),p.2)) = r
  rw [angleSlotEquiv_row,rowAngleEquiv_row]

noncomputable def endpointRowPortEquiv (l : Fin j → ℕ) (r : Row l) :
    QuarticRowPort ≃ {z : Slot l // slotRow l z = r} :=
  Equiv.ofBijective (fun p => ⟨rowSlotsEquiv l (r,p),rowSlotsEquiv_row l r p⟩) ⟨by
    intro p q h
    have hh := (rowSlotsEquiv l).injective (congrArg Subtype.val h)
    exact congrArg Prod.snd hh,by
    intro z
    obtain ⟨⟨s,p⟩,hsp⟩ := (rowSlotsEquiv l).surjective z.val
    have hs : s = r := by
      have hh := congrArg (slotRow l) hsp
      rw [rowSlotsEquiv_row] at hh
      exact hh.trans z.property
    subst s
    exact ⟨p,Subtype.ext hsp⟩⟩

theorem endpointRowPortEquiv_flip (l : Fin j → ℕ) (r : Row l)
    (p : QuarticRowPort) :
    (endpointRowPortEquiv l r (quarticRowPortFlip p)).val =
      (angularMatching l).val (endpointRowPortEquiv l r p).val := by
  change angleSlotEquiv l (rowAngleEquiv l (r,p.1),p.2.rev) =
    (angularMatching l).val (angleSlotEquiv l (rowAngleEquiv l (r,p.1),p.2))
  exact (angularMatching_chart l _ _).symm

theorem endpointRow_card (l : Fin j → ℕ) (r : Row l) :
    Nat.card {z : Slot l // slotRow l z = r} = 4 := by
  exact (Nat.card_congr (endpointRowPortEquiv l r).symm).trans (by
    simp only [QuarticRowPort,Nat.card_prod,Nat.card_fin])

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
