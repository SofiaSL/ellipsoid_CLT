import graph.offdiag.gram.endpoint_slots
import graph.offdiag.gram.one_edge_loop

/-!
# Sample

This module collects the following parts, each in its own section:

- `sample_slots`: Last-edge insertion of a genuinely fresh sample
- `sample_kernel`: Actual generated kernels of one fresh-sample insertion
-/

/-! ## `sample_slots` -/

section

/-! # Last-edge insertion of a genuinely fresh sample

The old last incoming ports move to the new last edge. The four remaining
ports form a literal singleton-sample Wick pair, with one retained Fin2
orientation. Original factors and actual mate permutations are retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

/-- The degree-one ordinal is unique; original factors are exact slot coordinates. -/
def gramFreshFactorSlotEquiv (k : ℕ) : GramTraceFactor k ≃ GramWickSlot k where
  toFun := gramFactorSlot
  invFun := fun x => x.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨f,j⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl

@[simp] theorem gramFreshFactorSlotEquiv_apply (k : ℕ) (f : GramTraceFactor k) :
    gramFreshFactorSlotEquiv k f=gramFactorSlot f := rfl

@[simp] theorem gramFreshFactorSlotEquiv_symm_apply (k : ℕ) (x : GramWickSlot k) :
    (gramFreshFactorSlotEquiv k).symm x=x.1 := rfl

/-- Adjoin one whole literal edge before moving the incoming endpoints. -/
def gramFreshBaseFactorEquiv (n : ℕ) :
    GramTraceFactor (n+1) ⊕ GramTraceFactor 1 ≃ GramTraceFactor (n+2) :=
  (Equiv.sumProdDistrib (Fin (n+1)) (Fin 1) (Fin 4)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

@[simp] theorem gramFreshBaseFactorEquiv_old (n : ℕ) (e : Fin (n+1)) (u : Fin 4) :
    gramFreshBaseFactorEquiv n (.inl (e,u))=(e.castSucc,u) := rfl

@[simp] theorem gramFreshBaseFactorEquiv_new (n : ℕ) (u : Fin 4) :
    gramFreshBaseFactorEquiv n (.inr ((0 : Fin 1),u))=(Fin.last (n+1),u) := rfl

private def gramFreshIncomingCoordinates (n : ℕ) :
    Equiv.Perm ((Fin (n+2)×Fin 2)×Fin 2) where
  toFun x := ((if x.1.2=0 then x.1.1 else
    Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) x.1.1,x.1.2),x.2)
  invFun x := ((if x.1.2=0 then x.1.1 else
    Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) x.1.1,x.1.2),x.2)
  left_inv x := by
    rcases x with ⟨⟨e,s⟩,u⟩
    by_cases hs : s=0 <;> simp [hs]
  right_inv x := by
    rcases x with ⟨⟨e,s⟩,u⟩
    by_cases hs : s=0 <;> simp [hs]

private def gramFreshNewPortCoordinates (n : ℕ) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm ((Fin (n+2)×Fin 2)×Fin 2) where
  toFun x := (x.1,if x.1.1=Fin.last (n+1) then π x.2 else x.2)
  invFun x := (x.1,if x.1.1=Fin.last (n+1) then π.symm x.2 else x.2)
  left_inv x := by by_cases h : x.1.1=Fin.last (n+1) <;> simp [h]
  right_inv x := by by_cases h : x.1.1=Fin.last (n+1) <;> simp [h]

/-- Swap the two incoming endpoints, then orient both ports of the new edge. -/
def gramFreshSlotSwitch (n : ℕ) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm (GramWickSlot (n+2)) :=
  (gramEndpointSlotEquiv (n+2)).symm.trans
    ((gramFreshIncomingCoordinates n).trans
      ((gramFreshNewPortCoordinates n π).trans (gramEndpointSlotEquiv (n+2))))

theorem gramFreshSlotSwitch_endpoint (n : ℕ) (π : Equiv.Perm (Fin 2))
    (e : Fin (n+2)) (s u : Fin 2) :
    gramFreshSlotSwitch n π (gramEndpointSlot (e,s) u)=
      gramEndpointSlot ((if s=0 then e else
        Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) e),s)
        (if (if s=0 then e else
          Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n+1)) e)=Fin.last (n+1)
          then π u else u) := by
  change gramEndpointSlotEquiv (n+2) ((gramFreshNewPortCoordinates n π)
    ((gramFreshIncomingCoordinates n) ((gramEndpointSlotEquiv (n+2)).symm
      (gramEndpointSlotEquiv (n+2) ((e,s),u)))))=_
  rw [Equiv.symm_apply_apply]
  rfl

/-- Old slots plus four genuinely new slots are all original global slots. -/
def gramFreshSlotEquiv (n : ℕ) (π : Equiv.Perm (Fin 2)) :
    GramWickSlot (n+1) ⊕ GramWickSlot 1 ≃ GramWickSlot (n+2) :=
  (Equiv.sumCongr (gramFreshFactorSlotEquiv (n+1)).symm
    (gramFreshFactorSlotEquiv 1).symm).trans
    ((gramFreshBaseFactorEquiv n).trans
      ((gramFreshFactorSlotEquiv (n+2)).trans (gramFreshSlotSwitch n π)))

def gramFreshOldSlot (n : ℕ) (π : Equiv.Perm (Fin 2)) :
    GramWickSlot (n+1) ↪ GramWickSlot (n+2) :=
  (Function.Embedding.inl).trans (gramFreshSlotEquiv n π).toEmbedding

def gramFreshNewSlot (n : ℕ) (π : Equiv.Perm (Fin 2)) :
    GramWickSlot 1 ↪ GramWickSlot (n+2) :=
  (Function.Embedding.inr).trans (gramFreshSlotEquiv n π).toEmbedding

theorem gramFreshOldSlot_apply (n : ℕ) (π : Equiv.Perm (Fin 2)) (x : GramWickSlot (n+1)) :
    gramFreshOldSlot n π x=gramFreshSlotEquiv n π (.inl x) := rfl

theorem gramFreshNewSlot_apply (n : ℕ) (π : Equiv.Perm (Fin 2)) (x : GramWickSlot 1) :
    gramFreshNewSlot n π x=gramFreshSlotEquiv n π (.inr x) := rfl

theorem gramFreshSlotEquiv_old (n : ℕ) (π : Equiv.Perm (Fin 2)) (x : GramWickSlot (n+1)) :
    gramFreshSlotEquiv n π (.inl x)=gramFreshSlotSwitch n π
      (gramFactorSlot (x.1.1.castSucc,x.1.2)) := rfl

theorem gramFreshSlotEquiv_new (n : ℕ) (π : Equiv.Perm (Fin 2)) (x : GramWickSlot 1) :
    gramFreshSlotEquiv n π (.inr x)=gramFreshSlotSwitch n π
      (gramFactorSlot (Fin.last (n+1),x.1.2)) := by
  rcases x with ⟨⟨e,u⟩,j⟩
  have he : e=0 := Subsingleton.elim _ _
  subst e
  rfl

@[simp] theorem gramFreshOldSlot_outgoing (n : ℕ) (π : Equiv.Perm (Fin 2))
    (e : Fin (n+1)) (u : Fin 2) :
    gramFreshOldSlot n π (gramOutgoingSlot e u)=gramOutgoingSlot e.castSucc u := by
  change gramFreshSlotEquiv n π (.inl (gramOutgoingSlot e u))=_
  rw [gramFreshSlotEquiv_old]
  change gramFreshSlotSwitch n π (gramEndpointSlot (e.castSucc,0) u)=_
  rw [gramFreshSlotSwitch_endpoint]
  simp [gramEndpointSlot,Fin.castSucc_ne_last]

@[simp] theorem gramFreshOldSlot_incoming_last (n : ℕ) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramFreshOldSlot n π (gramIncomingSlot (Fin.last n) u)=
      gramIncomingSlot (Fin.last (n+1)) (π u) := by
  change gramFreshSlotEquiv n π (.inl (gramIncomingSlot (Fin.last n) u))=_
  rw [gramFreshSlotEquiv_old]
  change gramFreshSlotSwitch n π (gramEndpointSlot ((Fin.last n).castSucc,1) u)=_
  rw [gramFreshSlotSwitch_endpoint]
  simp [gramEndpointSlot]

@[simp] theorem gramFreshOldSlot_incoming_other (n : ℕ) (π : Equiv.Perm (Fin 2))
    (e : Fin (n+1)) (he : e≠Fin.last n) (u : Fin 2) :
    gramFreshOldSlot n π (gramIncomingSlot e u)=gramIncomingSlot e.castSucc u := by
  have hne : e.castSucc≠Fin.last (n+1) := Fin.castSucc_ne_last e
  have hne' : e.castSucc≠(Fin.last n).castSucc := fun h => he (Fin.ext (congrArg (fun a : Fin (n+2) => a.val) h))
  change gramFreshSlotEquiv n π (.inl (gramIncomingSlot e u))=_
  rw [gramFreshSlotEquiv_old]
  change gramFreshSlotSwitch n π (gramEndpointSlot (e.castSucc,1) u)=_
  rw [gramFreshSlotSwitch_endpoint]
  simp [gramEndpointSlot,Equiv.swap_apply_of_ne_of_ne hne' hne,hne]

@[simp] theorem gramFreshNewSlot_outgoing (n : ℕ) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramFreshNewSlot n π (gramOutgoingSlot (0 : Fin 1) u)=
      gramOutgoingSlot (Fin.last (n+1)) (π u) := by
  change gramFreshSlotEquiv n π (.inr (gramOutgoingSlot (0 : Fin 1) u))=_
  rw [gramFreshSlotEquiv_new]
  change gramFreshSlotSwitch n π (gramEndpointSlot (Fin.last (n+1),0) u)=_
  rw [gramFreshSlotSwitch_endpoint]
  simp [gramEndpointSlot]

@[simp] theorem gramFreshNewSlot_incoming (n : ℕ) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramFreshNewSlot n π (gramIncomingSlot (0 : Fin 1) u)=
      gramIncomingSlot (Fin.castSucc (Fin.last n)) u := by
  change gramFreshSlotEquiv n π (.inr (gramIncomingSlot (0 : Fin 1) u))=_
  rw [gramFreshSlotEquiv_new]
  change gramFreshSlotSwitch n π (gramEndpointSlot (Fin.last (n+1),1) u)=_
  rw [gramFreshSlotSwitch_endpoint]
  simp [gramEndpointSlot,Fin.castSucc_ne_last]

/-- Exact inserted original mate permutation. -/
noncomputable def gramFreshInsertedPerm (n : ℕ) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing (n+1)) :
    Equiv.Perm (GramWickSlot (n+2)) :=
  (gramFreshSlotEquiv n π).symm.trans
    ((Equiv.sumCongr P.val gramOneLoopRawPairing.val).trans (gramFreshSlotEquiv n π))

@[simp] theorem gramFreshInsertedPerm_old (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (x : GramWickSlot (n+1)) :
    gramFreshInsertedPerm n π P (gramFreshOldSlot n π x)=gramFreshOldSlot n π (P.val x) := by
  simp only [gramFreshOldSlot_apply,gramFreshInsertedPerm,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

@[simp] theorem gramFreshInsertedPerm_new (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (x : GramWickSlot 1) :
    gramFreshInsertedPerm n π P (gramFreshNewSlot n π x)=
      gramFreshNewSlot n π (gramOneLoopRawPairing.val x) := by
  simp only [gramFreshNewSlot_apply,gramFreshInsertedPerm,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

private theorem gramFreshSlot_factor_injective {k : ℕ} :
    Function.Injective (fun x : GramWickSlot k => x.1) :=
  (gramFreshFactorSlotEquiv k).symm.injective

set_option maxRecDepth 4000 in
/-- No original Gaussian color is folded together by insertion. -/
noncomputable def gramFreshInsert (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) : GramRawPairing (n+2) := by
  refine ⟨gramFreshInsertedPerm n π P,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (gramFreshSlotEquiv n π).surjective x
    cases y with
    | inl y =>
      change gramFreshInsertedPerm n π P (gramFreshInsertedPerm n π P (gramFreshOldSlot n π y))=
        gramFreshOldSlot n π y
      rw [gramFreshInsertedPerm_old,gramFreshInsertedPerm_old,P.property.1]
    | inr y =>
      change gramFreshInsertedPerm n π P (gramFreshInsertedPerm n π P (gramFreshNewSlot n π y))=
        gramFreshNewSlot n π y
      rw [gramFreshInsertedPerm_new,gramFreshInsertedPerm_new,gramOneLoopRawPairing.property.1]
  · intro x h
    have he := gramFreshSlot_factor_injective h
    obtain ⟨y,rfl⟩ := (gramFreshSlotEquiv n π).surjective x
    cases y with
    | inl y =>
      change gramFreshInsertedPerm n π P (gramFreshOldSlot n π y)=gramFreshOldSlot n π y at he
      rw [gramFreshInsertedPerm_old] at he
      exact P.property.2 y (congrArg (fun z : GramWickSlot (n+1) => z.1)
        ((gramFreshOldSlot n π).injective he))
    | inr y =>
      change gramFreshInsertedPerm n π P (gramFreshNewSlot n π y)=gramFreshNewSlot n π y at he
      rw [gramFreshInsertedPerm_new] at he
      exact gramOneLoopRawPairing.property.2 y (congrArg (fun z : GramWickSlot 1 => z.1)
        ((gramFreshNewSlot n π).injective he))

@[simp] theorem gramFreshInsert_old (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (x : GramWickSlot (n+1)) :
    (gramFreshInsert n π P).val (gramFreshOldSlot n π x)=gramFreshOldSlot n π (P.val x) :=
  gramFreshInsertedPerm_old n π P x

@[simp] theorem gramFreshInsert_new (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (x : GramWickSlot 1) :
    (gramFreshInsert n π P).val (gramFreshNewSlot n π x)=
      gramFreshNewSlot n π (gramOneLoopRawPairing.val x) :=
  gramFreshInsertedPerm_new n π P x

/-- Reading the actual inserted old mate recovers the exact original slot. -/
theorem gramFreshInsert_restrict_old (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (x : GramWickSlot (n+1)) :
    (gramFreshSlotEquiv n π).symm
      ((gramFreshInsert n π P).val (gramFreshOldSlot n π x))=.inl (P.val x) := by
  rw [gramFreshInsert_old]
  exact (gramFreshSlotEquiv n π).symm_apply_apply (.inl (P.val x))

theorem gramFreshInsert_injective (n : ℕ) (π : Equiv.Perm (Fin 2)) :
    Function.Injective (gramFreshInsert n π) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro x
  apply (gramFreshOldSlot n π).injective
  exact (gramFreshInsert_old n π P x).symm.trans
    ((congrArg (fun R : GramRawPairing (n+2) => R.val (gramFreshOldSlot n π x)) h).trans
      (gramFreshInsert_old n π Q x))

/-- The new sample's incoming original factor reads the retained orientation. -/
@[simp] theorem gramFreshInsert_fresh_incoming_mate (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (u : Fin 2) :
    (gramFreshInsert n π P).val (gramIncomingSlot (Fin.castSucc (Fin.last n)) u)=
      gramOutgoingSlot (Fin.last (n+1)) (π u) := by
  rw [←gramFreshNewSlot_incoming n π u,gramFreshInsert_new,
    gramOneLoopRawPairing_incoming,gramFreshNewSlot_outgoing]

/-- Both the original pairing and the literal port orientation are recoverable. -/
theorem gramFreshInsert_joint_injective (n : ℕ) :
    Function.Injective (fun data : Equiv.Perm (Fin 2) × GramRawPairing (n+1) =>
      gramFreshInsert n data.1 data.2) := by
  intro a b h
  have hπ : a.1=b.1 := by
    apply Equiv.ext
    intro u
    have hm := congrArg (fun R : GramRawPairing (n+2) =>
      R.val (gramIncomingSlot (Fin.castSucc (Fin.last n)) u)) h
    rw [gramFreshInsert_fresh_incoming_mate,gramFreshInsert_fresh_incoming_mate] at hm
    have hc := congrArg (fun x : GramWickSlot (n+2) => (gramFactorCoordinate x.1).2) hm
    simpa only [gramOutgoingSlot_coordinate] using hc
  apply Prod.ext hπ
  apply gramFreshInsert_injective n a.1
  simpa only [hπ] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_kernel` -/

section

/-! # Actual generated kernels of one fresh-sample insertion

A new sample is a genuinely separate generated class. The two new-edge
coordinate ports inherit the old last-edge coordinate classes through the
retained Fin2 orientation. No numerical distinctness across classes is
imposed, and the original mate permutation is unchanged on old slots.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

private theorem freshSlotCases {k : ℕ} (x : GramWickSlot k) :
    (∃ e u,x=gramOutgoingSlot e u) ∨ ∃ e u,x=gramIncomingSlot e u := by
  rcases x with ⟨⟨e,u⟩,j⟩
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  fin_cases u
  · exact .inl ⟨e,0,rfl⟩
  · exact .inl ⟨e,1,rfl⟩
  · exact .inr ⟨e,0,rfl⟩
  · exact .inr ⟨e,1,rfl⟩

private theorem freshNextLast (n : ℕ) : nextIndex (Fin.last n)=(0 : Fin (n+1)) := by
  apply Fin.ext
  change (n+1)%(n+1)=0
  exact Nat.mod_self _

theorem freshNextOldLast (n : ℕ) :
    nextIndex (Fin.castSucc (Fin.last n))=Fin.last (n+1) := by
  apply Fin.ext
  change (n+1)%(n+2)=n+1
  exact Nat.mod_eq_of_lt (by omega)

theorem freshNextOther (n : ℕ) (e : Fin (n+1)) (he : e≠Fin.last n) :
    nextIndex e.castSucc=(nextIndex e).castSucc := by
  have hv : e.val≠n := fun h => he (Fin.ext h)
  have hl : e.val+1< n+1 := by have hh:=e.isLt;omega
  apply Fin.ext
  change (e.val+1)%(n+2)=(e.val+1)%(n+1)
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt hl]

/-- A literal coordinate section uses the old edge, with no chosen quotient representatives. -/
def gramFreshCoordinateSection (n : ℕ) :
    GramCoordinateOccurrence (n+1) ↪ GramCoordinateOccurrence (n+2) :=
  (Fin.castSuccEmb : Fin (n+1) ↪ Fin (n+2)).prodMap (Function.Embedding.refl _)

/-- Collapse the new edge's port through exactly the retained orientation. -/
def gramFreshCoordinateCollapse (n : ℕ) (π : Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence (n+2)) : GramCoordinateOccurrence (n+1) :=
  Fin.lastCases (Fin.last n,π.symm c.2) (fun e => (e,c.2)) c.1

@[simp] theorem gramFreshCoordinateCollapse_section (n : ℕ) (π : Equiv.Perm (Fin 2))
    (c : GramCoordinateOccurrence (n+1)) :
    gramFreshCoordinateCollapse n π (gramFreshCoordinateSection n c)=c := by
  rcases c with ⟨e,u⟩
  simp [gramFreshCoordinateCollapse,gramFreshCoordinateSection]

@[simp] theorem gramFreshCoordinateCollapse_last (n : ℕ) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramFreshCoordinateCollapse n π (Fin.last (n+1),u)=(Fin.last n,π.symm u) := by
  simp [gramFreshCoordinateCollapse]

@[simp] theorem gramFreshOldSlot_sample (n : ℕ) (π : Equiv.Perm (Fin 2))
    (x : GramWickSlot (n+1)) :
    gramFactorSample (gramFreshOldSlot n π x).1=(gramFactorSample x.1).castSucc := by
  rcases freshSlotCases x with ⟨e,u,rfl⟩|⟨e,u,rfl⟩
  · simp only [gramFreshOldSlot_outgoing,gramOutgoingSlot_sample]
  · by_cases he : e=Fin.last n
    · subst e
      simp only [gramFreshOldSlot_incoming_last,gramIncomingSlot_sample,freshNextLast]
      rfl
    · simp only [gramFreshOldSlot_incoming_other n π e he,gramIncomingSlot_sample,freshNextOther n e he]

@[simp] theorem gramFreshNewSlot_sample (n : ℕ) (π : Equiv.Perm (Fin 2))
    (x : GramWickSlot 1) : gramFactorSample (gramFreshNewSlot n π x).1=Fin.last (n+1) := by
  rcases freshSlotCases x with ⟨e,u,rfl⟩|⟨e,u,rfl⟩
  · have he : e=0 := Subsingleton.elim _ _
    subst e
    simp only [gramFreshNewSlot_outgoing,gramOutgoingSlot_sample]
  · have he : e=0 := Subsingleton.elim _ _
    subst e
    simp only [gramFreshNewSlot_incoming,gramIncomingSlot_sample,freshNextOldLast]

@[simp] theorem gramFreshOldSlot_coordinate_collapse (n : ℕ) (π : Equiv.Perm (Fin 2))
    (x : GramWickSlot (n+1)) :
    gramFreshCoordinateCollapse n π (gramFactorCoordinate (gramFreshOldSlot n π x).1)=
      gramFactorCoordinate x.1 := by
  rcases freshSlotCases x with ⟨e,u,rfl⟩|⟨e,u,rfl⟩
  · simp [gramFreshCoordinateCollapse,gramFreshOldSlot_outgoing]
  · by_cases he : e=Fin.last n
    · subst e
      simp [gramFreshOldSlot_incoming_last,gramFreshCoordinateCollapse]
    · simp [gramFreshOldSlot_incoming_other n π e he,gramFreshCoordinateCollapse]

@[simp] theorem gramFreshNewSlot_coordinate_collapse (n : ℕ) (π : Equiv.Perm (Fin 2))
    (x : GramWickSlot 1) :
    gramFreshCoordinateCollapse n π (gramFactorCoordinate (gramFreshNewSlot n π x).1)=
      (Fin.last n,(gramFactorCoordinate x.1).2) := by
  rcases freshSlotCases x with ⟨e,u,rfl⟩|⟨e,u,rfl⟩
  · have he : e=0 := Subsingleton.elim _ _
    subst e
    simp [gramFreshNewSlot_outgoing,gramFreshCoordinateCollapse]
  · have he : e=0 := Subsingleton.elim _ _
    subst e
    simp [gramFreshNewSlot_incoming,gramFreshCoordinateCollapse]

noncomputable def gramFreshSampleLabel (n : ℕ) (P : GramRawPairing (n+1))
    (i : Fin (n+2)) : Quotient (gramSampleSetoid P) ⊕ Unit :=
  Fin.lastCases (.inr ()) (fun e => .inl (Quotient.mk _ e)) i

@[simp] theorem gramFreshSampleLabel_old (n : ℕ) (P : GramRawPairing (n+1)) (i : Fin (n+1)) :
    gramFreshSampleLabel n P i.castSucc=.inl (Quotient.mk _ i) := by
  simp [gramFreshSampleLabel]

@[simp] theorem gramFreshSampleLabel_last (n : ℕ) (P : GramRawPairing (n+1)) :
    gramFreshSampleLabel n P (Fin.last (n+1))=.inr () := by simp [gramFreshSampleLabel]

theorem gramFreshSampleSetoid_le_label_kernel (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramSampleSetoid (gramFreshInsert n π P)≤ Setoid.ker (gramFreshSampleLabel n P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramFreshSlotEquiv n π).surjective x
    cases y with
    | inl y =>
      change gramFreshSampleLabel n P
        (gramFactorSample ((gramFreshInsert n π P).val (gramFreshOldSlot n π y)).1)=
          gramFreshSampleLabel n P (gramFactorSample (gramFreshOldSlot n π y).1)
      rw [gramFreshInsert_old,gramFreshOldSlot_sample,gramFreshOldSlot_sample,
        gramFreshSampleLabel_old,gramFreshSampleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate y)))
    | inr y =>
      change gramFreshSampleLabel n P
        (gramFactorSample ((gramFreshInsert n π P).val (gramFreshNewSlot n π y)).1)=
          gramFreshSampleLabel n P (gramFactorSample (gramFreshNewSlot n π y).1)
      rw [gramFreshInsert_new,gramFreshNewSlot_sample,gramFreshNewSlot_sample]

theorem gramFreshSampleSetoid_old_lift (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramSampleSetoid P≤ Setoid.comap Fin.castSucc (gramSampleSetoid (gramFreshInsert n π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    have hg := Relation.EqvGen.rel _ _
      (GramSampleStep.mate (P := gramFreshInsert n π P) (gramFreshOldSlot n π x))
    change (gramSampleSetoid (gramFreshInsert n π P)).r
      (gramFactorSample ((gramFreshInsert n π P).val (gramFreshOldSlot n π x)).1)
      (gramFactorSample (gramFreshOldSlot n π x).1) at hg
    change (gramSampleSetoid (gramFreshInsert n π P)).r
      (gramFactorSample (P.val x).1).castSucc (gramFactorSample x.1).castSucc
    simpa only [gramFreshInsert_old,gramFreshOldSlot_sample] using hg

theorem gramFreshSampleLabel_kernel_le (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Setoid.ker (gramFreshSampleLabel n P)≤ gramSampleSetoid (gramFreshInsert n π P) := by
  intro a b h
  change gramFreshSampleLabel n P a=gramFreshSampleLabel n P b at h
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (gramSampleSetoid _).refl _
    | cast e => simp only [gramFreshSampleLabel_last,gramFreshSampleLabel_old] at h;cases h
  | cast e =>
    induction b using Fin.lastCases with
    | last => simp only [gramFreshSampleLabel_last,gramFreshSampleLabel_old] at h;cases h
    | cast f =>
      simp only [gramFreshSampleLabel_old] at h
      exact gramFreshSampleSetoid_old_lift n π P (Quotient.exact (Sum.inl.inj h))

theorem gramFreshSampleSetoid_eq_label_kernel (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    gramSampleSetoid (gramFreshInsert n π P)=Setoid.ker (gramFreshSampleLabel n P) :=
  le_antisymm (gramFreshSampleSetoid_le_label_kernel n π P) (gramFreshSampleLabel_kernel_le n π P)

noncomputable def gramFreshSampleQuotientMap (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Quotient (gramSampleSetoid (gramFreshInsert n π P)) → Quotient (gramSampleSetoid P) ⊕ Unit :=
  Quotient.lift (gramFreshSampleLabel n P)
    (fun _ _ h => gramFreshSampleSetoid_le_label_kernel n π P h)

noncomputable def gramFreshSampleQuotientEquiv (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) :
    Quotient (gramSampleSetoid (gramFreshInsert n π P)) ≃ Quotient (gramSampleSetoid P) ⊕ Unit := by
  apply Equiv.ofBijective (gramFreshSampleQuotientMap n π P)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (gramFreshSampleLabel_kernel_le n π P h)
  · intro a
    cases a with
    | inl C =>
      induction C using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ c.castSucc,gramFreshSampleLabel_old n P c⟩
    | inr u =>
      cases u
      exact ⟨Quotient.mk _ (Fin.last (n+1)),gramFreshSampleLabel_last n P⟩

theorem gramFreshSampleClasses_card (n : ℕ) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing (n+1)) :
    Nat.card (Quotient (gramSampleSetoid (gramFreshInsert n π P)))=
      Nat.card (Quotient (gramSampleSetoid P))+1 := by
  rw [Nat.card_congr (gramFreshSampleQuotientEquiv n π P),Nat.card_sum]
  simp only [show Nat.card Unit=1 from Nat.card_unique]

end EllipsoidFitting.Graph.CompressedLiftGram

end
