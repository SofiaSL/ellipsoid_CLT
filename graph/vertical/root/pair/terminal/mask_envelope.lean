import graph.vertical.root.pair.terminal.feasible_profile_resources

/-!
# Mask envelope

This module collects the following parts, each in its own section:

- `profile_range`: Packet counts and actual finite profile coordinates have literal original-slot bounds. This is a cardinal range, not a chosen classifier.
- `mask_envelope`: Pointwise scalar majorization is derived for every mask in the literal original filtered seed sum. The mask's e remains distinct from the e of the actual original pattern. The complete M! is retained.
-/

/-! ## `profile_range` -/

section

/-! Packet counts and actual finite profile coordinates have literal
original-slot bounds. This is a cardinal range, not a chosen classifier. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
variable {X R : Type} [Fintype X] [Fintype R]

omit [Fintype X] in
private theorem packet_counts_eq_length (p : List (Packet X)) :
    (rowControls p).length+(circleLengths p).length=p.length := by
  induction p with
  | nil=>rfl
  | cons a p ih=>cases a <;> simp only [rowControls,circleLengths,List.length_cons] <;> omega

 theorem encode_packet_length_le_fuel (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) :
    (encode D hD fuel P K hA hAP hKP).length ≤ fuel := by
  induction fuel generalizing K with
  | zero=>exact Nat.le_refl _
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,List.length_nil]
      exact Nat.zero_le _
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        simpa only [encode,dite_eq_right hK,dite_eq_left hr,List.length_cons] using Nat.succ_le_succ hi
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        simpa only [encode,dite_eq_right hK,dite_eq_right hr,List.length_cons] using Nat.succ_le_succ hi

 theorem wholeRun_packet_counts_le_slots (D : Data X R) (hD : Covered D)
    (P : Wick.Pairing (id : X→ X)) :
    (rowControls (wholeRun D hD P)).length+(circleLengths (wholeRun D hD P)).length ≤ Nat.card X := by
  rw [packet_counts_eq_length]
  exact (encode_packet_length_le_fuel D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P)).trans_eq
      (Nat.card_eq_fintype_card).symm
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open RootPairTrace MatchingEdges MatchingFiber RootPairAngular
open RootPairTrace.MaskedAlternating.Profile
open MatchingEdges.AlternatingSlots.Canonical.WholeComponent
variable {q : ℕ}

noncomputable def envelopeSize (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℕ:=1+slotBudget σ h

variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

include hσ in
theorem originalSlots_le_of_length (hL : (∑j,L j) ≤ lengthBudget σ h) :
    Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))) ≤ slotBudget σ h := by
  rw [originalProfile_slots_card σ κ hσ L,compact_slots_card σ κ L]
  have hr:=retainedSlot_card_le_original σ κ hσ
  simp only [Fintype.card_fin] at hr
  dsimp only [slotBudget]
  omega

theorem originalRows_le_of_length (hL : (∑j,L j) ≤ lengthBudget σ h) :
    Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L)) ≤ envelopeSize σ h := by
  have hr:=physicalRow_card_add_copies_eq_edges (stemFamily σ (sourceProfile L)) (gramProfile L)
  rw [originalProfile_edgeCount] at hr
  simp only [Fintype.card_fin,edgeCountAt,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hr
  rw [←Nat.card_eq_fintype_card]
  dsimp only [envelopeSize,slotBudget,lengthBudget] at *
  omega

theorem layer_packet_count_le (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (P : RawLayerAt σ κ L h) :
    layerRows σ κ L hσ h hq P+layerCircles σ κ L hσ h hq P ≤ slotBudget σ h := by
  have hp:=wholeRun_packet_counts_le_slots
    (datum (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
      (layerSeed σ κ L hσ h P))
    (covered (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
      (layerSeed σ κ L hσ h P) (by omega : 0<2*q))
    (rawSlotMatching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P.val))
  exact hp.trans (originalSlots_le_of_length σ κ L hσ h hL)

theorem actualProfiles_fields_le_size (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    v.mask ≤ envelopeSize σ h ∧ v.added ≤ envelopeSize σ h ∧
      v.anchored ≤ envelopeSize σ h ∧ v.rows ≤ envelopeSize σ h ∧
      v.circles ≤ envelopeSize σ h ∧ v.addresses ≤ envelopeSize σ h := by
  have hs:=actualProfiles_mask_le σ κ L hσ h hq v hv
  have hj:=actualProfiles_joint_address_le σ κ L hσ h hq v hv
  have hp : v.rows+v.circles ≤ slotBudget σ h := by
    obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
    exact layer_packet_count_le σ κ L hσ h hL hq P
  dsimp only [envelopeSize,slotBudget,lengthBudget] at *
  omega

private theorem index_tuple_injective : Function.Injective
    (fun v : Index=>(v.mask,v.added,v.anchored,v.rows,v.circles,v.addresses)) := by
  rintro ⟨s,M,kA,r,c,a⟩ ⟨s',M',kA',r',c',a'⟩ hh
  simp only [Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

noncomputable def boundedProfileCode (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : actualProfiles σ κ L hσ h hq) :
    Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1)×
      Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1) := by
  let H:=actualProfiles_fields_le_size σ κ L hσ h hL hq v.val v.property
  exact (⟨v.val.mask,Nat.lt_succ_of_le H.1⟩,⟨v.val.added,Nat.lt_succ_of_le H.2.1⟩,
    ⟨v.val.anchored,Nat.lt_succ_of_le H.2.2.1⟩,⟨v.val.rows,Nat.lt_succ_of_le H.2.2.2.1⟩,
    ⟨v.val.circles,Nat.lt_succ_of_le H.2.2.2.2.1⟩,⟨v.val.addresses,Nat.lt_succ_of_le H.2.2.2.2.2⟩)

theorem boundedProfileCode_injective (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    Function.Injective (boundedProfileCode σ κ L hσ h hL hq) := by
  intro v w he
  have hh:=congrArg (fun p : Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1)×
      Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1)×Fin (envelopeSize σ h+1)×
      Fin (envelopeSize σ h+1)=>(p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,p.2.2.2.2.2.val)) he
  change (v.val.mask,v.val.added,v.val.anchored,v.val.rows,v.val.circles,v.val.addresses)=
    (w.val.mask,w.val.added,w.val.anchored,w.val.rows,w.val.circles,w.val.addresses) at hh
  exact Subtype.ext (index_tuple_injective hh)

theorem actualProfiles_card_le_size_power (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    Nat.card (actualProfiles σ κ L hσ h hq) ≤ (envelopeSize σ h+1)^6 := by
  have hi:=Nat.card_le_card_of_injective (boundedProfileCode σ κ L hσ h hL hq)
    (boundedProfileCode_injective σ κ L hσ h hL hq)
  simpa only [Nat.card_prod,Nat.card_fin,pow_succ,pow_zero,one_mul,mul_one,Nat.mul_assoc] using hi

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `mask_envelope` -/

section

/-! Pointwise scalar majorization is derived for every mask in the
literal original filtered seed sum. The mask's e remains distinct from
the e of the actual original pattern. The complete M! is retained. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open RootPairTrace MatchingEdges MatchingFiber RootPairAngular
open RootPairTrace.MaskedAlternating.Profile
variable {q : ℕ}

def seedScalarTerm (s K e M kA r c a W R : ℕ) : ℕ:=
  (s/2+1)*((R-K)^M*
    (((e+1)*(512^(K+e)*(K+e)^(K/2+kA-M+4*e)))*(4*K+2*M)^M*2^(4*K+2*M))*W^s)*
    W^a*2^r*2^(r+c+a)

private theorem scalar_seed_term_le (s K e M kA r c a W R V p : ℕ)
    (hV : 0< V) (hR : R ≤ V) (hW : W ≤ V) (hK : K+e ≤ V) (hp : 4*K+2*M ≤ V)
    (hs : s/2+1 ≤ V) (he : e+1 ≤ V) (hr : r ≤ V) (hc : r+c+a ≤ 3*V)
    (hd : s+2*M+a+(K/2+kA-M+4*e) ≤ p-s) :
    seedScalarTerm s K e M kA r c a W R ≤ 2^(16*V)*V^(p-s) := by
  let n:=K/2+kA-M+4*e
  have h2V : V ≤ 2^V:=V.lt_two_pow_self.le
  have hs' : s/2+1 ≤ 2^V:=hs.trans h2V
  have he' : e+1 ≤ 2^V:=he.trans h2V
  have hR' : (R-K)^M ≤ V^M:=Nat.pow_le_pow_left ((Nat.sub_le R K).trans hR) M
  have hW' : W^s ≤ V^s:=Nat.pow_le_pow_left hW s
  have hWa : W^a ≤ V^a:=Nat.pow_le_pow_left hW a
  have hKn : (K+e)^n ≤ V^n:=Nat.pow_le_pow_left hK n
  have hMp : (4*K+2*M)^M ≤ V^M:=Nat.pow_le_pow_left hp M
  have hbit : 2^(4*K+2*M) ≤ 2^V:=Nat.pow_le_pow_right (by omega) hp
  have hrbit : 2^r ≤ 2^V:=Nat.pow_le_pow_right (by omega) hr
  have hcbit : 2^(r+c+a) ≤ 2^(3*V):=Nat.pow_le_pow_right (by omega) hc
  have h512 : 512^(K+e) ≤ 2^(9*V) := by
    calc
      _=(2^9)^(K+e):=by norm_num
      _=2^(9*(K+e)):=(pow_mul 2 9 (K+e)).symm
      _ ≤ _:=Nat.pow_le_pow_right (by omega) (by omega)
  have htwo : 2^V*2^V*2^(9*V)*2^V*2^V*2^(3*V)=2^(16*V) := by
    rw [←pow_add,←pow_add,←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  calc
    _ ≤ (2^V)*(V^M*((2^V)*(2^(9*V)*V^n)*(V^M)*2^V)*V^s)*V^a*2^V*2^(3*V) := by
      unfold seedScalarTerm
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul
        · apply Nat.mul_le_mul
          · apply Nat.mul_le_mul
            · exact hs'
            · apply Nat.mul_le_mul
              · apply Nat.mul_le_mul
                · exact hR'
                · apply Nat.mul_le_mul
                  · apply Nat.mul_le_mul
                    · exact Nat.mul_le_mul he' (Nat.mul_le_mul h512 hKn)
                    · exact hMp
                  · exact hbit
              · exact hW'
          · exact hWa
        · exact hrbit
      · exact hcbit
    _=(2^V*2^V*2^(9*V)*2^V*2^V*2^(3*V))*(V^M*V^n*V^M*V^s*V^a) := by ac_rfl
    _=2^(16*V)*V^(s+2*M+a+n) := by
      rw [htwo]
      congr 1
      simp only [←pow_add]
      congr 1
      omega
    _ ≤ _:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hV hd)

abbrev EnvelopeMask (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (v : Index):=
  Filtered.GoodMask (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)

noncomputable local instance envelopeMaskFintype (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (v : Index) :
    Fintype (EnvelopeMask σ κ L hσ h v):=Fintype.ofFinite _

variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

noncomputable def maskRootCount (v : Index) (A : EnvelopeMask σ κ L hσ h v) : ℕ:=
  (MaskedSeed.roots (stemFamily σ (sourceProfile L)) κ (gramProfile L) A.val.val.val).card
noncomputable def maskExceptions (v : Index) (A : EnvelopeMask σ κ L hσ h v) : ℕ:=
  Filtered.maskExceptionCount (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored A.val
noncomputable def maskScalarTerm (v : Index) (A : EnvelopeMask σ κ L hσ h v) : ℕ:=
  seedScalarTerm v.mask (maskRootCount σ κ L hσ h v A) (maskExceptions σ κ L hσ h v A)
    v.added v.anchored v.rows v.circles v.addresses
    (Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))))
    (Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L)))

theorem envelopeMask_card_le_slots_power (v : Index) :
    Nat.card (EnvelopeMask σ κ L hσ h v) ≤ 
      Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L)))^v.mask := by
  let f : EnvelopeMask σ κ L hσ h v→ MaskedSeed.Mask (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask:=fun A=>A.val.val
  have hf : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    apply Subtype.ext
    exact he
  have hi:=Nat.card_le_card_of_injective f hf
  have hm:=MaskedSeed.mask_card_le_choose (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask
  have hc:=(hi.trans hm).trans (Nat.choose_le_pow _ _)
  simpa only [Nat.card_eq_fintype_card] using hc

theorem envelopeMask_card_le_size_power (hL : (∑j,L j) ≤ lengthBudget σ h) (v : Index) :
    Nat.card (EnvelopeMask σ κ L hσ h v) ≤ (envelopeSize σ h)^v.mask := by
  have hw:=(originalSlots_le_of_length σ κ L hσ h hL).trans
    (show slotBudget σ h ≤ envelopeSize σ h from by dsimp only [envelopeSize];omega)
  exact (envelopeMask_card_le_slots_power σ κ L hσ h v).trans (Nat.pow_le_pow_left hw _)

theorem maskRootCount_le (v : Index) (A : EnvelopeMask σ κ L hσ h v) :
    maskRootCount σ κ L hσ h v A ≤ 2*q+v.mask := by
  have hk:=MaskedSeed.roots_card_le (stemFamily σ (sourceProfile L)) κ (gramProfile L) A.val.val.val
  rw [A.val.val.property.2] at hk
  dsimp only [maskRootCount]
  simpa only [Fintype.card_fin] using hk

theorem maskScalarTerm_le (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) (A : EnvelopeMask σ κ L hσ h v) :
    maskScalarTerm σ κ L hσ h v A ≤ 
      2^(16*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h-v.mask) := by
  let V:=envelopeSize σ h
  let K:=maskRootCount σ κ L hσ h v A
  let e:=maskExceptions σ κ L hσ h v A
  have hs:=actualProfiles_mask_le σ κ L hσ h hq v hv
  have hM:=actualProfiles_added_le σ κ L hσ h hq v hv
  have hj:=actualProfiles_joint_address_le σ κ L hσ h hq v hv
  have hK : K ≤ 2*q+v.mask:=maskRootCount_le σ κ L hσ h v A
  have he : e ≤ 22*h:=A.property
  have hf:=actualProfiles_fields_le_size σ κ L hσ h hL hq v hv
  have hW : Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))) ≤ V :=
    (originalSlots_le_of_length σ κ L hσ h hL).trans (by dsimp only [V,envelopeSize];omega)
  have hR : Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L)) ≤ V :=
    originalRows_le_of_length (σ:=σ) (L:=L) (h:=h) hL
  have hd:=clipped_address_exponent_le hs he hK hM hj
  have hdeg : v.mask+2*v.added+v.addresses+(K/2+v.anchored-v.added+4*e) ≤ 3*q+292*h-v.mask := by omega
  apply scalar_seed_term_le v.mask K e v.added v.anchored v.rows v.circles v.addresses _ _ V (3*q+292*h)
  · dsimp only [V,envelopeSize];omega
  · exact hR
  · exact hW
  · dsimp only [V,envelopeSize,slotBudget,lengthBudget];omega
  · dsimp only [V,envelopeSize,slotBudget,lengthBudget];omega
  · dsimp only [V,envelopeSize,slotBudget,lengthBudget];omega
  · dsimp only [V,envelopeSize,slotBudget,lengthBudget];omega
  · exact hf.2.2.2.1
  · dsimp only [V] at *;omega
  · exact hdeg

theorem profileNumerator_eq_sum_maskTerms (v : Index) :
    profileNumerator σ κ L hσ h v=∑A : EnvelopeMask σ κ L hσ h v,maskScalarTerm σ κ L hσ h v A := by
  simp only [profileNumerator,Filtered.seedEnvelope,Finset.sum_mul]
  rfl

theorem profileNumerator_le (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    profileNumerator σ κ L hσ h v ≤ 2^(16*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) := by
  let V:=envelopeSize σ h
  have hs : v.mask ≤ 3*q+292*h := by
    have hm:=actualProfiles_mask_le σ κ L hσ h hq v hv
    omega
  rw [profileNumerator_eq_sum_maskTerms]
  calc
    _ ≤ ∑A : EnvelopeMask σ κ L hσ h v,2^(16*V)*V^(3*q+292*h-v.mask) := by
      apply Finset.sum_le_sum
      intro A hA
      exact maskScalarTerm_le σ κ L hσ h hL hq v hv A
    _=Nat.card (EnvelopeMask σ κ L hσ h v)*(2^(16*V)*V^(3*q+292*h-v.mask)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
    _ ≤ V^v.mask*(2^(16*V)*V^(3*q+292*h-v.mask)) :=
      Nat.mul_le_mul_right _ (envelopeMask_card_le_size_power σ κ L hσ h hL v)
    _=2^(16*V)*V^(3*q+292*h) := by
      rw [mul_left_comm,←pow_add,Nat.add_sub_of_le hs]

/-- The genuine unordered M! remains in the scalar profile bound. -/
theorem profileTerm_le_div_factorial (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    (profileNumerator σ κ L hσ h v : ℝ)/(v.added.factorial : ℝ) ≤ 
      ((2^(16*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ)/(v.added.factorial : ℝ) := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast profileNumerator_le σ κ L hσ h hL hq v hv)
    (by positivity)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
