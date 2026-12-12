import graph.alternating.matching_whole_component_recovery
import graph.alternating.matching

/-!
# Matching sharp profile count

This module collects the following parts, each in its own section:

- `matching_component_profile_budget`: The actual alternating queues spend each continuation class once
- `matching_sharp_profile_count`: Sharp original-slot profile count with one bit per whole row class
-/

/-! ## `matching_component_profile_budget` -/

section

/-! # The actual alternating queues spend each continuation class once

Missing classes are computed from the original known domain. Recovering
one whole class erases exactly that class from the corresponding missing
set; every other update only decreases missing sets. Thus the continuation
sums and row orientation count are consequences of the literal process,
not profile premises or an independently supplied decoder certificate.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber FiniteIncidence QuarticComponent
variable {X R A : Type*} [Fintype X] [Fintype R] [Fintype A]
noncomputable local instance (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
noncomputable local instance (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

noncomputable def missingClasses (s : Setoid A) (f : X→ A) (K : Finset X) : Finset (Quotient s):=
  Finset.univ.filter (fun C=>∃z,z∉K ∧ Quotient.mk s (f z)=C)

noncomputable def classSlots (s : Setoid A) (f : X→ A) (C : Quotient s) : Finset X:=
  Finset.univ.filter (fun z=>Quotient.mk s (f z)=C)

omit [Fintype X] in
noncomputable def missingCost (s : Setoid A) (f : X→ A) (w : Quotient s→ℕ) (K : Finset X) : ℕ:=
  ∑C∈missingClasses s f K,w C

 theorem missingClasses_antitone (s : Setoid A) (f : X→ A) {K L : Finset X} (h : K⊆L) :
    missingClasses s f L⊆missingClasses s f K:=by
  intro C hC
  obtain ⟨z,hz,he⟩:=(Finset.mem_filter.mp hC).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨z,fun hzK=>hz (h hzK),he⟩⟩

 theorem missingCost_antitone (s : Setoid A) (f : X→ A) (w : Quotient s→ℕ)
    {K L : Finset X} (h : K⊆L) : missingCost s f w L ≤ missingCost s f w K:=
  Finset.sum_le_sum_of_subset (missingClasses_antitone s f h)

 theorem missingClasses_class_update (s : Setoid A) (f : X→ A) (K : Finset X) (C : Quotient s) :
    missingClasses s f (K∪classSlots s f C)=(missingClasses s f K).erase C:=by
  ext D
  constructor
  · intro hD
    obtain ⟨z,hz,hzD⟩:=(Finset.mem_filter.mp hD).2
    have hn : D≠C:=by
      intro he
      exact hz (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzD.trans he⟩))
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨z,fun hzK=>hz (Finset.mem_union_left _ hzK),hzD⟩⟩⟩
  · intro hD
    obtain ⟨hne,hD⟩:=Finset.mem_erase.mp hD
    obtain ⟨z,hz,hzD⟩:=(Finset.mem_filter.mp hD).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,⟨z,?_,hzD⟩⟩
    intro hzU
    rcases Finset.mem_union.mp hzU with hzK|hzC
    · exact hz hzK
    · exact hne (hzD.symm.trans (Finset.mem_filter.mp hzC).2)

 theorem missingCost_class_update (s : Setoid A) (f : X→ A) (w : Quotient s→ℕ)
    (K : Finset X) (C : Quotient s) (hC : C∈missingClasses s f K) :
    w C+missingCost s f w (K∪classSlots s f C)=missingCost s f w K:=by
  unfold missingCost
  rw [missingClasses_class_update]
  simpa only [Nat.add_comm] using Finset.sum_erase_add (missingClasses s f K) w hC

 omit [Fintype X] in
 theorem circle_pair_relation_iff (P Q : Wick.Pairing (id : X→ X)) (x y : X) :
    (pairSetoid P Q).r x y ↔ (imageSetoid P (edgeOf Q)).r (edgeOf Q x) (edgeOf Q y):=by
  have hf : ∀x y,edgeOf Q x=edgeOf Q y ↔ (matchingSetoid Q).r x y:=edgeOf_eq_iff Q
  constructor
  · intro h
    exact Quotient.exact (pairSetoid_le_image P Q (edgeOf Q) hf h)
  · intro h
    have hh:=imageSetoid_le_fiberLabel P Q (edgeOf Q) hf h
    change fiberLabel P Q (edgeOf Q) (edgeOf Q x)=fiberLabel P Q (edgeOf Q) (edgeOf Q y) at hh
    rw [fiberLabel_image P Q (edgeOf Q) hf,fiberLabel_image P Q (edgeOf Q) hf] at hh
    exact Quotient.exact (Sum.inl.inj hh)

 theorem rowClassUpdate_eq_class (D : Data X R) (P : Wick.Pairing (id : X→ X)) (K : Finset X) (x : X) :
    rowClassUpdate D P K x=K∪classSlots (imageSetoid P D.row) D.row (Quotient.mk _ (D.row x)):=by
  apply congrArg (fun U=>K∪U)
  ext z
  simp only [QuarticComponent.originalRowClassSlots,classSlots,Finset.mem_filter,
    Finset.mem_univ,true_and,Quotient.eq]

 theorem circleUpdate_eq_class (P Q : Wick.Pairing (id : X→ X)) (K : Finset X) (x : X) :
    circleUpdate P Q K x=K∪classSlots (imageSetoid P (edgeOf Q)) (edgeOf Q) (Quotient.mk _ (edgeOf Q x)):=by
  apply congrArg (fun U=>K∪U)
  ext z
  simp only [circleClassSlots,classSlots,Finset.mem_filter,Finset.mem_univ,true_and,Quotient.eq]
  exact circle_pair_relation_iff P Q z x

noncomputable def rowPotential (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (g : ℕ→ℕ) (K : Finset X) : ℕ:=
  missingCost (imageSetoid P D.row) D.row (fun C=>g ((quotientPhysicalSupport _ C).card-2)) K

noncomputable def circlePotential (P Q : Wick.Pairing (id : X→ X))
    (g : ℕ→ℕ) (K : Finset X) : ℕ:=
  missingCost (imageSetoid P (edgeOf Q)) (edgeOf Q) (fun C=>g ((quotientPhysicalSupport _ C).card-2)) K

 theorem rowPotential_drop (D : Data X R) (P : Wick.Pairing (id : X→ X)) (g : ℕ→ℕ)
    (K : Finset X) (x y : X) (hy : y∉K) (hr : D.row x=D.row y) :
    g (rowSize D P x-2)+rowPotential D P g (rowClassUpdate D P K x)=rowPotential D P g K:=by
  rw [rowClassUpdate_eq_class]
  unfold rowPotential rowSize
  apply missingCost_class_update (imageSetoid P D.row) D.row
    (fun C=>g ((quotientPhysicalSupport (imageSetoid P D.row) C).card-2)) K (Quotient.mk _ (D.row x))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,congrArg (Quotient.mk _) hr.symm⟩⟩

 theorem circlePotential_drop (P Q : Wick.Pairing (id : X→ X)) (g : ℕ→ℕ)
    (K : Finset X) (x : X) (hq : Q.val x∉K) :
    g (circleSize P Q x-2)+circlePotential P Q g (circleUpdate P Q K x)=circlePotential P Q g K:=by
  rw [circleUpdate_eq_class]
  unfold circlePotential circleSize
  apply missingCost_class_update (imageSetoid P (edgeOf Q)) (edgeOf Q)
    (fun C=>g ((quotientPhysicalSupport (imageSetoid P (edgeOf Q)) C).card-2)) K (Quotient.mk _ (edgeOf Q x))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Q.val x,hq,congrArg (Quotient.mk _) (edgeOf_mate Q x)⟩⟩

 theorem encode_row_measure_le (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) (g : ℕ→ℕ) :
    ((rowControls (encode D hD fuel P K hA hAP hKP)).map (fun c=>g c.1)).sum≤ rowPotential D P g K:=by
  induction fuel generalizing K with
  | zero=>simp only [encode,rowControls,List.map_nil,List.sum_nil];exact Nat.zero_le _
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,rowControls,List.map_nil,List.sum_nil];exact Nat.zero_le _
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        have hp:=frontier_spec D hD K hA hK
        have hd:=rowPotential_drop D P g K _ _ hp.2.1 hr
        simp only [encode,dite_eq_right hK,dite_eq_left hr,rowControls,List.map_cons,List.sum_cons]
        exact (Nat.add_le_add_left hi _).trans hd.le
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_right hr,rowControls]
        exact hi.trans (missingCost_antitone _ _ _ Finset.subset_union_left)

 theorem encode_circle_measure_le (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) (g : ℕ→ℕ) :
    ((circleLengths (encode D hD fuel P K hA hAP hKP)).map g).sum≤ circlePotential P D.circle g K:=by
  induction fuel generalizing K with
  | zero=>simp only [encode,circleLengths,List.map_nil,List.sum_nil];exact Nat.zero_le _
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,circleLengths,List.map_nil,List.sum_nil];exact Nat.zero_le _
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_left hr,circleLengths]
        exact hi.trans (missingCost_antitone _ _ _ Finset.subset_union_left)
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        have hp:=frontier_spec D hD K hA hK
        have hq : D.circle.val (frontier D hD K hA hK).1∉K:=
          (hp.2.2.resolve_left hr) ▸ hp.2.1
        have hd:=circlePotential_drop P D.circle g K _ hq
        simp only [encode,dite_eq_right hK,dite_eq_right hr,circleLengths,List.map_cons,List.sum_cons]
        exact (Nat.add_le_add_left hi _).trans hd.le

 theorem encode_address_statistics (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) :
    (rowTargets (encode D hD fuel P K hA hAP hKP)).length=
      ((rowControls (encode D hD fuel P K hA hAP hKP)).map Prod.fst).sum ∧
    (circleTargets (encode D hD fuel P K hA hAP hKP)).length=
      (circleLengths (encode D hD fuel P K hA hAP hKP)).sum:=by
  induction fuel generalizing K with
  | zero=>exact ⟨rfl,rfl⟩
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simp only [encode,dite_eq_left hK,rowTargets,rowControls,circleTargets,circleLengths,
        List.length_nil,List.map_nil,List.sum_nil,and_self]
    · by_cases hr : D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2
      · have hi:=ih (rowClassUpdate D P K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_left hr,rowTargets,rowControls,circleTargets,circleLengths,
          List.length_append,originalEnteredTargets_length,List.map_cons,List.sum_cons]
        exact ⟨congrArg (fun n=>_+n) hi.1,hi.2⟩
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _)
        simp only [encode,dite_eq_right hK,dite_eq_right hr,rowTargets,rowControls,circleTargets,circleLengths,
          List.length_append,originalCircleTargets_length,List.sum_cons]
        exact ⟨hi.1,congrArg (fun n=>_+n) hi.2⟩

 theorem encode_row_addresses_le_continuation (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) :
    (rowTargets (encode D hD fuel P K hA hAP hKP)).length≤
      quotientContinuationCost (imageSetoid P D.row):=by
  rw [(encode_address_statistics D hD fuel P K hA hAP hKP).1]
  have h:=encode_row_measure_le D hD fuel P K hA hAP hKP id
  apply h.trans
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

 theorem encode_circle_addresses_le_continuation (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K)
    (hAP : anchoredRowDomain D P⊆K) (hKP : MateClosed P K) :
    (circleTargets (encode D hD fuel P K hA hAP hKP)).length≤
      quotientContinuationCost (imageSetoid P (edgeOf D.circle)):=by
  rw [(encode_address_statistics D hD fuel P K hA hAP hKP).2]
  have h:=encode_circle_measure_le D hD fuel P K hA hAP hKP id
  simp only [List.map_id] at h
  apply h.trans
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end WholeComponent
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end

/-! ## `matching_sharp_profile_count` -/

section

/-! # Sharp original-slot profile count with one bit per whole row class

The actual initial row-closure word and the four canonical component queues
recover the original matching. Length queues are concatenated and counted
by ONE weak-composition factor; target queues are concatenated as well.
Their split is recovered from the computed row-packet count and row lengths.
The only orientation factor is two per genuine whole row packet. Neither
packet interleavings nor normal circle packets receive independent data.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber FiniteIncidence
variable {X R Z : Type*} [Fintype X] [Fintype R]

noncomputable def anchoredState (D : Data X R) (P : Wick.Pairing (id : X→ X)) : Finset X×List X:=
  closeRows D (Fintype.card X) P (initial P (anchors D)) (initial_contains P _) (initial_mateClosed P _)

 theorem anchoredState_contains (D : Data X R) (P : Wick.Pairing (id : X→ X)) :
    anchors D⊆(anchoredState D P).1:=
  (initial_contains P _).trans (closeRows_contains D _ P _ _ _)

 theorem anchoredState_domain (D : Data X R) (P : Wick.Pairing (id : X→ X)) :
    anchoredRowDomain D P⊆(anchoredState D P).1:=by
  rw [show (anchoredState D P).1=anchoredRowDomain D P from initial_closeRows_domain D P]

 theorem anchoredState_closed (D : Data X R) (P : Wick.Pairing (id : X→ X)) :
    MateClosed P (anchoredState D P).1:=closeRows_mateClosed D _ P _ _ _

 theorem anchoredState_recovery (D : Data X R) (P G : Wick.Pairing (id : X→ X))
    (hP : Valid D P) (hG : Valid D G) (hanchor : ∀x∈anchors D,P.val x=G.val x)
    (hword : (anchoredState D P).2=(anchoredState D G).2) :
    (anchoredState D P).1=(anchoredState D G).1 ∧
      ∀x∈(anchoredState D P).1,P.val x=G.val x:=by
  have hinit:=initial_eq_of_known_mates P G (anchors D) hanchor
  have hKG : MateClosed G (initial P (anchors D)):=by
    rw [hinit]
    exact initial_mateClosed G _
  have hword' : (closeRows D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)).2=
    (closeRows D (Fintype.card X) G (initial P (anchors D)) (initial_contains P _) hKG).2:=by
    simpa only [anchoredState,hinit] using hword
  have hc:=closeRows_recovery D (Fintype.card X) P G hP hG (initial P (anchors D))
    (initial_contains P _) (initial_mateClosed P _) hKG
    (initial_mates_eq P G (anchors D) hanchor) hword'
  simpa only [anchoredState,hinit] using hc

noncomputable def wholeRun (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) : List (Packet X):=
  encode D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P)

noncomputable def profileLengths (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) : List ℕ:=
  ((rowControls (wholeRun D hD P)).map Prod.fst)++circleLengths (wholeRun D hD P)

noncomputable def profileBits (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) : List (Fin 2):=
  (rowControls (wholeRun D hD P)).map Prod.snd

noncomputable def profileTargets (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) : List X:=
  rowTargets (wholeRun D hD P)++circleTargets (wholeRun D hD P)

def SharpProfile (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) (t r c a : ℕ) : Prop:=
  (anchoredState D P).2.length=t ∧ (rowControls (wholeRun D hD P)).length=r ∧
    (circleLengths (wholeRun D hD P)).length=c ∧ (profileLengths D hD P).sum=a

private theorem pairList_ext {L M : List (ℕ×Fin 2)}
    (hf : L.map Prod.fst=M.map Prod.fst) (hs : L.map Prod.snd=M.map Prod.snd) : L=M:=by
  induction L generalizing M with
  | nil=>cases M with
    | nil=>rfl
    | cons x M=>cases hf
  | cons x L ih=>cases M with
    | nil=>cases hf
    | cons y M=>
      have hf:=List.cons.inj hf
      have hs:=List.cons.inj hs
      exact congrArg₂ List.cons (Prod.ext hf.1 hs.1) (ih hf.2 hs.2)

 theorem wholeRun_record_ext (D : Data X R) (hD : Covered D) (P G : Wick.Pairing (id : X→ X))
    (hr : (rowControls (wholeRun D hD P)).length=(rowControls (wholeRun D hD G)).length)
    (hlen : profileLengths D hD P=profileLengths D hD G)
    (hbits : profileBits D hD P=profileBits D hD G)
    (htargets : profileTargets D hD P=profileTargets D hD G) :
    record (wholeRun D hD P)=record (wholeRun D hD G):=by
  have hl:=List.append_inj hlen (by simpa only [List.length_map] using hr)
  have hctrl:=pairList_ext hl.1 hbits
  have hP:=encode_address_statistics D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P)
  have hG:=encode_address_statistics D hD (Fintype.card X) G (anchoredState D G).1
    (anchoredState_contains D G) (anchoredState_domain D G) (anchoredState_closed D G)
  have hrow : (rowTargets (wholeRun D hD P)).length=(rowTargets (wholeRun D hD G)).length:=
    hP.1.trans ((congrArg List.sum hl.1).trans hG.1.symm)
  have ht:=List.append_inj htargets hrow
  exact Prod.ext hctrl (Prod.ext ht.1 (Prod.ext hl.2 ht.2))

 theorem wholeRun_injective (D : Data X R) (hD : Covered D) (P G : Wick.Pairing (id : X→ X))
    (hP : Valid D P) (hG : Valid D G)
    (hPT : ∀z,P.val z≠D.angular.val z) (hGT : ∀z,G.val z≠D.angular.val z)
    (hPS : Supported D P) (hGS : Supported D G)
    (hanchor : ∀x∈anchors D,P.val x=G.val x)
    (hword : (anchoredState D P).2=(anchoredState D G).2)
    (hrecord : record (wholeRun D hD P)=record (wholeRun D hD G)) : P=G:=by
  have hs:=anchoredState_recovery D P G hP hG hanchor hword
  have hAG : anchoredRowDomain D G⊆(anchoredState D P).1:=by
    rw [hs.1]
    exact anchoredState_domain D G
  have hKG : MateClosed G (anchoredState D P).1:=by
    rw [hs.1]
    exact anchoredState_closed D G
  apply encode_recovery D hD (Fintype.card X) P G hP hG hPT hGT hPS hGS
    (anchoredState D P).1 (anchoredState_contains D P) (anchoredState_domain D P) hAG
    (anchoredState_closed D P) hKG (by omega) hs.2
  simpa only [wholeRun,hs.1] using hrecord

abbrev SharpRecord (X : Type*) (t r c a : ℕ):=
  FixedList X t × (ListLengthProfile (r+c) a × (FixedList (Fin 2) r × FixedList X a))

 theorem sharpRecord_card_le (t r c a : ℕ) :
    Nat.card (SharpRecord X t r c a)≤ Nat.card X^(t+a)*2^r*(r+c+a-1).choose a:=by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,fixedList_card,fixedList_card,fixedList_card,Nat.card_fin]
  calc
    Nat.card X^t*(Nat.card (ListLengthProfile (r+c) a)*(2^r*Nat.card X^a))≤
      Nat.card X^t*((r+c+a-1).choose a*(2^r*Nat.card X^a)):=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (listLengthProfile_card_le (r+c) a))
    _=Nat.card X^(t+a)*2^r*(r+c+a-1).choose a:=by rw [pow_add];ring

def SharpFamily (D : Data X R) (hD : Covered D) (t r c a : ℕ):=
  {P : Wick.Pairing (id : X→ X) //Valid D P ∧ (∀z,P.val z≠D.angular.val z) ∧
    Supported D P ∧ SharpProfile D hD P t r c a}

noncomputable def sharpRecord (D : Data X R) (hD : Covered D) (t r c a : ℕ)
    (P : SharpFamily D hD t r c a) : SharpRecord X t r c a:=by
  have hp:=P.property.2.2.2
  have hstat:=encode_address_statistics D hD (Fintype.card X) P.val (anchoredState D P.val).1
    (anchoredState_contains D P.val) (anchoredState_domain D P.val) (anchoredState_closed D P.val)
  have hrow : (rowTargets (wholeRun D hD P.val)).length=
      ((rowControls (wholeRun D hD P.val)).map Prod.fst).sum:=hstat.1
  have hcircle : (circleTargets (wholeRun D hD P.val)).length=
      (circleLengths (wholeRun D hD P.val)).sum:=hstat.2
  refine (⟨(anchoredState D P.val).2,hp.1⟩,⟨profileLengths D hD P.val,?_,hp.2.2.2⟩,
    ⟨profileBits D hD P.val,?_⟩,⟨profileTargets D hD P.val,?_⟩)
  · simp only [profileLengths,List.length_append,List.length_map,hp.2.1,hp.2.2.1]
  · simpa only [profileBits,List.length_map] using hp.2.1
  · have hlen:=hp.2.2.2
    simp only [profileLengths,List.sum_append] at hlen
    simpa only [profileTargets,List.length_append,hrow,hcircle] using hlen

noncomputable def sharpFamilyRecord (D : Data X R) (hD : Covered D) (t r c a : ℕ)
    (seed : Wick.Pairing (id : X→ X)→ Z) (P : SharpFamily D hD t r c a) : Z×SharpRecord X t r c a:=
  (seed P.val,sharpRecord D hD t r c a P)

 theorem sharpFamilyRecord_injective (D : Data X R) (hD : Covered D) (t r c a : ℕ)
    (seed : Wick.Pairing (id : X→ X)→ Z)
    (hseed : ∀P G,Valid D P→ Valid D G→ seed P=seed G→∀x∈anchors D,P.val x=G.val x) :
    Function.Injective (sharpFamilyRecord D hD t r c a seed):=by
  intro P G h
  have hs : seed P.val=seed G.val:=congrArg Prod.fst h
  have hw : (anchoredState D P.val).2=(anchoredState D G.val).2:=
    congrArg (fun z : Z×SharpRecord X t r c a=>z.2.1.val) h
  have hl : profileLengths D hD P.val=profileLengths D hD G.val:=
    congrArg (fun z : Z×SharpRecord X t r c a=>z.2.2.1.val) h
  have hb : profileBits D hD P.val=profileBits D hD G.val:=
    congrArg (fun z : Z×SharpRecord X t r c a=>z.2.2.2.1.val) h
  have ht : profileTargets D hD P.val=profileTargets D hD G.val:=
    congrArg (fun z : Z×SharpRecord X t r c a=>z.2.2.2.2.val) h
  apply Subtype.ext
  apply wholeRun_injective D hD P.val G.val P.property.1 G.property.1 P.property.2.1 G.property.2.1
    P.property.2.2.1 G.property.2.2.1 (hseed _ _ P.property.1 G.property.1 hs) hw
  apply wholeRun_record_ext D hD P.val G.val
    (P.property.2.2.2.2.1.trans G.property.2.2.2.2.1.symm) hl hb ht

 theorem sharpFamily_card_le (D : Data X R) (hD : Covered D) (t r c a : ℕ)
    [Finite Z] (seed : Wick.Pairing (id : X→ X)→ Z)
    (hseed : ∀P G,Valid D P→ Valid D G→ seed P=seed G→∀x∈anchors D,P.val x=G.val x) :
    Nat.card (SharpFamily D hD t r c a)≤
      Nat.card Z*Nat.card X^(t+a)*2^r*(r+c+a-1).choose a:=by
  have hi:=Nat.card_le_card_of_injective (sharpFamilyRecord D hD t r c a seed)
    (sharpFamilyRecord_injective D hD t r c a seed hseed)
  rw [Nat.card_prod] at hi
  apply hi.trans
  have h:=Nat.mul_le_mul_left (Nat.card Z) (sharpRecord_card_le (X:=X) t r c a)
  simpa only [Nat.mul_assoc] using h

 theorem sharpFamily_card_mul_factorial_le (D : Data X R) (hD : Covered D) (t r c a : ℕ)
    [Finite Z] (seed : Wick.Pairing (id : X→ X)→ Z)
    (hseed : ∀P G,Valid D P→ Valid D G→ seed P=seed G→∀x∈anchors D,P.val x=G.val x) :
    Nat.card (SharpFamily D hD t r c a)*a.factorial≤
      Nat.card Z*Nat.card X^(t+a)*2^r*(r+c+a)^a:=by
  have hi:=Nat.mul_le_mul_right a.factorial (sharpFamily_card_le D hD t r c a seed hseed)
  calc
    _≤(Nat.card Z*Nat.card X^(t+a)*2^r*(r+c+a-1).choose a)*a.factorial:=hi
    _=(Nat.card Z*Nat.card X^(t+a)*2^r)*((r+c+a-1).choose a*a.factorial):=by ring
    _≤ Nat.card Z*Nat.card X^(t+a)*2^r*(r+c+a)^a:=
      Nat.mul_le_mul_left _ (lengthProfile_choose_factorial_le (r+c) a)

end WholeComponent
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end
