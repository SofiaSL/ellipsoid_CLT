import graph.offdiag.gram.ordered.leading
import graph.offdiag.gram.ordered.fresh
import graph.offdiag.gram.ordered.gap_mp_series

/-!
# Unit rebuild

This module collects the following parts, each in its own section:

- `tree_insertion`: A canonical genuine M-word insertion, including M0
- `unit_insertion`: Every independent complete sample unit has a concrete original decoder
- `unit_chart_normalization`: The genuine two-operation unit chart is the canonical unit decoder
- `unit_list_decoder`: Concrete forward reconstruction of independent chronological unit lists
- `unit_rebuild`: Exact ordered fresh-unit reconstruction at every positive old length
-/

/-! ## `tree_insertion` -/

section

/-! # A canonical genuine M-word insertion, including M0

The local word contributes only its actual original length and raw data.
The insertion has the prescribed total length, preserves the old root,
and retains the exact generated deficit and finite weight. M0 performs
the identity; it does not introduce an empty cyclic sample class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def gramMinimalConfigurationLengthEquiv {k l : ℕ} (h : k=l) :
    GramMinimalConfiguration k ≃ GramMinimalConfiguration l :=
  Equiv.cast (congrArg GramMinimalConfiguration h)

 @[simp] theorem gramMinimalConfigurationLengthEquiv_weight {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) (d m : ℕ) :
    gramMinimalColorWeight (gramMinimalConfigurationLengthEquiv h Q) d m =
      gramMinimalColorWeight Q d m := by subst l;rfl

 @[simp] theorem gramMinimalConfigurationLengthEquiv_deficit {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) :
    gramDimensionDeficit (gramMinimalConfigurationLengthEquiv h Q).1 =
      gramDimensionDeficit Q.1 := by subst l;rfl

 noncomputable def gramOrderedLeadingExtend {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) :
    GramMinimalConfiguration (q+n) :=
  gramOrderedLeadingInsert (by omega) (by omega) hn (by omega)
    (Fin.cast (Nat.add_sub_cancel q n).symm i) P
    (gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm Q)

 theorem gramOrderedLeadingExtend_weight {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedLeadingExtend hq hn i P Q) d m =
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn d m *
        gramMinimalColorWeight Q d m := by
  unfold gramOrderedLeadingExtend
  rw [gramOrderedLeadingInsert_weight,gramMinimalConfigurationLengthEquiv_weight]

 theorem gramOrderedLeadingExtend_deficit {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedLeadingExtend hq hn i P Q).1 =
      gramDimensionDeficit Q.1 := by
  unfold gramOrderedLeadingExtend
  rw [gramOrderedLeadingInsert_deficit,gramMinimalConfigurationLengthEquiv_deficit]

 theorem gramOrderedLeadingExtend_injective {q n : ℕ} (hq : 0< q) (hn : 0< n) (i : Fin q) :
    Function.Injective (fun Z : GramZeroDefectSlice n × GramMinimalConfiguration q =>
      gramOrderedLeadingExtend hq hn i Z.1 Z.2) := by
  intro Z U h
  let E := gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm
  have he : (Z.1,E Z.2)=(U.1,E U.2) := by
    apply gramOrderedLeadingInsert_injective (k:=q+n) (n:=n) (by omega : 0< q+n)
      (by omega : n≤ q+n) hn (by omega : 0< q+n-n)
        (Fin.cast (Nat.add_sub_cancel q n).symm i)
    exact h
  have hfirst := congrArg (fun T : GramZeroDefectSlice n × GramMinimalConfiguration (q+n-n) => T.1) he
  have hsecond := congrArg (fun T : GramZeroDefectSlice n × GramMinimalConfiguration (q+n-n) => T.2) he
  exact Prod.ext hfirst (E.injective hsecond)

 noncomputable def gramOrderedTreeInsert {q : ℕ} (hq : 0< q) (i : Fin q) :
    (n : ℕ) → GramRootedLeadingWord n → GramMinimalConfiguration q → GramMinimalConfiguration (q+n)
  | 0,_,Q => Q
  | n+1,P,Q => gramOrderedLeadingExtend hq (by omega) i P Q

 theorem gramOrderedTreeInsert_weight {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedTreeInsert hq i n P Q) d m =
      gramRootedLeadingWordWeight d m n P * gramMinimalColorWeight Q d m := by
  cases n with
  | zero => simp only [gramOrderedTreeInsert,gramRootedLeadingWordWeight,one_mul]
  | succ n => exact gramOrderedLeadingExtend_weight hq (by omega) i P Q d m

 theorem gramOrderedTreeInsert_deficit {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedTreeInsert hq i n P Q).1 = gramDimensionDeficit Q.1 := by
  cases n with
  | zero => rfl
  | succ n => exact gramOrderedLeadingExtend_deficit hq (by omega) i P Q

 theorem gramOrderedTreeInsert_injective {q : ℕ} (hq : 0< q) (i : Fin q) (n : ℕ) :
    Function.Injective (fun Z : GramRootedLeadingWord n × GramMinimalConfiguration q =>
      gramOrderedTreeInsert hq i n Z.1 Z.2) := by
  cases n with
  | zero =>
    intro Z U h
    exact Prod.ext (Subsingleton.elim (α:=Unit) Z.1 U.1) h
  | succ n => exact gramOrderedLeadingExtend_injective hq (by omega) i

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_insertion` -/

section

/-! # Every independent complete sample unit has a concrete original decoder

Insert its retained fresh singleton immediately after the selected old
edge, then graft its actual M-word before the new outgoing edge. The
empty M0 case performs no graft. Both finite factors and the signed
numeric deficit are exact. This is a local original raw construction;
no global cycle-family bijection or scheme count is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramOrderedFreshExtend {q : ℕ} (hq : 0< q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q) : GramMinimalConfiguration (q+1) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert i π Q

 theorem gramOrderedFreshExtend_weight {q : ℕ} (hq : 0< q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedFreshExtend hq i π Q) d m =
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q d m := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_weight i π Q d m

 theorem gramOrderedFreshExtend_deficit {q : ℕ} (hq : 0< q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedFreshExtend hq i π Q).1=gramDimensionDeficit Q.1 := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_deficit i π Q

 theorem gramOrderedFreshExtend_injective {q : ℕ} (hq : 0< q) (i : Fin q) :
    Function.Injective (fun Z : Equiv.Perm (Fin 2) × GramMinimalConfiguration q =>
      gramOrderedFreshExtend hq i Z.1 Z.2) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_injective i

 noncomputable def gramOrderedUnitInsert {q : ℕ} (hq : 0< q) (i : Fin q) :
    (n : ℕ) → GramCompleteOffcoreUnit n → GramMinimalConfiguration q → GramMinimalConfiguration (q+n)
  | 0,C,_ => nomatch C
  | n+1,C,Q =>
    gramMinimalConfigurationLengthEquiv (by omega : (q+1)+n=q+(n+1))
      (gramOrderedTreeInsert (by omega) ⟨i.val+1,by have hi:=i.isLt;omega⟩ n C.2
        (gramOrderedFreshExtend hq i C.1 Q))

 theorem gramOrderedUnitInsert_weight {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedUnitInsert hq i n C Q) d m =
      gramCompleteOffcoreUnitWeight d m n C * gramMinimalColorWeight Q d m := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert,gramMinimalConfigurationLengthEquiv_weight,
      gramOrderedTreeInsert_weight,gramOrderedFreshExtend_weight]
    change _ = (((m : ℝ)*(d : ℝ)⁻¹^2)*gramRootedLeadingWordWeight d m n C.2)*_
    ring

 theorem gramOrderedUnitInsert_deficit {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedUnitInsert hq i n C Q).1=gramDimensionDeficit Q.1 := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert,gramMinimalConfigurationLengthEquiv_deficit,
      gramOrderedTreeInsert_deficit,gramOrderedFreshExtend_deficit]

 theorem gramOrderedUnitInsert_injective {q : ℕ} (hq : 0< q) (i : Fin q) (n : ℕ) :
    Function.Injective (fun Z : GramCompleteOffcoreUnit n × GramMinimalConfiguration q =>
      gramOrderedUnitInsert hq i n Z.1 Z.2) := by
  cases n with
  | zero => intro Z;exact Empty.elim Z.1
  | succ n =>
    intro Z U h
    have ht := (gramMinimalConfigurationLengthEquiv
      (by omega : (q+1)+n=q+(n+1))).injective h
    have hp : (Z.1.2,gramOrderedFreshExtend hq i Z.1.1 Z.2) =
        (U.1.2,gramOrderedFreshExtend hq i U.1.1 U.2) := by
      apply gramOrderedTreeInsert_injective (q:=q+1) (by omega : 0< q+1)
        (⟨i.val+1,by have hi:=i.isLt;omega⟩ : Fin (q+1)) n
      exact ht
    have hword := congrArg (fun T : GramRootedLeadingWord n × GramMinimalConfiguration (q+1) => T.1) hp
    have hparent := congrArg (fun T : GramRootedLeadingWord n × GramMinimalConfiguration (q+1) => T.2) hp
    have hf : (Z.1.1,Z.2)=(U.1.1,U.2) := by
      apply gramOrderedFreshExtend_injective hq i
      exact hparent
    have hπ := congrArg (fun T : Equiv.Perm (Fin 2) × GramMinimalConfiguration q => T.1) hf
    have hQ := congrArg (fun T : Equiv.Perm (Fin 2) × GramMinimalConfiguration q => T.2) hf
    exact Prod.ext (Prod.ext hπ hword) hQ

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_chart_normalization` -/

section

/-! # The genuine two-operation unit chart is the canonical unit decoder

Length transports and the original fixed-root predecessor chart introduce
no extra data. A leading insertion before the actual fresh outgoing edge,
after the real fresh insertion, is exactly the concrete UnitInsert.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramMinimalConfigurationLengthEquiv_trans {r s t : ℕ}
    (h : r=s) (g : s=t) (A : GramMinimalConfiguration r) :
    gramMinimalConfigurationLengthEquiv g (gramMinimalConfigurationLengthEquiv h A)=
      gramMinimalConfigurationLengthEquiv (h.trans g) A := by
  cases h
  cases g
  rfl

/-- The literal ordered insertion chart commutes with changing only its
length presentation. The original position is identified by its value. -/
theorem gramOrderedLeadingExtend_transport {k r n : ℕ}
    (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hr : 0< r)
    (hlen : r=k-n) (i : Fin (k-n)) (j : Fin r) (hij : j.val=i.val)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration r) :
    gramMinimalConfigurationLengthEquiv (by omega : r+n=k)
      (gramOrderedLeadingExtend hr hn0 j P Q)=
      gramOrderedLeadingInsert hk hn hn0 (by omega : 0< k-n) i P
        (gramMinimalConfigurationLengthEquiv hlen Q) := by
  have hklen : k=r+n := by omega
  subst k
  have hi : i=Fin.cast (Nat.add_sub_cancel r n).symm j := Fin.ext hij.symm
  subst i
  rfl

noncomputable def gramRootedLeadingWordOfSlice {n : ℕ} (hn : 0< n)
    (P : GramZeroDefectSlice n) : GramRootedLeadingWord n := by
  cases n with
  | zero => omega
  | succ n => exact P

/-- Exact normalization of the actual positive-M unit reconstruction.
The predecessor value equality forces the same original outgoing chart. -/
theorem gramOrderedUnitInsert_two_operations {k q n : ℕ}
    (hk : 0< k) (hn : n≤ k) (hn0 : 0< n) (hq : 0< q)
    (hlen : q+1=k-n) (i : Fin (k-n)) (j : Fin q) (hij : j.val+1=i.val)
    (π : Equiv.Perm (Fin 2)) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) :
    gramMinimalConfigurationLengthEquiv (by omega : q+(n+1)=k)
      (gramOrderedUnitInsert hq j (n+1) (π,gramRootedLeadingWordOfSlice hn0 P) Q)=
      gramOrderedLeadingInsert hk hn hn0 (by omega : 0< k-n) i P
        (gramMinimalConfigurationLengthEquiv hlen (gramOrderedFreshExtend hq j π Q)) := by
  cases n with
  | zero => omega
  | succ n =>
    change gramMinimalConfigurationLengthEquiv _
      (gramMinimalConfigurationLengthEquiv _
        (gramOrderedLeadingExtend (by omega : 0< q+1) (by omega : 0< n+1)
          (⟨j.val+1,by have := j.isLt;omega⟩ : Fin (q+1)) P (gramOrderedFreshExtend hq j π Q)))=_
    rw [gramMinimalConfigurationLengthEquiv_trans]
    exact gramOrderedLeadingExtend_transport hk hn hn0 (by omega : 0< q+1) hlen i
      (⟨j.val+1,by have := j.isLt;omega⟩ : Fin (q+1)) hij P (gramOrderedFreshExtend hq j π Q)

/-- M0 performs exactly the actual fresh operation, with the same final
length presentation and no empty cyclic sample class. -/
theorem gramOrderedUnitInsert_empty_operation {k q : ℕ} (hq : 0< q)
    (hlen : q+1=k) (j : Fin q) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q) :
    gramMinimalConfigurationLengthEquiv hlen
      (gramOrderedUnitInsert hq j 1 (π,()) Q)=
      gramMinimalConfigurationLengthEquiv hlen (gramOrderedFreshExtend hq j π Q) := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_list_decoder` -/

section

/-! # Concrete forward reconstruction of independent chronological unit lists

The tail is inserted first, then the first unit is inserted immediately
after the same literal original edge. Thus the list supplies no separate
addresses or erasure histories. Length, exact finite weight and arbitrary
signed functions of the generated deficit are preserved by construction.
The original-family inverse remains a separate geometric theorem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramOrderedUnitListInsert : (n : ℕ) →
    {q : ℕ} → (hq : 0< q) → Fin q → GramOrderedOffcoreUnitList n →
      GramMinimalConfiguration q → GramMinimalConfiguration (q+n)
  | 0,_,_,_,_,Q => Q
  | n+1,q,hq,i,C,Q =>
    let A := gramOrderedUnitListSuccEquiv n C
    let R := gramOrderedUnitListInsert (n-A.1.val) hq i A.2.2 Q
    gramMinimalConfigurationLengthEquiv (by have ha:=A.1.isLt;omega :
      (q+(n-A.1.val))+(A.1.val+1)=q+(n+1))
      (gramOrderedUnitInsert (by omega)
        (Fin.castLE (by omega : q≤ q+(n-A.1.val)) i) (A.1.val+1) A.2.1 R)
 termination_by n => n

 theorem gramOrderedUnitListInsert_weight (n : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedUnitListInsert n hq i C Q) d m =
      gramOrderedOffcoreUnitListWeight d m n C * gramMinimalColorWeight Q d m := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simp only [gramOrderedUnitListInsert,gramOrderedOffcoreUnitListWeight,one_mul]
    | succ n =>
      rw [gramOrderedUnitListInsert,gramMinimalConfigurationLengthEquiv_weight,
        gramOrderedUnitInsert_weight]
      rw [ih (n-(gramOrderedUnitListSuccEquiv n C).1.val) (by omega)]
      rw [gramOrderedOffcoreUnitListWeight]
      ring

 theorem gramOrderedUnitListInsert_deficit (n : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedUnitListInsert n hq i C Q).1=gramDimensionDeficit Q.1 := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => rw [gramOrderedUnitListInsert]
    | succ n =>
      rw [gramOrderedUnitListInsert,gramMinimalConfigurationLengthEquiv_deficit,
        gramOrderedUnitInsert_deficit]
      exact ih (n-(gramOrderedUnitListSuccEquiv n C).1.val) (by omega) _

 theorem gramOrderedUnitListInsert_signed_weight (n : ℕ) {q : ℕ} (hq : 0< q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (d m : ℕ) (f : ℤ→ℝ) :
    f (gramDimensionDeficit (gramOrderedUnitListInsert n hq i C Q).1)*
      gramMinimalColorWeight (gramOrderedUnitListInsert n hq i C Q) d m =
      gramOrderedOffcoreUnitListWeight d m n C *
        (f (gramDimensionDeficit Q.1)*gramMinimalColorWeight Q d m) := by
  rw [gramOrderedUnitListInsert_deficit,gramOrderedUnitListInsert_weight]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_rebuild` -/

section

/-! # Exact ordered fresh-unit reconstruction at every positive old length

These wrappers retain the actual singleton family and original raw mate.
The predecessor address is determined by the supplied nonzero original
position. No orientation, old minimum, or chart is assumed in the inverse.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def gramOrderedFreshExtendPosition {q : ℕ} (i : Fin q) : Fin (q+1) :=
  ⟨i.val+1,by have := i.isLt;omega⟩

abbrev GramOrderedExtendedSingletonConfigurations {q : ℕ} (i : Fin q) :=
  {A : GramMinimalConfiguration (q+1) //
    ∀j,A.1.sample.r (gramOrderedFreshExtendPosition i) j → j=gramOrderedFreshExtendPosition i}

noncomputable def gramOrderedFreshExtendFamilyEquiv {q : ℕ} (hq : 0< q) (i : Fin q) :
    Equiv.Perm (Fin 2) × GramMinimalConfiguration q ≃ GramOrderedExtendedSingletonConfigurations i := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshSingletonFamilyEquiv i

theorem gramOrderedFreshExtendFamily_rebuild {q : ℕ} (hq : 0< q) (i : Fin q)
    (A : GramOrderedExtendedSingletonConfigurations i) :
    gramOrderedFreshExtend hq i ((gramOrderedFreshExtendFamilyEquiv hq i).symm A).1
      ((gramOrderedFreshExtendFamilyEquiv hq i).symm A).2=A.val := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshSingletonFamily_rebuild i A

def gramOrderedSingletonPredecessor {q : ℕ} (a : Fin (q+1)) (ha : 0< a.val) : Fin q :=
  ⟨a.val-1,by have := a.isLt;omega⟩

@[simp] theorem gramOrderedSingletonPredecessor_position {q : ℕ}
    (a : Fin (q+1)) (ha : 0< a.val) :
    gramOrderedFreshExtendPosition (gramOrderedSingletonPredecessor a ha)=a := by
  apply Fin.ext
  change (a.val-1)+1=a.val
  omega

/-- An actual nonzero singleton position determines the unique predecessor
chart; the checked fresh family then supplies its real orientation and old
minimum, with exact reconstruction. -/
theorem exists_gramOrderedFreshExtend_rebuild {q : ℕ} (hq : 0< q)
    (A : GramMinimalConfiguration (q+1)) (a : Fin (q+1)) (ha : 0< a.val)
    (hs : ∀j,A.1.sample.r a j → j=a) :
    ∃ π : Equiv.Perm (Fin 2),∃ Q : GramMinimalConfiguration q,
      gramOrderedFreshExtend hq (gramOrderedSingletonPredecessor a ha) π Q=A := by
  let i := gramOrderedSingletonPredecessor a ha
  have hpos : gramOrderedFreshExtendPosition i=a := gramOrderedSingletonPredecessor_position a ha
  let Z : GramOrderedExtendedSingletonConfigurations i := ⟨A,by
    intro j hj
    rw [hpos] at hj ⊢
    exact hs j hj⟩
  let E := gramOrderedFreshExtendFamilyEquiv hq i
  exact ⟨(E.symm Z).1,(E.symm Z).2,gramOrderedFreshExtendFamily_rebuild hq i Z⟩

/-- The same real singleton family at an arbitrary parent length. The
length equation is proof data; its predecessor address is still forced by
the actual original position. -/
theorem exists_gramOrderedFreshExtend_rebuild_any {K : ℕ} (hK : 2≤ K)
    (A : GramMinimalConfiguration K) (a : Fin K) (ha : 0< a.val)
    (hs : ∀j,A.1.sample.r a j → j=a) :
    ∃ q : ℕ,∃ hq : 0< q,∃ hlen : q+1=K,∃ i : Fin q,
      i.val+1=a.val ∧ ∃ π : Equiv.Perm (Fin 2),∃ Q : GramMinimalConfiguration q,
        gramMinimalConfigurationLengthEquiv hlen (gramOrderedFreshExtend hq i π Q)=A := by
  cases K with
  | zero => omega
  | succ K =>
    cases K with
    | zero => omega
    | succ K =>
      have hq : 0< K+1 := by omega
      obtain ⟨π,Q,hrec⟩ := exists_gramOrderedFreshExtend_rebuild hq A a ha hs
      refine ⟨K+1,hq,rfl,gramOrderedSingletonPredecessor a ha,?_,π,Q,?_⟩
      · change (a.val-1)+1=a.val
        omega
      · exact hrec

end EllipsoidFitting.Graph.CompressedLiftGram

end
