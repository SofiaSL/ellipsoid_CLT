import graph.offdiag.gram.ordered.gap_mp_series
import graph.offdiag.gram.independent.cycle_detector

/-!
# Gap

This module collects the following parts, each in its own section:

- `gap_family`: Independent gaps restricted by the retained source's actual kind
- `gap_arrays`: Fixed-source-kind independent arrays and their exact product series
-/

/-! ## `gap_family` -/

section

/-! # Independent gaps restricted by the retained source's actual kind

A clean source allows a whole unit list followed by a corner. A dirty
source allows just the genuine corner. The finite records embed into the
existing independent gap family with exactly this image and no extra
status address. Identification with an actual terminal source mask is a
separate geometric theorem.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramRestrictedGapDecoration : Bool → ℕ → Type
  | true,n => GramIndependentGapDecoration n
  | false,n => GramRootedLeadingWord n

 noncomputable instance gramRestrictedGapDecorationFintype (clean : Bool) (n : ℕ) :
    Fintype (GramRestrictedGapDecoration clean n) := by
  cases clean
  · exact gramRootedLeadingWordFintype n
  · exact gramIndependentGapDecorationFintype n

 noncomputable def gramRestrictedGapEmbed : (clean : Bool) → (n : ℕ) →
    GramRestrictedGapDecoration clean n → GramIndependentGapDecoration n
  | true,_,C => C
  | false,n,P => ⟨⟨0,by omega⟩,gramOrderedUnitListZeroEquiv.symm (),P⟩

 theorem gramRestrictedGapEmbed_injective (clean : Bool) (n : ℕ) :
    Function.Injective (gramRestrictedGapEmbed clean n) := by
  cases clean with
  | true => exact Function.injective_id
  | false =>
    intro P Q he
    change (⟨(0 : Fin (n+1)),gramOrderedUnitListZeroEquiv.symm (),P⟩ : GramIndependentGapDecoration n)=
      ⟨(0 : Fin (n+1)),gramOrderedUnitListZeroEquiv.symm (),Q⟩ at he
    have hp : (gramOrderedUnitListZeroEquiv.symm (),P)=(gramOrderedUnitListZeroEquiv.symm (),Q):=
      eq_of_heq (Sigma.mk.inj he).2
    exact congrArg Prod.snd hp

 theorem gramRestrictedGapEmbed_image (clean : Bool) (n : ℕ)
    (C : GramIndependentGapDecoration n) :
    (∃D : GramRestrictedGapDecoration clean n,gramRestrictedGapEmbed clean n D=C) ↔
      clean=true ∨ C.1.val=0 := by
  cases clean with
  | true => exact ⟨fun _=>Or.inl rfl,fun _=>⟨C,rfl⟩⟩
  | false =>
    constructor
    · rintro ⟨D,rfl⟩
      exact Or.inr rfl
    · intro h
      have hz : C.1.val=0:=h.resolve_left (by decide)
      rcases C with ⟨q,L,P⟩
      have hq : q=(0 : Fin (n+1)):=Fin.ext hz
      subst q
      have hL : L=gramOrderedUnitListZeroEquiv.symm ():=by
        apply gramOrderedUnitListZeroEquiv.injective
        exact @Subsingleton.elim Unit (inferInstance : Subsingleton Unit) _ _
      refine ⟨P,?_⟩
      cases hL
      rfl

 noncomputable def gramRestrictedGapWeight (clean : Bool) (n d m : ℕ)
    (C : GramRestrictedGapDecoration clean n) : ℝ :=
  gramIndependentGapDecorationWeight n d m (gramRestrictedGapEmbed clean n C)

 theorem gramRestrictedGapWeight_false (n d m : ℕ) (P : GramRootedLeadingWord n) :
    gramRestrictedGapWeight false n d m P=gramRootedLeadingWordWeight d m n P := by
  simp [gramRestrictedGapWeight,gramRestrictedGapEmbed,gramIndependentGapDecorationWeight,
    gramOrderedOffcoreUnitListWeight]

 noncomputable def gramRestrictedGapCoefficient (clean : Bool) (n d m : ℕ) : ℝ :=
  ∑C : GramRestrictedGapDecoration clean n,gramRestrictedGapWeight clean n d m C

 theorem gramRestrictedGapCoefficient_true (n d m : ℕ) :
    gramRestrictedGapCoefficient true n d m=gramIndependentGapDecorationCoefficient n d m := rfl

 theorem gramRestrictedGapCoefficient_false (n d m : ℕ) :
    gramRestrictedGapCoefficient false n d m=gramSampleAttachmentCoefficient n d m := by
  unfold gramRestrictedGapCoefficient
  change (∑P : GramRootedLeadingWord n,gramRestrictedGapWeight false n d m P)=_
  simp_rw [gramRestrictedGapWeight_false]
  exact gramRootedLeadingWordWeight_sum n d m

 noncomputable def gramRestrictedGapWeightSeries (clean : Bool) (d m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n=>gramRestrictedGapCoefficient clean n d m)

 theorem gramRestrictedGapWeightSeries_true (d m : ℕ) :
    gramRestrictedGapWeightSeries true d m=gramIndependentGapWeightSeries d m := rfl

 theorem gramRestrictedGapWeightSeries_false (d m : ℕ) :
    gramRestrictedGapWeightSeries false d m=gramLocalTreeWeightSeries d m := by
  apply PowerSeries.ext
  intro n
  simp only [gramRestrictedGapWeightSeries,gramLocalTreeWeightSeries,PowerSeries.coeff_mk]
  exact gramRestrictedGapCoefficient_false n d m

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_arrays` -/

section

/-! # Fixed-source-kind independent arrays and their exact product series

The source mask is fixed input, to be computed from an actual terminal
word. It is never counted as an independent choice. Every record retains
its chronological rank and its true finite local weight. The series is
an exact coefficient identity, without a graph-family bijection premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramRestrictedGapArray : (r n : ℕ) → (Fin r → Bool) → Type
  | 0,0,_ => Unit
  | 0,_+1,_ => Empty
  | r+1,n,mask => Σq : Fin (n+1),GramRestrictedGapDecoration (mask (Fin.last r)) q.val ×
      GramRestrictedGapArray r (n-q.val) (fun j=>mask j.castSucc)

 noncomputable def gramRestrictedGapArrayFintype :
    (r n : ℕ) → (mask : Fin r → Bool) → Fintype (GramRestrictedGapArray r n mask)
  | 0,0,_ => inferInstanceAs (Fintype Unit)
  | 0,_+1,_ => inferInstanceAs (Fintype Empty)
  | r+1,n,mask => by
    letI (q : Fin (n+1)) : Fintype
        (GramRestrictedGapArray r (n-q.val) (fun j=>mask j.castSucc)):=
      gramRestrictedGapArrayFintype r (n-q.val) (fun j=>mask j.castSucc)
    exact inferInstanceAs (Fintype (Σq : Fin (n+1),
      GramRestrictedGapDecoration (mask (Fin.last r)) q.val ×
        GramRestrictedGapArray r (n-q.val) (fun j=>mask j.castSucc)))

 attribute [instance] gramRestrictedGapArrayFintype

 noncomputable def gramRestrictedGapArrayEmbed :
    (r n : ℕ) → (mask : Fin r → Bool) → GramRestrictedGapArray r n mask → GramIndependentGapArray r n
  | 0,0,_,_ => ()
  | 0,_+1,_,C => Empty.elim C
  | r+1,n,mask,C => ⟨C.1,gramRestrictedGapEmbed (mask (Fin.last r)) C.1.val C.2.1,
      gramRestrictedGapArrayEmbed r (n-C.1.val) (fun j=>mask j.castSucc) C.2.2⟩

 noncomputable def gramRestrictedGapArrayWeight (d m : ℕ) :
    (r n : ℕ) → (mask : Fin r → Bool) → GramRestrictedGapArray r n mask → ℝ
  | 0,0,_,_ => 1
  | 0,_+1,_,C => Empty.elim C
  | r+1,n,mask,C => gramRestrictedGapWeight (mask (Fin.last r)) C.1.val d m C.2.1 *
      gramRestrictedGapArrayWeight d m r (n-C.1.val) (fun j=>mask j.castSucc) C.2.2

 theorem gramRestrictedGapArrayEmbed_weight (d m r n : ℕ) (mask : Fin r → Bool)
    (C : GramRestrictedGapArray r n mask) :
    gramIndependentGapArrayWeight d m r n (gramRestrictedGapArrayEmbed r n mask C)=
      gramRestrictedGapArrayWeight d m r n mask C := by
  induction r generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    change gramRestrictedGapWeight (mask (Fin.last r)) C.1.val d m C.2.1 *
      gramIndependentGapArrayWeight d m r (n-C.1.val)
        (gramRestrictedGapArrayEmbed r (n-C.1.val) (fun j=>mask j.castSucc) C.2.2)=_
    rw [ih]
    rfl

 theorem gramRestrictedGapArrayEmbed_injective (r n : ℕ) (mask : Fin r → Bool) :
    Function.Injective (gramRestrictedGapArrayEmbed r n mask) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => intro C D _;exact @Subsingleton.elim Unit (inferInstance : Subsingleton Unit) C D
    | succ n => intro C;exact Empty.elim C
  | succ r ih =>
    intro C D he
    rcases C with ⟨c,H,T⟩
    rcases D with ⟨d,J,U⟩
    have hcd : c=d:=congrArg Sigma.fst he
    subst d
    have hp : (gramRestrictedGapEmbed (mask (Fin.last r)) c.val H,
        gramRestrictedGapArrayEmbed r (n-c.val) (fun j=>mask j.castSucc) T)=
      (gramRestrictedGapEmbed (mask (Fin.last r)) c.val J,
        gramRestrictedGapArrayEmbed r (n-c.val) (fun j=>mask j.castSucc) U) := by
      exact eq_of_heq (Sigma.mk.inj he).2
    have hH:=gramRestrictedGapEmbed_injective (mask (Fin.last r)) c.val (congrArg Prod.fst hp)
    have hT:=ih (n-c.val) (fun j=>mask j.castSucc) (congrArg Prod.snd hp)
    cases hH
    cases hT
    rfl

 noncomputable def gramRestrictedGapArrayCoefficient (r n d m : ℕ) (mask : Fin r → Bool) : ℝ :=
  ∑C : GramRestrictedGapArray r n mask,gramRestrictedGapArrayWeight d m r n mask C

 theorem gramRestrictedGapArrayCoefficient_zero (n d m : ℕ) (mask : Fin 0 → Bool) :
    gramRestrictedGapArrayCoefficient 0 n d m mask=if n=0 then 1 else 0 := by
  cases n with
  | zero =>
    change (∑ _C : Unit,(1 : ℝ))=1
    simp
  | succ n =>
    change (∑ C : Empty,gramRestrictedGapArrayWeight d m 0 (n+1) mask C)=0
    exact Finset.sum_eq_zero (fun C _=>Empty.elim C)

 theorem gramRestrictedGapArrayCoefficient_succ (r n d m : ℕ) (mask : Fin (r+1) → Bool) :
    gramRestrictedGapArrayCoefficient (r+1) n d m mask=
      ∑q : Fin (n+1),gramRestrictedGapCoefficient (mask (Fin.last r)) q.val d m *
        gramRestrictedGapArrayCoefficient r (n-q.val) d m (fun j=>mask j.castSucc) := by
  unfold gramRestrictedGapArrayCoefficient
  change (∑C : (Σq : Fin (n+1),GramRestrictedGapDecoration (mask (Fin.last r)) q.val ×
      GramRestrictedGapArray r (n-q.val) (fun j=>mask j.castSucc)),
    gramRestrictedGapWeight (mask (Fin.last r)) C.1.val d m C.2.1 *
      gramRestrictedGapArrayWeight d m r (n-C.1.val) (fun j=>mask j.castSucc) C.2.2)=_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  rfl

 theorem gramRestrictedGapArrayCoefficient_eq_coeff_product (r n d m : ℕ) (mask : Fin r → Bool) :
    gramRestrictedGapArrayCoefficient r n d m mask=
      PowerSeries.coeff n (∏j : Fin r,gramRestrictedGapWeightSeries (mask j) d m) := by
  induction r generalizing n with
  | zero =>
    rw [gramRestrictedGapArrayCoefficient_zero]
    simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, mul_comm,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      gramRestrictedGapArrayCoefficient_succ]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>
      gramRestrictedGapCoefficient (mask (Fin.last r)) j d m *
        gramRestrictedGapArrayCoefficient r (n-j) d m (fun i=>mask i.castSucc))]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    simp only [gramRestrictedGapWeightSeries,PowerSeries.coeff_mk]

end EllipsoidFitting.Graph.CompressedLiftGram

end
