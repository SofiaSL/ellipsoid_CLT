import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.rooted.trace_directions

/-! # Exact global middle-appearance bookkeeping for rooted patterns

Per-copy appearances count each class once, retaining root/source collisions
and singleton circle classes. Row repetition is an explicit structural premise
of this bookkeeping theorem; no deficit gap or count estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport

private theorem finite_incidence_middle_identity {C : Type*} [Fintype C] {K : ℕ}
    (At : Fin K → Finset C) (first last : C → Fin K)
    (hf : ∀ c,c∈At (first c)) (hl : ∀ c,c∈At (last c))
    (hmin : ∀ b c,c∈At b → first c ≤ b) (hmax : ∀ b c,c∈At b → b ≤ last c) :
    (∑ b,((At b).filter (fun c => first c< b ∧ b< last c)).card)+2*Fintype.card C=
      (∑ b,(At b).card)+(Finset.univ.filter (fun c => first c=last c)).card := by
  classical
  have hp (c : C) (b : Fin K) :
      (if c∈At b ∧ first c< b ∧ b< last c then 1 else 0)+
        (if first c=b then 1 else 0)+(if last c=b then 1 else 0)=
      (if c∈At b then 1 else 0)+
        (if first c=last c ∧ first c=b then 1 else 0) := by
    by_cases hm : c∈At b
    · have hmn := hmin b c hm
      have hmx := hmax b c hm
      by_cases hfb : first c=b <;> by_cases hlb : last c=b
      · have he : first c=last c := hfb.trans hlb.symm
        simp only [hm,hfb,hlb,lt_self_iff_false,and_false,and_true,ite_false,ite_true]
      · have he : first c≠last c := by omega
        have hmid : ¬(first c< b ∧ b< last c) := by omega
        simp_all
      · have he : first c≠last c := by omega
        have hmid : ¬(first c< b ∧ b< last c) := by omega
        simp_all
      · have he : first c≠last c := by omega
        have hmid : first c< b ∧ b< last c := by omega
        simp only [hm,hfb,hlb,he,hmid,true_and,false_and,ite_false,ite_true]
    · have hfb : first c≠b := by intro h;subst b;exact hm (hf c)
      have hlb : last c≠b := by intro h;subst b;exact hm (hl c)
      simp only [hm,hfb,hlb,false_and,and_false,ite_false]
  have hs := Finset.sum_congr rfl (fun c (_ : c∈(Finset.univ : Finset C)) =>
    Finset.sum_congr rfl (fun b (_ : b∈(Finset.univ : Finset (Fin K))) => hp c b))
  simp only [Finset.sum_add_distrib] at hs
  have hmcard (b : Fin K) :
      (∑ c : C,if c∈At b ∧ first c< b ∧ b< last c then (1 : ℕ) else 0)=
        ((At b).filter (fun c => first c< b ∧ b< last c)).card := by
    have hset : Finset.univ.filter (fun c => c∈At b ∧ first c< b ∧ b< last c)=
        (At b).filter (fun c => first c< b ∧ b< last c) := by ext c;simp
    simpa only [Nat.cast_id,hset] using Finset.sum_boole (R := ℕ)
      (fun c => c∈At b ∧ first c< b ∧ b< last c) Finset.univ
  have hacard (b : Fin K) : (∑ c : C,if c∈At b then (1 : ℕ) else 0)=(At b).card := by
    have hset : Finset.univ.filter (fun c => c∈At b)=At b := by ext c;simp
    simpa only [Nat.cast_id,hset] using Finset.sum_boole (R := ℕ) (fun c => c∈At b) Finset.univ
  have hmiddle : (∑ c : C,∑ b : Fin K,if c∈At b ∧ first c< b ∧ b< last c then (1 : ℕ) else 0)=
      ∑ b,((At b).filter (fun c => first c< b ∧ b< last c)).card := by
    rw [Finset.sum_comm]
    simp only [hmcard]
  have hincidence : (∑ c : C,∑ b : Fin K,if c∈At b then (1 : ℕ) else 0)=∑ b,(At b).card := by
    rw [Finset.sum_comm]
    simp only [hacard]
  have hfirst : (∑ c : C,∑ b : Fin K,if first c=b then (1 : ℕ) else 0)=Fintype.card C := by simp
  have hlast : (∑ c : C,∑ b : Fin K,if last c=b then (1 : ℕ) else 0)=Fintype.card C := by simp
  have hsingleton : (∑ c : C,∑ b : Fin K,
      if first c=last c ∧ first c=b then (1 : ℕ) else 0)=
      (Finset.univ.filter (fun c => first c=last c)).card := by
    have hpoint (c : C) : (∑ b : Fin K,if first c=last c ∧ first c=b then (1 : ℕ) else 0)=
        if first c=last c then 1 else 0 := by
      by_cases he : first c=last c <;> simp [he]
    simp only [hpoint]
    simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ) (fun c => first c=last c) Finset.univ
  rw [hmiddle,hincidence,hfirst,hlast,hsingleton] at hs
  omega

private theorem first_row_mem {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (C : Quotient p.square) :
    C∈squareAt p (rowFirst p C) := by
  apply (squareAt_mem_appearanceBlocks p _ C).mpr
  exact Finset.min'_mem _ (appearanceBlocks_nonempty p.square (rowCopy τ) C)
private theorem last_row_mem {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (C : Quotient p.square) :
    C∈squareAt p (rowLast p C) := by
  apply (squareAt_mem_appearanceBlocks p _ C).mpr
  exact Finset.max'_mem _ (appearanceBlocks_nonempty p.square (rowCopy τ) C)
private theorem first_circle_mem {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (C : Quotient p.circle) :
    C∈circleAt p (rootedCircleFirst p C) := by
  apply (circleAt_mem_appearanceBlocks p _ C).mpr
  exact Finset.min'_mem _ (appearanceBlocks_nonempty p.circle Sigma.fst C)
private theorem last_circle_mem {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (C : Quotient p.circle) :
    C∈circleAt p (rootedCircleLast p C) := by
  apply (circleAt_mem_appearanceBlocks p _ C).mpr
  exact Finset.max'_mem _ (appearanceBlocks_nonempty p.circle Sigma.fst C)

/-- Rows with genuinely distinct first/last copies contribute exactly two
endpoints each, even when the root coincides with an old row in its copy. -/
theorem middleRowClasses_global_identity {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    (∑ b,(middleRowClasses p b).card)+2*Nat.card (Quotient p.square)=∑ b,(squareAt p b).card := by
  have h := finite_incidence_middle_identity (squareAt p) (rowFirst p) (rowLast p)
    (first_row_mem p) (last_row_mem p) (rowFirst_le_of_mem p) (row_le_last_of_mem p)
  have hz : Finset.univ.filter (fun C : Quotient p.square => rowFirst p C=rowLast p C)=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro C _ he
    exact (ne_of_lt (hrepeat C)) he
  simpa only [middleRowClasses,hz,Finset.card_empty,add_zero,Nat.card_eq_fintype_card] using h

/-- Singleton circles carry the exact correction to the usual two-endpoint
middle-appearance identity. -/
theorem middleCircleClasses_global_identity {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :
    (∑ b,(middleCircleClasses p b).card)+2*Nat.card (Quotient p.circle)=
      (∑ b,(circleAt p b).card)+(singletonCircles p).card := by
  simpa only [middleCircleClasses,singletonCircles,Nat.card_eq_fintype_card] using
    finite_incidence_middle_identity (circleAt p) (rootedCircleFirst p) (rootedCircleLast p)
      (first_circle_mem p) (last_circle_mem p) (circleFirst_le_of_mem p) (circle_le_last_of_mem p)

theorem sourceRowsAt_card {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    (sourceRowsAt p b).card=(τ b).squares := by
  unfold sourceRowsAt
  rw [Finset.card_image_of_injective]
  · simp
  · intro u v h
    exact p.source_square_injective b u v (Quotient.exact h)

theorem root_mem_sourceRowsAt_iff {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    Quotient.mk p.square (Sum.inr b)∈sourceRowsAt p b ↔ RootIsOld p b := by
  simp only [sourceRowsAt,Finset.mem_image,Finset.mem_univ,true_and,Quotient.eq,RootIsOld]

/-- The only within-copy row multiplicity is exactly the repeated-root sector. -/
theorem squareAt_card_add_repeatIndicator {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) (b : Fin K) :
    (squareAt p b).card+repeatIndicator k b=(τ b).squares+1 := by
  by_cases h0 : k b=0
  · have hr : RootIsOld p b := by simpa only [SectorMarked,h0,ite_true] using hm b
    have hc := (root_mem_sourceRowsAt_iff p b).mpr hr
    simp only [squareAt,Finset.card_insert_of_mem hc,sourceRowsAt_card,repeatIndicator,h0,ite_true]
  · have hr : ¬RootIsOld p b := by
      have hh := hm b
      unfold SectorMarked at hh
      rw [ite_eq_right h0] at hh
      split_ifs at hh <;> exact hh.1
    have hc : Quotient.mk p.square (Sum.inr b)∉sourceRowsAt p b :=
      fun h => hr ((root_mem_sourceRowsAt_iff p b).mp h)
    simp only [squareAt,Finset.card_insert_of_notMem hc,sourceRowsAt_card,repeatIndicator,h0,ite_false,add_zero]

theorem circleAt_card_add_circleLoss {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (b : Fin K) :
    (circleAt p b).card+circleLoss p b=(τ b).interior+2+2 := by
  have hsource : (sourceCirclesAt p b).card ≤ (τ b).interior+2 := by
    exact (Finset.card_image_le).trans_eq (by simp)
  have hcap : (circleAt p b).card ≤ (τ b).interior+2+2 := by
    have h0 := Finset.card_insert_le (Quotient.mk p.circle (outerCircle τ b 0))
      (insert (Quotient.mk p.circle (outerCircle τ b 1)) (sourceCirclesAt p b))
    have h1 := Finset.card_insert_le (Quotient.mk p.circle (outerCircle τ b 1)) (sourceCirclesAt p b)
    change (circleAt p b).card ≤ _ at h0
    omega
  exact Nat.add_sub_of_le hcap

theorem properHorizontalShape_circle_count {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.interior+2=2*τ.squares+1 := by
  obtain ⟨j,hj,ts,_,rfl⟩ := hτ
  have hne : (List.ofFn (fun i => Cactus.encode (ts i)))≠[] := by
    intro he
    have hl := congrArg List.length he
    simp only [List.length_ofFn,List.length_nil] at hl
    omega
  have hb := FramedShape.chain_balanced hne (by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact Cactus.encode_balanced (ts i))
  unfold FramedShape.Balanced at hb
  omega

/-- Exact global deficit bookkeeping, retaining all singleton circles and
requiring only the separately provable genuine row-repetition property. -/
theorem dimensionDeficit_global_middle_of_circle_count {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (hcount : ∀ b,(τ b).interior+2=2*(τ b).squares+1)
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    2*dimensionDeficit p=(∑ b,(weightedMiddle p b : ℤ))-(K : ℤ)+2+
      2*(∑ b,(repeatIndicator k b : ℤ))+(∑ b,(circleLoss p b : ℤ))-
        ((singletonCircles p).card : ℤ) := by
  have hr := middleRowClasses_global_identity p hrepeat
  have hc := middleCircleClasses_global_identity p
  have hlocalR : (∑ b,(squareAt p b).card)+(∑ b,repeatIndicator k b)=
      (∑ b,(τ b).squares)+K := by
    have hh := Finset.sum_congr rfl (fun b (_ : b∈(Finset.univ : Finset (Fin K))) =>
      squareAt_card_add_repeatIndicator p k hm b)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hh
  have hlocalC : (∑ b,(circleAt p b).card)+(∑ b,circleLoss p b)=
      2*(∑ b,(τ b).squares)+3*K := by
    have hpoint (b : Fin K) :
        (circleAt p b).card+circleLoss p b=2*(τ b).squares+3 := by
      have hh := circleAt_card_add_circleLoss p b
      rw [hcount b] at hh
      omega
    have hh := Finset.sum_congr rfl
      (fun b (_ : b∈(Finset.univ : Finset (Fin K))) => hpoint b)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.mul_sum] at hh
    omega
  have hweighted : (∑ b,weightedMiddle p b)=2*(∑ b,(middleRowClasses p b).card)+
      (∑ b,(middleCircleClasses p b).card) := by
    simp only [weightedMiddle,Finset.sum_add_distrib,Finset.mul_sum]
  have hrZ := congrArg (fun n : ℕ => (n : ℤ)) hr
  have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hc
  have hRZ := congrArg (fun n : ℕ => (n : ℤ)) hlocalR
  have hCZ := congrArg (fun n : ℕ => (n : ℤ)) hlocalC
  have hMZ := congrArg (fun n : ℕ => (n : ℤ)) hweighted
  unfold dimensionDeficit
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  push_cast at hrZ hcZ hRZ hCZ hMZ ⊢
  linarith

theorem dimensionDeficit_global_middle_identity {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (hproper : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    2*dimensionDeficit p=(∑ b,(weightedMiddle p b : ℤ))-(K : ℤ)+2+
      2*(∑ b,(repeatIndicator k b : ℤ))+(∑ b,(circleLoss p b : ℤ))-
        ((singletonCircles p).card : ℤ) :=
  dimensionDeficit_global_middle_of_circle_count p k hm (fun b => properHorizontalShape_circle_count (hproper b)) hrepeat

/-- Every singleton circle belongs to exactly one copy, namely its common
first and last appearance. -/
theorem singletonCirclesAt_sum_card {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :
    (∑ b,(singletonCirclesAt p b).card)=(singletonCircles p).card := by
  classical
  have hset (b : Fin K) : singletonCirclesAt p b=
      Finset.univ.filter (fun C => rootedCircleFirst p C=b ∧ rootedCircleLast p C=b) := by
    ext C
    simp only [singletonCirclesAt,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_,h⟩
      simpa only [h.1] using first_circle_mem p C
  have hcard (b : Fin K) : (singletonCirclesAt p b).card=
      ∑ C : Quotient p.circle,
        if rootedCircleFirst p C=b ∧ rootedCircleLast p C=b then (1 : ℕ) else 0 := by
    rw [hset]
    exact (Finset.sum_boole (R := ℕ)
      (fun C => rootedCircleFirst p C=b ∧ rootedCircleLast p C=b) Finset.univ).symm
  simp only [hcard]
  rw [Finset.sum_comm]
  have hpoint (C : Quotient p.circle) :
      (∑ b : Fin K,if rootedCircleFirst p C=b ∧ rootedCircleLast p C=b then (1 : ℕ) else 0)=
        if rootedCircleFirst p C=rootedCircleLast p C then 1 else 0 := by
    by_cases he : rootedCircleFirst p C=rootedCircleLast p C
    · simp only [he,and_self,ite_true]
      simp
    · have hne (b : Fin K) : ¬(rootedCircleFirst p C=b ∧ rootedCircleLast p C=b) := by
        intro hb
        exact he (hb.1.trans hb.2.symm)
      simp only [hne,ite_false,Finset.sum_const_zero,he]
  simp only [hpoint]
  simpa only [singletonCircles,Nat.cast_id] using
    Finset.sum_boole (R := ℕ)
      (fun C : Quotient p.circle => rootedCircleFirst p C=rootedCircleLast p C) Finset.univ

/-- The deficit is the exact total of the local charges, including the
singleton correction, with the cyclic trace normalization retained. -/
theorem dimensionDeficit_eq_sum_localCharge {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (hproper : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C) :
    2*dimensionDeficit p=(∑ b,localCharge p k b)-(K : ℤ)+2 := by
  have h := dimensionDeficit_global_middle_identity p k hm hproper hrepeat
  have hs := congrArg (fun n : ℕ => (n : ℤ)) (singletonCirclesAt_sum_card p)
  push_cast at hs
  simp only [localCharge,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith

/-- Genuine sector marking and the actual Wick mate permutation imply the
row-repetition premise of the exact middle-appearance accounting. -/
theorem dimensionDeficit_global_middle_identity_of_pairing
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (W : Pairing p k) (hproper : ∀ b,ProperHorizontalShape (τ b))
    (hm : AllSectorMarked p k) :
    2*dimensionDeficit p=(∑ b,(weightedMiddle p b : ℤ))-(K : ℤ)+2+
      2*(∑ b,(repeatIndicator k b : ℤ))+(∑ b,(circleLoss p b : ℤ))-
        ((singletonCircles p).card : ℤ) :=
  dimensionDeficit_global_middle_identity p k hm hproper
    (rowFirst_lt_rowLast p k W hproper hm)

theorem dimensionDeficit_eq_sum_localCharge_of_pairing
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (W : Pairing p k) (hproper : ∀ b,ProperHorizontalShape (τ b))
    (hm : AllSectorMarked p k) :
    2*dimensionDeficit p=(∑ b,localCharge p k b)-(K : ℤ)+2 :=
  dimensionDeficit_eq_sum_localCharge p k hm hproper
    (rowFirst_lt_rowLast p k W hproper hm)

end EllipsoidFitting.Graph.InitialRootedWick
