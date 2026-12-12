import roadmap.critical_intermediate_pinned_inventory
import roadmap.critical_intermediate_fresh_record_price
import roadmap.critical_word_price_moments

/-! Bounds for mixed old and fresh roots at a common physical scale for
word length and single-tree size. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport HorizontalPins
  Quantitative ProperRecursion VerticalTailVariance
open private two_of_mem_ne from graph.polynomial.vertical.initial_inventory
open private rootRowAddr addressFiber count_addresses address_mem cols_with_trace from roadmap.critical_intermediate_pinned_inventory

variable {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
variable (W : Pairing p k) (g : ∀b,ProfileShape (τ b)) (hm : AllSectorMarked p k)

include W hm in
private theorem fresh_root_cross (b : Fin K) (hf : k b≠0) :
    ∃ y, p.square.r y (.inr b) ∧ rowCopy τ y≠b := by
    let l := p.canonicalLabeling
    have hmark : Marked (τ b) (k b) (l.rootRow b) (l.sourceRows b) (l.sourceCircles b) (l.outerLeft b) (l.outerRight b) := by
      apply (l.marked_iff k b).mpr
      simpa only [l,Pattern.canonicalLabeling_pattern] using hm b
    obtain ⟨u,v,hv⟩ := fresh_marked_external_root_factor τ k l.rootRow l.sourceRows l.sourceCircles
      l.outerLeft l.outerRight (p.canonicalPairing k W) b hf (l.outer_distinct b) hmark
    let t := rootSlot τ k b u v
    let V := p.canonicalPairing k W
    let y := (V.val.val t).1
    have hnum := (congrFun l.copyCoordinate_eq_numericCoordinate y).symm.trans
      ((V.property t).trans (congrFun l.copyCoordinate_eq_numericCoordinate t.1))
    have hrel : l.pattern.square.r (factorRow τ y) (.inr b) := congrArg Prod.fst hnum
    have hl : l.pattern=p := Pattern.canonicalLabeling_pattern p
    rw [hl] at hrel
    refine ⟨factorRow τ y,hrel,?_⟩
    rw [factorRow_copy]
    exact hv

include W hm in
private theorem mixed_rows_with_root_address :
    3*(rowPins p).card ≤ pinnedRows p + 2*K ∧ 2*(rowPins p).card ≤ pinnedRows p+K := by
  let R := rootRowAddr p
  have hsum := count_addresses R (rowPins p) (fun a => Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  simp only [Fintype.card_fin] at hsum
  have hpt (q) (hq : q∈rowPins p) : 3 ≤ (rowGroups p q).card + 2*(addressFiber R q).card ∧
      2 ≤ (rowGroups p q).card + (addressFiber R q).card := by
    rcases Finset.mem_union.mp hq with hroot|hlarge
    · obtain ⟨b,_,he⟩ := Finset.mem_image.mp hroot
      have hb : b∈addressFiber R q := address_mem.mpr he
      have hr : (∃a,a∈rowGroups p q) ∨ (∃ b'∈addressFiber R q,b'≠b) := by
        by_cases ho : k b=0
        · have hh : RootIsOld p b := by simpa only [SectorMarked,ho,ite_true] using hm b
          obtain ⟨u,hu⟩ := hh
          exact Or.inl ⟨b,(rowGroups_mem p).mpr ⟨u,(Quotient.sound hu).trans he⟩⟩
        · obtain ⟨y,hy,hne⟩ := fresh_root_cross p k W hm b ho
          cases y with
          | inl y => exact Or.inl ⟨y.1,(rowGroups_mem p).mpr ⟨y.2,(Quotient.sound hy).trans he⟩⟩
          | inr b' => exact Or.inr ⟨b',address_mem.mpr ((Quotient.sound hy).trans he),hne⟩
      rcases hr with ⟨a,ha⟩|⟨a,ha,hne⟩
      · have h1 := Finset.card_pos.mpr ⟨_,ha⟩
        have h2 := Finset.card_pos.mpr ⟨_,hb⟩
        omega
      · have h2 := two_of_mem_ne _ ha hb hne
        omega
    · have := (Finset.mem_filter.mp hlarge).2
      omega
  constructor
  · simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,←Finset.mul_sum,
      hsum,Nat.mul_comm (rowPins p).card 3,pinnedRows] using Finset.sum_le_sum (fun q hq => (hpt q hq).1)
  · simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      hsum,Nat.mul_comm (rowPins p).card 2,pinnedRows] using Finset.sum_le_sum (fun q hq => (hpt q hq).2)

include W g hm in
/-- Repeated roots already hit a source row in their own copy. Counting this
incidence together with the external mate needed by each fresh root cuts
the mixed four-copy inventory by twenty pins. -/
theorem mixed_pinned_total :
    (pinnedRows p:ℤ)+(pinnedCols p:ℤ) ≤ 6*dimensionDeficit p+12*(K:ℤ)-6 := by
  obtain ⟨hr,hr'⟩ := mixed_rows_with_root_address p k W hm
  have hc := cols_with_trace p
  have he := exact_surplus p k W g hm
  omega

open private traceAddr boundaryAddr trace_pin boundary_pin rootCol_addresses trace_port from roadmap.critical_intermediate_pinned_inventory
open private first_circle_mem last_circle_mem from graph.vertical.initial.global.middle_bookkeeping

private theorem nontrace_singleton_of_few_groups {q : Quotient p.circle} {b : Fin K}
    (hb : b∈colGroups p q) (ht : ¬ ∃a, traceAddr p a=q) (h : (colGroups p q).card < 2) :
    q ∈ singletonCircles p := by
  have at_copy (u : Fin K) (hu : q∈circleAt p u) : u=b := by
    obtain ⟨⟨a,e⟩,ha,he⟩ := (mem_circleAt_iff p u q).mp hu
    change a=u at ha
    subst a
    cases e with
    | inl i =>
      have hu : u∈colGroups p q := (colGroups_mem p).mpr ⟨i,he⟩
      by_contra hn
      have := two_of_mem_ne _ hu hb hn
      omega
    | inr i =>
      obtain ⟨a,ha⟩ := trace_port p (b:=u) (i:=i)
      exact (ht ⟨a,ha.trans he⟩).elim
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(at_copy _ (first_circle_mem p q)).trans
    (at_copy _ (last_circle_mem p q)).symm⟩

include W hm in
private theorem mixed_cols_with_singletons (hK : 1< K) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    3*(colPins p).card ≤ pinnedCols p + 6*K := by
  have ht := count_addresses (traceAddr p) (colPins p) (trace_pin p)
  have hb := count_addresses (boundaryAddr p) (colPins p) (boundary_pin p)
  simp only [Fintype.card_prod,Fintype.card_fin] at ht hb
  have hsing := singletonCircles_card_le_repeatedCopies p k W hK hshape hm
  have hrep : Nat.card (RepeatedCopy k) ≤ K := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hsum : (∑q∈colPins p,if q∈singletonCircles p then 1 else 0) ≤ K := by
    rw [Finset.sum_boole]
    apply (Finset.card_le_card _).trans (hsing.trans hrep)
    exact fun _ h => (Finset.mem_filter.mp h).2
  have hpt (q) (hq : q∈colPins p) : 3 ≤ (colGroups p q).card
      +3*(addressFiber (traceAddr p) q).card+(addressFiber (boundaryAddr p) q).card
      +(if q∈singletonCircles p then 1 else 0) := by
    by_cases he : ∃b,traceAddr p b=q
    · obtain ⟨a,ha⟩ := he
      have hh := Finset.card_pos.mpr ⟨a,address_mem.mpr ha⟩
      omega
    rcases Finset.mem_union.mp hq with hroot|hlarge
    · obtain ⟨x,hx⟩ := (rootCol_addresses p hroot).resolve_left he
      have has := Finset.card_pos.mpr ⟨x,address_mem.mpr hx⟩
      have hg : x.1∈colGroups p q := (colGroups_mem p).mpr ⟨_,hx⟩
      have pos := Finset.card_pos.mpr ⟨_,hg⟩
      by_cases h : 2≤(colGroups p q).card
      · omega
      have hc := nontrace_singleton_of_few_groups p hg he (by omega)
      rw [ite_eq_left hc];omega
    · have := (Finset.mem_filter.mp hlarge).2
      omega
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_const,Finset.sum_add_distrib,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,ht,hb] at hs
  unfold pinnedCols; omega

include W hm in
/-- In a genuine horizontal word, any source-boundary class that has only
one source incidence and no trace port is a singleton. These classes inject
into the old-root copies. -/
theorem mixed_horizontal_pinned_total (hK : 1< K) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (pinnedRows p:ℤ)+(pinnedCols p:ℤ) ≤ 6*dimensionDeficit p+10*(K:ℤ)-6 := by
  obtain ⟨hr,hr'⟩ := mixed_rows_with_root_address p k W hm
  have hc := mixed_cols_with_singletons p k W hm hK hshape
  have he := exact_surplus p k W (fun b => Or.inl (hshape b)) hm
  omega

/-- A nonzero term of any Hermite sector of an actual horizontal word
admits a covering record with at most 6z+34 source incidences. -/
theorem mixed_record_total_incidence {d m j N S : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 2≤ j) (hg : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 2*(j*S)+1≤ N) (k : Fin 4 → Fin 5) (x : Raw f j d m)
    (hx : rawTerm k x≠0) :
    let z := (dimensionDeficit x.2.pattern).toNat
    2≤ z ∧ ∃ P : Record z d m, P.Covers N k (by omega : 0< j) x ∧
      P.R + (∑u,Fintype.card (Col P.M u)) ≤ 6*z+34 := by
  have hshape (w : Fin j → f.support) : ProperHorizontalShape (framedWord w) :=
    ⟨j,hj,(fun i => (w i).val),(fun i => hg _ (w i).property),rfl⟩
  obtain ⟨hz,P,hP,hR,hC⟩ := record_of_source_geometry_with_counts (by omega : 0< j)
    (fun w => Or.inl (hshape w)) hs hN k (fun w p W hm =>
      dimensionDeficit_ge_traceOrder (q:=2) p k W (by decide) (fun b => hshape (w b)) hm) x hx
  have hm : AllSectorMarked x.2.pattern k := by
    by_contra hn
    exact hx (by simp [rawTerm,hn])
  have hcard : Nat.card (Pairing x.2.pattern k) ≠ 0 := by
    intro hzero
    exact hx (by simp [rawTerm,hm,hzero])
  obtain ⟨W⟩ := (Nat.card_ne_zero.mp hcard).1
  have hh := mixed_horizontal_pinned_total x.2.pattern k W hm (by decide) (fun b => hshape (x.1 b))
  refine ⟨hz,P,hP,?_⟩
  rw [hR,hC]
  omega

open EllipsoidFitting.Roadmap
open private recordPrice from graph.polynomial.vertical.created_fourth

/-- Universal factor for a word with at most 66 prescribed incidences. -/
noncomputable def mixedWordConstant : ℝ :=
  8^265 * 4 * 3^66 * (Nat.factorial 66:ℝ) * Real.exp (2*300000000)

theorem mixedWordConstant_nonneg : 0 ≤ mixedWordConstant := by dsimp only [mixedWordConstant];positivity

private theorem exponential_row_price {d m a b j : ℕ} {γ H : ℝ} (hd : 1≤ d)
    (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hj : 0< j) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f≤1)
    (hM : FiniteForcing.costMoment γ f≤300000000) (hH : 1≤ H) (hjH : (j:ℝ)≤ H)
    (hs : ∀t∈f.support,(t.cost:ℝ)≤ H) (hp : a+b≤66) (pr : Fin a ↪ Fin m) (pc : Fin b ↪ Fin d) :
    4^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins pr pc),(horizontalWordKernel f hj F)^2) ≤
      (mixedWordConstant*H^(a+b))*sourceSquare 4 d m 256 a b := by
  let v := fun w : Fin j → f.support => ∏l,|f (w l).val|
  let W := ∑ F ∈ Finset.univ.filter (UsesPins pr pc),(horizontalWordKernel f hj F)^2
  let P := (m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)
  have hr := Fintype.card_le_of_embedding pr
  have hc := Fintype.card_le_of_embedding pc
  simp only [Fintype.card_fin] at hr hc
  have hP : 0< P := mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hr) (by exact_mod_cast Nat.descFactorial_pos.mpr hc)
  have hH0 := zero_lt_one.trans_le hH
  have hraw := signed_pinned_word_kernel hd hg hcal hj f hf v pr pc
  have he := signedWordPrice_le_exponentialWordPrice (d:=d) (m:=m) (a:=a) (b:=b) hg hj hH0 f hv hs v
    (fun w => by simp only [v,←Finset.abs_prod,sq_abs]; exact le_rfl)
  have hW : 4^(1+4*a+2*b)*W ≤ signedWordPrice d m a b j γ f v := by
    unfold signedWordPrice
    apply (le_div_iff₀ hP).mpr
    have hW₀ : 0≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ = 4^(1+4*a+2*b)*(P*W) := by ring
         _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
           (by simpa only [W,P,horizontalWordKernel,Nat.cast_mul] using hraw)
           (mul_nonneg hP.le hW₀) (by positivity)
  have hlarge : exponentialWordPrice d m a b j H (FiniteForcing.costMoment γ f) ≤
      mixedWordConstant*d*H^(a+b)/P := by
    apply div_le_div_of_nonneg_right _ hP.le
    have hmix : Real.exp (2*j*FiniteForcing.costMoment γ f/H) ≤ Real.exp (2*300000000) := by
      apply Real.exp_le_exp.mpr ((div_le_iff₀ hH0).mpr _)
      calc _ ≤ 2*(j:ℝ)*300000000 := mul_le_mul_of_nonneg_left hM (by positivity)
           _ ≤ _ := by linarith only [hjH]
    have h8 : (8:ℝ)^(1+4*a+2*b) ≤ 8^265 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (3:ℝ)^b ≤ 3^66 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfac : ((a+b).factorial:ℝ) ≤ (Nat.factorial 66:ℝ) := by exact_mod_cast Nat.factorial_le hp
    calc _ = (8^(1+4*a+2*b)*4*3^b*((a+b).factorial:ℝ)*Real.exp (2*j*FiniteForcing.costMoment γ f/H))*d*H^(a+b) := by ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (pow_nonneg hH0.le _)
           apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
           dsimp only [mixedWordConstant]
           gcongr
  apply (hW.trans (he.trans hlarge)).trans
  have hbase : (d:ℝ) ≤ 4^(1+4*a+2*b)*256^(a+b+2)*(2*d) := by
    calc _ ≤ 2*(d:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) d]
         _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
           (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  change _ ≤ _*((4:ℝ)^(1+4*a+2*b)*256^(a+b+2)*(2*d)/P)
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hP.le
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hbase
    (mul_nonneg mixedWordConstant_nonneg (pow_nonneg hH0.le _)))

/-- A complete, untruncated source word pays at the scale of the larger of
its length and one tree cutoff, even though `Covers` permits larger words. -/
theorem mixed_record_sum_at_word_scale {d m j N z : ℕ} {γ H : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 1≤ d) (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (hj : 0< j)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f≤1)
    (hM : FiniteForcing.costMoment γ f≤300000000) (hH : 1≤ H) (hjH : (j:ℝ)≤ H)
    (hs : ∀t∈f.support,(t.cost:ℝ)≤ H) (k : Fin 4 → Fin 5) (hz : z≤4) (P : Record z d m)
    (hpins : P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*z+34) :
    (∑x : Raw f j d m, if P.Covers N k hj x then rawTerm k x else 0) ≤
      (mixedWordConstant^2*H^(3*z+17))*recordPrice P 256 := by
  let A := fun u => Fintype.card (Row P.M u)
  let C := fun u => Fintype.card (Col P.M u)
  have htot : (∑u,A u)+(∑u,C u)≤6*z+34 := hpins
  have hU (u) : A u+C u≤66 := by
    have ha := Finset.single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hc := Finset.single_le_sum (f:=C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hH0 := zero_lt_one.trans_le hH
  have hY : 0 ≤ mixedWordConstant^2*H^(3*z+17) := by positivity
  apply fixed_record_sum_at_kernel hj k hz P hY
  apply (profileMass_le_sqrt _ _ _ _ _ (fun _ => word_kernel_nonneg hj f)).trans
  rw [←Real.sqrt_sq hY,←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  let F := fun u => sourceSquare 4 d m 256 (A u) (C u)
  have hF : 0≤∏u,F u := Finset.prod_nonneg fun u _ => by dsimp [F,sourceSquare]; positivity
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
    (f:=fun u => 4^(1+4*A u+2*C u)*(∑ Z ∈ Finset.univ.filter
      (UsesPins (rowPin P.M P.rs u) (colPin P.M P.cs u)),(horizontalWordKernel f hj Z)^2))
    (fun u _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun u _ => exponential_row_price hd hg hcal hj f hf hv hM hH hjH hs (hU u)
      (rowPin P.M P.rs u) (colPin P.M P.cs u))
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  apply hh.trans
  change (∏u : Fin 4,(mixedWordConstant*H^(A u+C u))*F u)≤_*∏u,F u
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ hF
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,mul_pow,←pow_mul,←pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by positivity)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins
