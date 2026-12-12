import roadmap.critical_first_eighth_cutoff

/-! # Collision moments for bounded branching and logarithmic stems

At fixed arity and branching height, logarithmic stems yield polynomially
many supported trees and a bounded coefficient per tree. The fixed-word
deficit estimate then pays every surviving collision, including the
minimum deficit, at each fixed location. -/

open Filter Asymptotics Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin ShortCollision ShortTrees VerticalTailVariance
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

/-- Maximum number of branching nodes and leaves at a prescribed arity and height. -/
def branchingNodeBound (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => 1+a*branchingNodeBound a h

private theorem bounded_cost_card_coeff (a T h : ℕ) :
    Fintype.card (BoundedTree a T h) ≤ ((a+1)*(T+1))^(branchingNodeBound a h) ∧
    ∀ u : BoundedTree a T h, u.derivation.cost ≤ (T+1)*branchingNodeBound a h ∧
      ∀ (b : ℕ → ℝ) (L D : ℕ), (∀ j, |b j| ≤ 5) →
        |fullCoefficient b L D u.derivation| ≤ 5^(branchingNodeBound a h) := by
  induction h with
  | zero => exact ⟨by change Fintype.card PEmpty ≤ _; simp,fun u => PEmpty.elim u⟩
  | succ h ih =>
    let N := branchingNodeBound a h
    let B := (a+1)*(T+1)
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨?_,?_⟩
    · change Fintype.card (Σ l : Fin (T+1), Σ j : Fin (a+1), Fin j.val → BoundedTree a T h) ≤ B^(1+a*N)
      simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin]
      calc _ ≤ ∑ _ : Fin (T+1), ∑ _ : Fin (a+1), (B^N)^a := Finset.sum_le_sum fun _ _ =>
                 Finset.sum_le_sum fun j _ => (Nat.pow_le_pow_left ih.1 _).trans
                   (Nat.pow_le_pow_right (Nat.pow_pos hB) (Nat.le_of_lt_succ j.isLt))
           _ = _ := by simp [B,pow_add,pow_mul,pow_right_comm]; ring
    · rintro ⟨l,j,v⟩
      have hj := Nat.le_of_lt_succ j.isLt
      have hl := Nat.le_of_lt_succ l.isLt
      constructor
      · simp only [BoundedTree.derivation,DerivationTree.cost_node,List.map_ofFn,List.sum_ofFn]
        have hc := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (ih.2 (v i)).1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,smul_eq_mul] at hc
        calc 1+l.val+∑ i, (v i).derivation.cost ≤ (T+1)+a*((T+1)*N) :=
               Nat.add_le_add (by omega) (hc.trans (Nat.mul_le_mul_right _ hj))
             _ = _ := by dsimp [N,branchingNodeBound]; ring
      · intro b L D hb
        simp only [BoundedTree.derivation,fullCoefficient,List.length_ofFn,List.map_ofFn,List.prod_ofFn]
        split
        · rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,Finset.abs_prod]
          have hc := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => abs_nonneg _) (fun i _ => (ih.2 (v i)).2 b L D hb)
          simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
          apply (mul_le_mul (hb _) (hc.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hj))
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)).trans_eq
          simp only [branchingNodeBound,pow_add,pow_one,pow_mul,pow_right_comm]
        · simp

private theorem bounded_input (a T h : ℕ) (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5) :
    let f := (retained b L D S).filter (BoundedTree.InShortFamily a T h)
    finiteCoefficientL1 f ≤ ((5:ℝ)*(a+1)*(T+1))^(branchingNodeBound a h) ∧
      ∀ t ∈ f.support, t.cost ≤ (T+1)*branchingNodeBound a h := by
  let f := (retained b L D S).filter (BoundedTree.InShortFamily a T h)
  obtain ⟨hcard,hu⟩ := bounded_cost_card_coeff a T h
  have rep (t) (ht : t ∈ f.support) : ∃ u : BoundedTree a T h, u.derivation = t :=
    (Finset.mem_filter.mp ht).2
  have hsub : f.support ⊆ Finset.univ.image (@BoundedTree.derivation a T h) := by
    intro t ht
    obtain ⟨u,rfl⟩ := rep t ht
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hcard))
  refine ⟨?_,fun t ht => by obtain ⟨u,rfl⟩ := rep t ht; exact (hu u).1⟩
  change (∑ t ∈ f.support, |f t|) ≤ _
  calc
    _ ≤ ∑ _ ∈ f.support, (5:ℝ)^branchingNodeBound a h := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨u,rfl⟩ := rep t ht
      rw [show f u.derivation = retained b L D S u.derivation from Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp ht).2]
      change |if u.derivation.cost ≤ S then fullCoefficient b L D u.derivation else 0| ≤ _
      split
      · exact (hu u).2 b L D hb
      · simp
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc' : (f.support.card:ℝ) ≤ (((a:ℝ)+1)*(T+1))^branchingNodeBound a h := by exact_mod_cast hc
      exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by rw [←mul_pow]; ring_nf)

/-- Every nonzero signed collision is counted in the positive actual-deficit tail. -/
theorem signed_collision_mass_le_deficit_tail {q n d m D : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hD : ∀ t ∈ f.support, t.cost ≤ D) (C : Fin (2*q) → Bool) :
    let k := 2*q*(n+2)
    (∑ X : SupportedOriginalWickInput f k, |signedCollisionTerm d m C X|) ≤
      ∑ z ∈ Finset.Ico q (2*k*D+2), actualDeficitCoefficientSum f d m k z := by
  let k := 2*q*(n+2)
  let live (X : SupportedOriginalWickInput f k) := signedCollisionTerm d m C X ≠ 0
  calc
    _ ≤ ∑ X : SupportedOriginalWickInput f k, @ite ℝ (live X) (Classical.propDecidable _) (supportedOriginalWickWeight d m X) 0 := by
      apply Finset.sum_le_sum
      intro X _
      by_cases h : live X
      · simpa only [h,ite_true] using signedCollisionTerm_abs_le f C X
      · simp [h,show signedCollisionTerm d m C X = 0 from not_ne_iff.mp h]
    _ = _ := supportedWick_property_mass_eq_deficit_partition (d:=d) (m:=m) (q:=q) hD live
                (fun X hx => by have he := deficit_of_nonzero hd f C X hx; omega)
    _ ≤ ∑ z ∈ Finset.Ico q (2*k*D+2), actualDeficitCoefficientSum f d m k z := by
      apply Finset.sum_le_sum
      intro z _
      have hz := supportedWick_ite_sum_le_actual_deficit (m:=m) (fun X => live X ∧ dimensionDeficit X.trees X.pattern = (z:ℤ)) (fun X h =>
        ⟨overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness,h.2⟩)
      convert hz using 1
      apply Finset.sum_congr rfl
      intro X _
      split_ifs <;> rfl

private theorem fixed_location_mass {q n d m D : ℕ} (hd : 0 < d) (hq : 0 < q)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t) (hD : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (hg : 0 ≤ γ) (hu : γ ≤ 1)
    (hs : (fixedWordCoreBase ((2*q*(n+2))*D):ℝ)/d ≤ 1/2) (C : Fin (2*q) → Bool) :
    (∑ X : SupportedOriginalWickInput f (2*q*(n+2)), |signedCollisionTerm d m C X|) ≤
      2*(d:ℝ)*(4*finiteCoefficientL1 f)^(2*q*(n+2))*((fixedWordCoreBase ((2*q*(n+2))*D):ℝ)/d)^q := by
  exact (signed_collision_mass_le_deficit_tail hd f hD C).trans
    (actualDeficitCoefficientSum_fixed_word_tail_le hd (by positivity) hq f hf hD hcal hg hu hs)


private theorem cap_power_eventually (A : ℝ) (hA : 0 ≤ A) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ d : ℕ in atTop, A*((logarithmicTreeCap d:ℝ)+1)^k ≤ (d:ℝ)^s := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hp := (tendsto_rpow_atTop hs).comp hnat
  let B := A*(722/s)^k
  have hb := (((Real.isLittleO_pow_log_id_atTop (n:=k)).const_mul_left B).comp_tendsto hp).bound zero_lt_one
  filter_upwards [hb,(Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with d hd hl hd0
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  change 1 ≤ Real.log d at hl
  have hcap := Nat.ceil_lt_add_one (show 0 ≤ 720*Real.log d by linarith)
  change (logarithmicTreeCap d:ℝ) < 720*Real.log d+1 at hcap
  have hx : 0 ≤ Real.log ((d:ℝ)^s) := by rw [Real.log_rpow hd']; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change ‖B*Real.log ((d:ℝ)^s)^k‖ ≤ 1*‖(d:ℝ)^s‖ at hd
  rw [Real.norm_of_nonneg (mul_nonneg hB (pow_nonneg hx _)),Real.norm_of_nonneg (Real.rpow_nonneg hd'.le _),one_mul] at hd
  apply le_trans _ hd
  rw [Real.log_rpow hd']
  calc _ ≤ A*(722*Real.log d)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hA
       _ = _ := by dsimp only [B]; rw [mul_assoc,←mul_pow]; congr 2; field_simp

private theorem uniform_size_factors (a T N k l : ℕ) (ha : a ≤ T) (hk : k*N ≤ T) :
    let U := 1000*(T+1)
    4*(5*(a+1)*(T+1))^N ≤ U^(1+2*N) ∧
      2*(500*(k*((T+1)*N)+1))^l ≤ U^(1+2*l) := by
  let U := 1000*(T+1)
  have hx : T+1 ≤ U := by dsimp [U]; omega
  have h5 : 5*(a+1) ≤ U := by dsimp [U]; omega
  have hh : 500*(k*((T+1)*N)+1) ≤ U*U := by
    have he : k*((T+1)*N)+1 ≤ (T+1)*(T+1) := by
      calc _ ≤ (k*N+1)*(T+1) := by nlinarith
           _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ 500*((T+1)*(T+1)) := Nat.mul_le_mul_left _ he
         _ ≤ _ := by dsimp only [U]; nlinarith
  have hpow (b c s : ℕ) (hb : b ≤ U) (hc : c ≤ U*U) : b*c^s ≤ U^(1+2*s) := by
    apply (Nat.mul_le_mul hb (Nat.pow_le_pow_left hc _)).trans_eq
    rw [pow_add,pow_one,pow_mul,pow_two]
  exact ⟨hpow _ _ N (by dsimp [U]; omega) (Nat.mul_le_mul h5 hx), hpow _ _ l (by dsimp [U]; omega) hh⟩

private theorem uniform_scale {d U V F p : ℝ} (hd : 0 < d) (hU : 2 ≤ U)
    (hV : 0 ≤ V) (hF : 0 ≤ F) (k q b s : ℕ)
    (hL : F ≤ U^b) (hB : V ≤ U^s) (hprice : U^(1+b*k+s*q) ≤ d^((q:ℝ)-1-p)) :
    2*d*F^k*(V/d)^q ≤ d^(-p) := by
  have hu : 0 ≤ U := by linarith
  have hr : 2*(U^b)^k*(U^s)^q ≤ U^(1+b*k+s*q) := by
    simp only [pow_add,pow_mul,pow_one]
    gcongr
  calc
    _ ≤ 2*d*(U^b)^k*(U^s/d)^q :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hL _) (by positivity))
        (pow_le_pow_left₀ (div_nonneg hV hd.le) (div_le_div_of_nonneg_right hB hd.le) _) (by positivity) (by positivity)
    _ = (2*(U^b)^k*(U^s)^q)*(d/d^q) := by rw [div_pow]; simp only [div_eq_mul_inv]; ac_rfl
    _ ≤ d^((q:ℝ)-1-p)*(d/d^q) := mul_le_mul_of_nonneg_right (hr.trans hprice) (by positivity)
    _ = _ := by
      rw [show d/d^q = d^(1-(q:ℝ)) by rw [Real.rpow_sub hd,Real.rpow_one,Real.rpow_natCast],←Real.rpow_add hd]
      congr 1
      ring

/-- A uniform range of locations and branching bounds for the original collision.
With T the logarithmic stem cap and N the node bound, the price is linear in
k(1+2N), where k=2q(n+2). Each unit costs log(1000(T+1)) of the log-dimension
budget. The fixed-word metadata costs an additional 601q units. -/
theorem calibrated_growing_branching_collision {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let T := logarithmicTreeCap d
      let U := 1000*(T+1)
      ∀ a h n q : ℕ, 0 < q → ∀ p : ℝ, let N := branchingNodeBound a h
        let k := 2*q*(n+2)
        a ≤ T → k*N ≤ T →
        (1+(1+2*N)*k+601*q:ℕ)*Real.log U ≤ ((q:ℝ)-1-p)*Real.log d →
        let g := f.filter (BoundedTree.InShortFamily a T h)
        ∀ C : Fin (2*q) → Bool, (∑ X : SupportedOriginalWickInput g (2*q*(n+2)),
          |signedCollisionTerm d (m d) C X|) ≤ (d:ℝ)^(-p) := by
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d : ℕ in atTop, ∀ j, |c d j| ≤ 5) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,(witness hε hu).eventually_primal_coefficients.mono fun _ hc => hc.2⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,(witness hε hu).eventually_dual_coefficients.mono fun _ hc => hc.2⟩
  filter_upwards [cap_power_eventually (2*(1000:ℝ)^601) (by positivity) 601 (s:=1) zero_lt_one,
    hdata.1.aspect_range,hdata.2,calibrated_profile_inputs hε hu fam] with d hroom hγ hc hd f T U a h n q hq p N k ha hk hprice g C
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hU : 2 ≤ U := by dsimp [U]; omega
  obtain ⟨hm,hcost⟩ := bounded_input a T h (c d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hc
  obtain ⟨hL,hB⟩ := uniform_size_factors a T N k 300 ha hk
  change fixedWordCoreBase (k*((T+1)*N)) ≤ U^601 at hB
  have hL' : 4*finiteCoefficientL1 g ≤ (U:ℝ)^(1+2*N) := by
    apply (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans
    exact_mod_cast hL
  have hB' : (fixedWordCoreBase (k*((T+1)*N)):ℝ) ≤ (U:ℝ)^601 := by
    rw [←Nat.cast_pow]
    exact Nat.cast_le.mpr hB
  have hs : (fixedWordCoreBase (k*((T+1)*N)):ℝ)/d ≤ 1/2 := by
    have hr : 2*(U:ℝ)^601 ≤ d := by
      dsimp only [U]
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_pow,←mul_assoc]
      simpa only [Real.rpow_one] using hroom
    apply (div_le_iff₀ hd').mpr
    linarith only [hB',hr]
  have hf (t) (ht : t ∈ g.support) := hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  apply (fixed_location_mass (n:=n) (m:=m d) hd.1 hq g hf hcost (γ:=aspect d (m d))
    (by unfold aspect; ring) (by linarith only [hγ.1]) (by linarith only [hγ.2]) hs C).trans
  apply uniform_scale hd' (by exact_mod_cast hU) (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (finiteCoefficientL1_nonneg _))
    k q (1+2*N) 601 hL' hB'
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by exact_mod_cast (show 0 < U by omega)),
    Real.rpow_def_of_pos hd',Real.exp_le_exp]
  simpa only [mul_comm] using hprice

/-- At every fixed location and even moment order 2q, the entire sector with
bounded branching height and arity and logarithmically long individual stems
has absolute mass at most d^(-p) for each p< q-1. This includes all deficits. -/
theorem calibrated_bounded_branching_collision {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (a h n q : ℕ) (hq : 0 < q) {p : ℝ} (hp : p < (q:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let g := f.filter (BoundedTree.InShortFamily a (logarithmicTreeCap d) h)
      ∀ C : Fin (2*q) → Bool, (∑ X : SupportedOriginalWickInput g (2*q*(n+2)),
          |signedCollisionTerm d (m d) C X|) ≤ (d:ℝ)^(-p) := by
  let N := branchingNodeBound a h
  let k := 2*q*(n+2)
  let b := 1+(1+2*N)*k+601*q
  have hpow := cap_power_eventually ((1000:ℝ)^b) (by positivity) b (s:=(q:ℝ)-1-p) (by linarith)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((a+k*N:ℕ):ℝ)
  filter_upwards [calibrated_growing_branching_collision hε hu fam,hpow,hlog,eventually_gt_atTop (0:ℕ)] with d hbig hpow hl hd
  let T := logarithmicTreeCap d
  let U := 1000*(T+1)
  have hl' : ((a+k*N:ℕ):ℝ) ≤ Real.log d := hl
  have ht := Nat.le_ceil (720*Real.log (d:ℝ))
  change 720*Real.log (d:ℝ) ≤ (T:ℝ) at ht
  have ha : a+k*N ≤ T := by exact_mod_cast (show ((a+k*N:ℕ):ℝ) ≤ T by linarith only [hl',ht,Nat.cast_nonneg (α:=ℝ) (a+k*N)])
  apply hbig a h n q hq p ((Nat.le_add_right a (k*N)).trans ha) ((Nat.le_add_left (k*N) a).trans ha)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hU : (0:ℝ) < U := by dsimp [U]; positivity
  have hval : (U:ℝ)^b ≤ (d:ℝ)^((q:ℝ)-1-p) := by
    simpa only [U,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_pow,T] using hpow
  have hlp := Real.log_le_log (pow_pos hU b) hval
  rw [Real.log_pow,Real.log_rpow hd'] at hlp
  exact hlp

private theorem filter_collision_subsum {f : DerivationTree →₀ ℝ} {d m n q : ℕ}
    (P Q : DerivationTree → Prop) [DecidablePred P] [DecidablePred Q]
    (C : Fin (2*q) → Bool) (V : Finset (SupportedOriginalWickInput (f.filter P) (2*q*(n+2))))
    (within : ∀ X ∈ V, ∀ i, Q (X.trees i)) :
    (∑ X ∈ V, |signedCollisionTerm d m C X|) ≤
      ∑ Y : SupportedOriginalWickInput (f.filter Q) (2*q*(n+2)), |signedCollisionTerm d m C Y| := by
  let k := 2*q*(n+2)
  let enc (X : V) : SupportedOriginalWickInput (f.filter Q) k :=
    ⟨fun i => ⟨X.val.trees i,Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (X.val.1 i).property).1,within X.val X.property i⟩⟩,X.val.2⟩
  have ih : Function.Injective enc := by
    rintro ⟨⟨w,A⟩,hw⟩ ⟨⟨v,B⟩,hv⟩ he
    have hwords : w = v := by
      funext i
      exact Subtype.ext (congrArg (fun Y : SupportedOriginalWickInput (f.filter Q) k => Y.trees i) he)
    subst v
    apply Subtype.ext
    exact Sigma.ext rfl (Sigma.mk.inj he).2
  have term (X : V) : signedCollisionTerm d m C (enc X) = signedCollisionTerm d m C X.val := by
    have hc i : (f.filter Q) (X.val.trees i) = (f.filter P) (X.val.trees i) :=
      (Finsupp.filter_apply_pos _ _ (within _ X.property i)).trans
        (Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp (X.val.1 i).property).2).symm
    unfold signedCollisionTerm
    simp only [enc,SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,
      SupportedOriginalWickInput.witness] at hc ⊢
    simp_rw [hc]
  rw [←Finset.sum_coe_sort V]
  simp_rw [←term]
  rw [←Finset.sum_image (s:=Finset.univ) (f:=fun Y => |signedCollisionTerm d m C Y|) ih.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)

/-- The estimate applies to every subset of diagrams in the original moment
whose trees satisfy the branching bounds, with arbitrary other support filters. -/
theorem calibrated_bounded_branching_subsum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (a h n q : ℕ) (hq : 0 < q) {p : ℝ} (hp : p < (q:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P] (C : Fin (2*q) → Bool)
        (V : Finset (SupportedOriginalWickInput (f.filter P) (2*q*(n+2)))),
        (∀ X ∈ V, ∀ i, BoundedTree.InShortFamily a (logarithmicTreeCap d) h (X.trees i)) →
        (∑ X ∈ V, |signedCollisionTerm d (m d) C X|) ≤ (d:ℝ)^(-p) := by
  filter_upwards [calibrated_bounded_branching_collision hε hu fam a h n q hq hp] with d hd f P _ C V hV
  exact (filter_collision_subsum P _ C V hV).trans (hd C)

/-- Delete the entire bounded-branching region from any signed sum of original
diagrams. The error is uniform in the other support filter and in the chosen
set of diagrams, including the unpaid first-location eighth words. -/
theorem calibrated_branching_remainder {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (a h n q : ℕ) (hq : 0 < q) {p : ℝ} (hp : p < (q:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P] (C : Fin (2*q) → Bool)
        (V : Finset (SupportedOriginalWickInput (f.filter P) (2*q*(n+2)))),
        let R := V.filter (fun X => ¬ ∀ i, BoundedTree.InShortFamily a (logarithmicTreeCap d) h (X.trees i))
        |(∑ X ∈ V, signedCollisionTerm d (m d) C X) - ∑ X ∈ R, signedCollisionTerm d (m d) C X|
          ≤ (d:ℝ)^(-p) := by
  filter_upwards [calibrated_bounded_branching_subsum hε hu fam a h n q hq hp] with d hd f P _ C V R
  let inside (X : SupportedOriginalWickInput (f.filter P) (2*q*(n+2))) :=
    ∀ i, BoundedTree.InShortFamily a (logarithmicTreeCap d) h (X.trees i)
  let term := fun X => signedCollisionTerm d (m d) C (X : SupportedOriginalWickInput (f.filter P) (2*q*(n+2)))
  have he : (∑ X ∈ V.filter inside, term X) + ∑ X ∈ R, term X = ∑ X ∈ V, term X := by
    classical
    simpa only [R,inside,Finset.sum_filter] using Finset.sum_filter_add_sum_filter_not V inside term
  change |(∑ X ∈ V, term X) - ∑ X ∈ R, term X| ≤ _
  rw [←he,add_sub_cancel_right]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hd P C _ (fun X hX => (Finset.mem_filter.mp hX).2))

end EllipsoidFitting.Roadmap.ProfileEscape
