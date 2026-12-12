import roadmap.near_optimal_window

/-! # A binary subtree family in the discounted absolute coefficient sum

Each vertex of a complete binary tree can carry any of sixteen independent
stem lengths. The resulting finite lower bound uses coefficient magnitudes. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion

private def fork (p : ℕ × DerivationTree × DerivationTree) : DerivationTree :=
  .node p.1 [p.2.1,p.2.2]

private noncomputable def family : ℕ → Finset DerivationTree
  | 0 => (Finset.range 16).image fun l => .node l []
  | h+1 => ((Finset.range 16) ×ˢ family h ×ˢ family h).image fork

private theorem fork_injective : Function.Injective fork := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ he
  simpa [fork] using he

noncomputable def binaryDecorationStemSum : ℝ := ∑ l ∈ Finset.range 16, (15/16:ℝ)^(1+l)

private theorem family_cost (h : ℕ) : ∀ t ∈ family h, t.cost+16 ≤ 32*2^h := by
  induction h with
  | zero =>
    intro t ht
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
    have := Finset.mem_range.mp hl
    simp
    omega
  | succ h ih =>
    intro t ht
    obtain ⟨⟨l,u,v⟩,hh,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hl,hu,hv⟩ := Finset.mem_product.mp hh |>.imp_right Finset.mem_product.mp
    have := Finset.mem_range.mp hl
    have := ih u hu
    have := ih v hv
    simp [fork,pow_succ]
    omega

private noncomputable abbrev wt (b : ℕ → ℝ) (L D : ℕ) (t : DerivationTree) :=
  |fullCoefficient b L D t| * (15/16:ℝ)^t.cost

private theorem family_sum (b : ℕ → ℝ) {L D : ℕ} (hL : 15 ≤ L) (hD : 2 ≤ D) (h : ℕ) :
    ∑ t ∈ family h, wt b L D t =
      (binaryDecorationStemSum*|b 0|) * (binaryDecorationStemSum^2*|b 0| *|b 2|)^(2^h-1) := by
  induction h with
  | zero =>
    have inj : Function.Injective (fun l : ℕ => DerivationTree.node l []) := fun _ _ he => (DerivationTree.node.inj he).1
    rw [family,Finset.sum_image inj.injOn]
    simp only [pow_zero,Nat.sub_self,mul_one,binaryDecorationStemSum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : l ≤ L := by have := Finset.mem_range.mp hl; omega
    simp [wt,fullCoefficient,hl',mul_comm]
  | succ h ih =>
    have row (l : ℕ) (hl : l ∈ Finset.range 16) (u v : DerivationTree) :
        wt b L D (fork (l,u,v)) = (15/16:ℝ)^(1+l)*|b 2| * (wt b L D u * wt b L D v) := by
      have hl' : l ≤ L := by have := Finset.mem_range.mp hl; omega
      simp [fork,wt,fullCoefficient,hl',hD,abs_mul,pow_add]
      ring
    rw [family,Finset.sum_image fork_injective.injOn,Finset.sum_product]
    calc
      _ = ∑ l ∈ Finset.range 16, ((15/16:ℝ)^(1+l)*|b 2|) * (∑ t ∈ family h, wt b L D t)^2 := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.sum_product,pow_two,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        exact (row l hl u v).trans (by ring)
      _ = _ := by
        rw [←Finset.sum_mul,←Finset.sum_mul,←binaryDecorationStemSum,ih]
        let n := 2^h-1
        have hn : 2^(h+1)-1 = (n+n)+1 := by have := Nat.two_pow_pos h; dsimp [n]; rw [pow_succ]; omega
        rw [hn,pow_succ,pow_add]
        dsimp only [n]
        ring

/-- A complete binary tree with height h and sixteen independent stem
choices at every vertex contributes exponentially in its number of forks. -/
theorem binary_decorations_discounted_l1 (b : ℕ → ℝ) {L D S h : ℕ}
    (hL : 15 ≤ L) (hD : 2 ≤ D) (hS : 32*2^h ≤ S+16) :
    (binaryDecorationStemSum*|b 0|) * (binaryDecorationStemSum^2*|b 0| *|b 2|)^(2^h-1) ≤
      ∑ t ∈ (retained b L D S).support, |retained b L D S t| * (15/16:ℝ)^t.cost := by
  rw [←family_sum b hL hD]
  let f := retained b L D S
  have same (t) (ht : t ∈ family h) : f t = fullCoefficient b L D t := by
    change (if t.cost ≤ S then _ else _) = _
    exact ite_eq_left (by have := family_cost h t ht; omega)
  calc
    _ = ∑ t ∈ family h, |f t| *(15/16:ℝ)^t.cost :=
      Finset.sum_congr rfl fun t ht => by rw [same t ht]
    _ = ∑ t ∈ (family h).filter (· ∈ f.support), |f t| *(15/16:ℝ)^t.cost := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ∈ f.support
      · simp [ht]
      · simp [ht,Finsupp.notMem_support_iff.mp ht]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun _ ht => (Finset.mem_filter.mp ht).2) fun _ _ _ => by positivity

theorem binaryDecorationStemSum_gt_nine : 9 < binaryDecorationStemSum := by
  norm_num [binaryDecorationStemSum,Finset.sum_range_succ]

/-- The calibrated fitting and refutation coefficients both give a strictly
supercritical binary decoration family. Absolute values preserve both signs. -/
theorem calibrated_binary_coefficients {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, 1/6 ≤ |c d 0| ∧ 1/9 ≤ |c d 2| := by
  let P := witness hε hu
  have hlim := (positiveLocalizedActivation_coefficient_tendsto 2).comp P.degree_tendsto
  have hrelu : (1/3:ℝ) < chebCoeff outerF 2 := by
    have h := chebCoeff_outerF_even 0
    norm_num at h
    rw [h]
    have hπ := Real.pi_lt_four
    have hπ₀ := Real.pi_pos
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have htwo : ∀ᶠ d in atTop, (1/3:ℝ) ≤ P.coefficients d 2 := by
    filter_upwards [hlim.eventually (lt_mem_nhds hrelu)] with d hd
    simpa [WitnessGeometry.coefficients,activationCoefficients] using hd.le
  rcases fam with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · filter_upwards [P.eventually_scalar_parameters,htwo] with d hd h2
    obtain ⟨_,_,_,_,_,_,h0,_⟩ := hd
    change 1/6 ≤ |-(P.constant d)| ∧ 1/9 ≤ |-(P.coefficients d 2)|
    simp only [abs_neg]
    exact ⟨(by linarith : (1/6:ℝ) ≤ P.constant d).trans (le_abs_self _),
      (by linarith : (1/9:ℝ) ≤ P.coefficients d 2).trans (le_abs_self _)⟩
  · filter_upwards [P.eventually_scalar_parameters,htwo,P.slack_pos] with d hd h2 hs
    obtain ⟨_,_,hγ,hρ,_,_,h0,_,hF,_⟩ := hd
    have hr : (1/3:ℝ) ≤ dualRatio (P.aspectPlus d) := by
      unfold dualRatio
      apply (le_div_iff₀ (by linarith [hγ.1])).mpr
      linarith [hγ.2]
    have hf : (1/3:ℝ) ≤ P.dualFactor d := by
      apply hr.trans
      apply le_trans _ hF
      nlinarith [mul_pos hρ hs]
    change 1/6 ≤ |P.dualCoefficients d 0| ∧ 1/9 ≤ |P.dualCoefficients d 2|
    rw [P.dualCoefficients_zero,P.dualCoefficients_positive_arity d 2 le_rfl]
    constructor
    · exact (by norm_num : (1/6:ℝ) = (1/2)*(1/3)) ▸ (mul_le_mul h0 hf (by norm_num) (by linarith)).trans (le_abs_self _)
    · exact (by norm_num : (1/9:ℝ) = (1/3)*(1/3)) ▸ (mul_le_mul hr h2 (by norm_num) hρ.le).trans (le_abs_self _)

/-- The discounted absolute coefficient mass is eventually exponential in
the actual retained tree size on each of the two calibrated samples. -/
theorem calibrated_discounted_l1_exponential {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε c (witness hε hu).size d
      (3/2:ℝ)^(S/64) ≤ ∑ t ∈ f.support, |f t| * (15/16:ℝ)^t.cost := by
  filter_upwards [calibrated_binary_coefficients hε hu fam,(degree_tendsto hu).eventually_ge_atTop 32]
    with d hc hdeg S f
  have hS : 32 ≤ S := by
    have h := Nat.le_ceil (witnessCutoff*(degree ε d:ℝ))
    change witnessCutoff*(degree ε d:ℝ) ≤ S at h
    have hK : (32:ℝ) ≤ degree ε d := by exact_mod_cast hdeg
    exact_mod_cast (show (32:ℝ) ≤ S by
      dsimp only [witnessCutoff] at h
      linarith only [h,hK])
  let n := S/32
  let j := Nat.log 2 n
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hlow : 2^j ≤ n := Nat.pow_log_le_self 2 hn
  have hhigh := Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  change n < 2^(j+1) at hhigh
  rw [pow_succ] at hhigh
  have hs : 32*2^j ≤ S+16 := by dsimp only [n] at hlow; omega
  have hgap : S/64 ≤ 2^j := by dsimp only [n] at hhigh; omega
  have hb := binary_decorations_discounted_l1 (c d) (L:=degree ε d) (D:=12*degree ε d+2) (by omega) (by omega) hs
  apply le_trans _ hb
  let A := binaryDecorationStemSum
  have hA : 9 ≤ A := binaryDecorationStemSum_gt_nine.le
  have h0 : 3/2 ≤ A*|c d 0| := by
    linarith only [mul_le_mul hA hc.1 (by norm_num : (0:ℝ) ≤ 1/6) (by linarith : 0 ≤ A)]
  have h2 : 3/2 ≤ A^2*|c d 0| *|c d 2| := by
    have ha := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9) hA 2) hc.1 (by norm_num) (sq_nonneg A)
    linarith only [mul_le_mul ha hc.2 (by norm_num) (mul_nonneg (sq_nonneg A) (abs_nonneg _))]
  calc (3/2:ℝ)^(S/64) ≤ (3/2:ℝ)^(2^j) := pow_le_pow_right₀ (by norm_num) hgap
       _ = (3/2:ℝ)*(3/2:ℝ)^(2^j-1) := by
         rw [←pow_succ',Nat.sub_add_cancel (Nat.one_le_two_pow)]
       _ ≤ _ := mul_le_mul h0 (pow_le_pow_left₀ (by norm_num) h2 _) (by positivity) (by positivity)

end EllipsoidFitting.Roadmap.ProfileEscape
