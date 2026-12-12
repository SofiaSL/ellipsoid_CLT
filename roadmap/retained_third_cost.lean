import roadmap.retained_cost_moment
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Third moment of the cost of a retained tree

The third offspring moment enters linearly in the recursion for the total
decorated progeny. This gives a tail estimate for the original signed tree
coefficients and does not depend on the height or size cutoff. -/

open Polynomial Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.RetainedCost
open Quantitative EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
open private mark moment mark_add mark_mul moment_sum moment_C_mul moment_monomial moment_nonneg moment_powers
  root_cost_moments offspring_moments tree_moments from roadmap.retained_cost_moment

private theorem prod_three (f g : ℝ[X]) : moment 3 (f*g) =
    moment 3 f*moment 0 g+3*moment 2 f*moment 1 g+3*moment 1 f*moment 2 g+moment 0 f*moment 3 g := by
  simp [moment,Function.iterate_succ_apply',mark_add,mark_mul]
  ring

private theorem third_power {f : ℝ[X]} (hf : NonnegativeCoefficients f) (h0 : moment 0 f≤1) (j : ℕ) :
    moment 3 (f^j)≤(j:ℝ)*moment 3 f+3*(j:ℝ)^2*moment 1 f*moment 2 f+(j:ℝ)^3*(moment 1 f)^3 := by
  induction j with
  | zero => simp [moment,mark]
  | succ j ih =>
    have z : moment 0 (f^j)≤1 := by
      change (f^j).eval 1≤1
      rw [eval_pow];exact pow_le_one₀ (moment_nonneg hf 0) h0
    have l := mul_le_of_le_one_right (moment_nonneg (hf.pow j) 3) h0
    have r := mul_le_of_le_one_left (moment_nonneg hf 3) z
    have a := mul_le_mul_of_nonneg_right (moment_powers hf h0 j).1 (moment_nonneg hf 2)
    have b := mul_le_mul_of_nonneg_right (moment_powers hf h0 j).2 (moment_nonneg hf 1)
    rw [pow_succ,prod_three]
    push_cast
    nlinarith only [ih,l,r,a,b,mul_nonneg (moment_nonneg hf 1) (moment_nonneg hf 2),
      pow_nonneg (moment_nonneg hf 1) 3,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (pow_nonneg (moment_nonneg hf 1) 3)]

private theorem geometric_cube_sum (N : ℕ) :
    (∑ l ∈ Finset.range N, ((l:ℝ)+1)^3*(3/4:ℝ)^l)≤1168 := by
  have h (n : ℕ) : (∑ l ∈ Finset.range n, ((l:ℝ)+1)^3*(3/4:ℝ)^l) +
      (4*(n:ℝ)^3+48*(n:ℝ)^2+336*n+1168)*(3/4:ℝ)^n=1168 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ (3/4:ℝ)];push_cast;linear_combination ih
  exact (le_add_of_nonneg_right (by positivity)).trans_eq (h N)

private theorem third_stem {γ : ℝ} (hg : 0≤ γ) (hu : γ≤3/4) (L : ℕ) :
    moment 3 (geometricCost γ L)≤1168 := by
  unfold geometricCost
  rw [moment_sum]
  apply (Finset.sum_le_sum (s:=Finset.range (L+1)) (fun l _ => ?_)).trans (geometric_cube_sum (L+1))
  rw [moment_monomial,mul_comm]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left (pow_nonneg hg _) (by linarith only [hg])).trans (pow_le_pow_left₀ hg hu _)

noncomputable def thirdOffspringMoment {D : ℕ} (p : OffspringLaw D) : ℝ :=
  ∑j,p.mass j*(j.val:ℝ)^3

private theorem third_offspring {D : ℕ} (p : OffspringLaw D) {f : ℝ[X]} (hf : NonnegativeCoefficients f) (h0 : moment 0 f≤1) :
    let g := ∑j,C (p.mass j)*f^(j:ℕ)
    moment 3 g≤ p.mean*moment 3 f+3*p.secondMoment*moment 1 f*moment 2 f+thirdOffspringMoment p*(moment 1 f)^3 := by
  intro g
  unfold g OffspringLaw.mean OffspringLaw.secondMoment thirdOffspringMoment
  rw [moment_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [moment_C_mul]
  exact (mul_le_mul_of_nonneg_left (third_power hf h0 j.val) (p.nonneg j)).trans_eq (by ring)

private theorem third_tree {D : ℕ} (p : OffspringLaw D) (hm : p.mean≤8/9) (hv : p.secondMoment≤32)
    {γ : ℝ} (hg : 0≤ γ) (hu : γ≤3/4) (L n : ℕ) :
    moment 3 (p.decoratedProgenyPolynomial (geometricCost γ L) n) ≤
      1000000000000000*(1+thirdOffspringMoment p) := by
  let cost := geometricCost γ L
  let B : ℝ := 1000000000000000*(1+thirdOffspringMoment p)
  have hc : NonnegativeCoefficients cost := geometricCost_nonnegative hg (by linarith) L
  have M0 : 0≤ thirdOffspringMoment p := Finset.sum_nonneg (fun j _ => mul_nonneg (p.nonneg _) (by positivity))
  have B0 : 0≤ B := by dsimp [B];positivity
  have hcM := root_cost_moments hg hu L
  induction n with
  | zero =>
    simpa [OffspringLaw.decoratedProgenyPolynomial,OffspringLaw.totalProgenyPolynomial,moment,mark,B] using B0
  | succ n previous =>
    let f := p.decoratedProgenyPolynomial cost n
    have hf : NonnegativeCoefficients f := (p.totalProgeny_nonnegative n).comp hc
    let g := ∑j,C (p.mass j)*f^(j:ℕ)
    have hG : NonnegativeCoefficients g := NonnegativeCoefficients.sum _ _ fun j _ => (NonnegativeCoefficients.C (p.nonneg j)).mul (hf.pow _)
    obtain ⟨hf0,hf1,hf2⟩ := tree_moments p hm hv hg hu L n
    obtain ⟨gz,g₁,g₂⟩ := offspring_moments p hf hf0
    have g₃ := third_offspring p hf hf0
    have a := mul_le_mul hm previous (moment_nonneg hf 3) (by norm_num : (0:ℝ)≤8/9)
    have b := mul_le_mul (mul_le_mul hv hf1 (moment_nonneg hf 1) (by norm_num : (0:ℝ)≤32))
      hf2 (moment_nonneg hf 2) (by norm_num : (0:ℝ)≤32*1008)
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (moment_nonneg hf 1) hf1 3) M0
    have e₁ := g₁.trans (mul_le_mul hm hf1 (moment_nonneg hf 1) (by norm_num : (0:ℝ)≤8/9))
    have e₂ := g₂.trans (add_le_add (mul_le_mul hm hf2 (moment_nonneg hf 2) (by norm_num : (0:ℝ)≤8/9))
      (mul_le_mul hv (pow_le_pow_left₀ (moment_nonneg hf 1) hf1 2) (sq_nonneg _) (by norm_num : (0:ℝ)≤32)))
    have root := (mul_le_of_le_one_right (moment_nonneg hc 3) gz).trans (third_stem hg hu L)
    have l := mul_le_mul hcM.2.2 e₁ (moment_nonneg hG 1) (by norm_num : (0:ℝ)≤112)
    have r := mul_le_mul hcM.2.1 e₂ (moment_nonneg hG 2) (by norm_num : (0:ℝ)≤112)
    have branch := mul_le_of_le_one_left (moment_nonneg hG 3) hcM.1
    change moment 3 f≤ B at previous
    rw [OffspringLaw.decoratedProgeny_succ]
    change moment 3 (cost*g) ≤ B
    rw [prod_three]
    change p.secondMoment*moment 1 f*moment 2 f ≤ _ at b
    change moment 2 cost*moment 1 g ≤ _ at l
    change moment 1 cost*moment 2 g ≤ _ at r
    change moment 3 cost*moment 0 g ≤ _ at root
    change moment 3 g≤_ at g₃
    change p.mean*moment 3 f≤(8/9)*B at a
    dsimp only [B] at a ⊢
    nlinarith only [a,b,c,root,l,r,branch,g₃,M0]

/-- An explicit third cost moment for a signed retained expansion. -/
theorem retained_third_cost (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D+1), b j.val^2) {γ : ℝ} (hg : 0≤ γ) (hu : γ≤3/4)
    (hcrit : γ*(∑ j : Fin (D+1), b j.val^2) ≤ 1-γ)
    (hm : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).mean ≤ 8/9)
    (hv : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).secondMoment ≤ 32) :
    let f := retained b L D S
    (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ 1000000000000000*(1+thirdOffspringMoment (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA)) := by
  intro f
  let p := OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA
  let U := (Finset.univ : Finset (BoundedTree D L (S+1)))
  have hsub : f.support ⊆ U.image BoundedTree.derivation := by
    intro t ht
    have hS := retained_support_cost b L D S t ht
    have he : f t=fullCoefficient b L D t := ite_eq_left hS
    have hne := he ▸ Finsupp.mem_support_iff.mp ht
    obtain ⟨u,hu⟩ := BoundedTree.exists_of_admissible_cost_lt (S+1) t
      (fullCoefficient_nonzero_admissible b L D t hne) (by omega)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
  calc
    _ = ∑ t ∈ f.support, γ^t.cost*(fullCoefficient b L D t)^2*(t.cost:ℝ)^3 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [show f t = fullCoefficient b L D t from ite_eq_left (retained_support_cost b L D S t ht)]
    _ ≤ ∑ t ∈ U.image BoundedTree.derivation, γ^t.cost*(fullCoefficient b L D t)^2*(t.cost:ℝ)^3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ u ∈ U, BoundedTree.weight p γ u*(u.cost:ℝ)^3 := by
      rw [Finset.sum_image (fun _ _ _ _ h => BoundedTree.derivation_injective _ h)]
      simp only [BoundedTree.derivation_cost,BoundedTree.fullCoefficient_derivation]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
        (BoundedTree.squared_amplitude_le_weight _ hA hg hcrit u) (pow_nonneg (Nat.cast_nonneg _) 3)
    _ = moment 3 (p.decoratedProgenyPolynomial (geometricCost γ L) (S+1)) := by
      rw [←BoundedTree.sum_massMonomial, moment_sum]
      exact Finset.sum_congr rfl fun u _ => (moment_monomial 3 u.cost _).symm
    _ ≤ _ := third_tree p hm hv hg hu L (S+1)

private theorem third_moment_of_tail {D : ℕ} (p : OffspringLaw D) {A : ℝ} (hA : 0≤ A)
    (bound : ∀t : ℕ,t< D → (∑j∈Finset.univ.filter (fun u : Fin (D+1) => t< u.val),p.mass j) ≤ A/((t:ℝ)+1)^3) :
    thirdOffspringMoment p≤3*A*(1+Real.log D) := by
  classical
  let h (t : ℕ) : ℝ := ((t:ℝ)+1)^3-(t:ℝ)^3
  let tail (t : ℕ) := ∑j∈Finset.univ.filter (fun u : Fin (D+1) => t< u.val),p.mass j
  have sumh (n : ℕ) : ∑t∈Finset.range n,h t=(n:ℝ)^3 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih];dsimp [h];push_cast;ring
  have split (j : Fin (D+1)) : p.mass j*(j.val:ℝ)^3=∑t∈Finset.range D,if t< j.val then p.mass j*h t else 0 := by
    rw [←Finset.sum_filter,show (Finset.range D).filter (fun t => t< j.val)=Finset.range j.val by
      ext t;simp only [Finset.mem_filter,Finset.mem_range]; omega,←Finset.mul_sum,sumh]
  have all : thirdOffspringMoment p=∑t∈Finset.range D,h t*tail t := by
    simp only [thirdOffspringMoment,split]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [tail,Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl;intro j _
    split_ifs <;> ring
  have each (t : ℕ) (ht : t∈Finset.range D) : h t*tail t≤(3*A)*(((t:ℝ)+1)⁻¹) := by
    have pos : 0<(t:ℝ)+1 := by positivity
    have h0 : 0≤ h t := by dsimp [h];nlinarith only [Nat.cast_nonneg (α:=ℝ) t,sq_nonneg (t:ℝ)]
    have hi : h t≤3*((t:ℝ)+1)^2 := by dsimp [h];nlinarith only [Nat.cast_nonneg (α:=ℝ) t]
    have b := bound t (Finset.mem_range.mp ht)
    apply (mul_le_mul_of_nonneg_left b h0).trans
    calc _ ≤ (3*((t:ℝ)+1)^2)*(A/((t:ℝ)+1)^3) := mul_le_mul_of_nonneg_right hi (by positivity)
         _ = _ := by field_simp <;> ring
  rw [all]
  apply (Finset.sum_le_sum each).trans
  rw [←Finset.mul_sum]
  have eq : (∑t∈Finset.range D,((t:ℝ)+1)⁻¹)=(harmonic D:ℝ) := by simp [harmonic,Rat.cast_sum]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) (by positivity)

private theorem third_from_linear_tail {D K : ℕ} (p : OffspringLaw D) (hD : D≤12*K+2)
    (h : ∀T,1≤ T → 10000*(T+1)≤ K → (∑j∈Finset.univ.filter (fun i : Fin (D+1) => T< i.val),p.mass j)≤1025/((T:ℝ)+1)^3) :
    thirdOffspringMoment p≤(3*1025*(800000:ℝ)^3)*(1+Real.log D) := by
  let A : ℝ := 1025*(800000:ℝ)^3
  have hi := third_moment_of_tail p (by dsimp [A];positivity : 0≤ A)
  have full (t : ℕ) (ht : t< D) : (∑j∈Finset.univ.filter (fun i : Fin (D+1) => t< i.val),p.mass j)≤ A/((t:ℝ)+1)^3 := by
    by_cases small : t+1<800000
    · apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => p.nonneg j)).trans
      rw [p.total,le_div_iff₀ (by positivity : 0<((t:ℝ)+1)^3),one_mul]
      have th : (t:ℝ)+1≤800000 := by exact_mod_cast small.le
      exact (pow_le_pow_left₀ (by positivity : 0≤(t:ℝ)+1) th 3).trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤1025))
    let T := (t+1)/400000-1
    have t1 : 1≤ T := by dsimp [T];omega
    have tk : 10000*(T+1)≤ K := by dsimp [T];omega
    have lt : T≤ t := by dsimp [T];omega
    have factor : t+1≤800000*(T+1) := by dsimp [T];omega
    have smaller : Finset.univ.filter (fun i : Fin (D+1) => t< i.val)⊆Finset.univ.filter (fun i : Fin (D+1) => T< i.val) :=
      by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.trans_lt (Finset.mem_filter.mp hj).2⟩
    apply ((Finset.sum_le_sum_of_subset_of_nonneg smaller (fun j _ _ => p.nonneg j)).trans (h T t1 tk)).trans
    rw [div_le_div_iff₀ (by positivity : 0<((T:ℝ)+1)^3) (by positivity : 0<((t:ℝ)+1)^3)]
    have ratio : (t:ℝ)+1≤800000*((T:ℝ)+1) := by exact_mod_cast factor
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio 3) (by norm_num : (0:ℝ)≤1025)).trans_eq
    dsimp [A];ring
  exact (hi full).trans_eq (by dsimp [A];ring)

end EllipsoidFitting.Roadmap.RetainedCost
