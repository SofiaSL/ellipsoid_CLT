import roadmap.ellipsoid_clt_goe_envelope

/-!
# Quantitative finite-dimensional GOE moment estimates

The integration-by-parts recursion for products of normalized traces
has an error bounded by an exponential envelope times the total degree
divided by dimension. The range includes logarithmically growing degrees.
-/

noncomputable section
open Matrix MvPolynomial Finset
namespace EllipsoidFitting.CriticalCLT
open Graph.OriginalEstimatesProof
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment Graph.GaussianQuadratic TighterWindow
namespace GOE
open private GOE.J GOE.J_mul GOE.J_T GOE.expect_succ GOE.M_append
  GOE.reference_cons GOE.weight GOE.weight_cons GOE.weight_append
  from roadmap.ellipsoid_clt_goe_moments

variable {d N R : ℕ}

/-! ## Joining a pair of traces -/

private theorem join_le
    (hN : R ≤ N)
    (ih : ∀ L : List ℕ, GOE.weight L < R → |expect d (M d L)| ≤ 2*productBound L)
    (n : ℕ) (L K : List ℕ) (hw : GOE.weight L + GOE.weight K + n + 2 ≤ R) :
    |expect d (GOE.J n (M d L) * M d K)| ≤
      (d:ℝ)⁻¹^2 * ((N:ℝ)^4/8) * L.sum * (envelope (n+1)*productBound L*productBound K) := by
  induction L generalizing K with
  | nil =>
    simp [M,GOE.J]
  | cons b L hi =>
    rw [GOE.weight_cons] at hw
    have hi' := hi (b :: K) (by rw [GOE.weight_cons];omega)
    have hu := ih ((n+(b-1)) :: (L++K)) (by rw [GOE.weight_cons,GOE.weight_append]; omega)
    have hj := envelope_join (N := N) (show n+2 ≤ N by omega) (show b+1 ≤ N by omega)
    have h1 : |expect d (GOE.J n (M d (b::L)) * M d K)| ≤
        (d:ℝ)⁻¹^2 * (2*b) * (2*envelope (n+(b-1))*productBound L*productBound K) +
          |expect d (GOE.J n (M d L) * M d (b::K))| := by
      simp only [M_cons,GOE.J_mul,GOE.J_T,add_mul,map_add,mul_assoc,expect_C_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [M_cons,GOE.M_append,productBound_cons,productBound_append] at hu
      simp only [abs_mul,abs_of_nonneg (sq_nonneg (d:ℝ)⁻¹),abs_of_pos (by norm_num : (0:ℝ)<2),
        Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        hu (Nat.cast_nonneg b)) (by norm_num)) (by positivity)
    have hs := mul_le_mul_of_nonneg_right hj
      (show 0 ≤ (d:ℝ)⁻¹^2 * (2*b)*2*productBound L*productBound K by
        have := productBound_pos L
        have := productBound_pos K
        positivity)
    simp only [List.sum_cons,Nat.cast_add,productBound_cons] at hi' ⊢
    linarith only [hi',h1,hs]

private theorem join_bound (hd : 0 < d) (hr : 1 ≤ N) (hlarge : (N:ℝ)^5 ≤ d)
    (hN : R ≤ N)
    (ih : ∀ L : List ℕ, GOE.weight L < R → |expect d (M d L)| ≤ 2*productBound L)
    (n : ℕ) (L : List ℕ) (hw : GOE.weight L+n+2 = R) :
    |expect d (GOE.J n (M d L))| ≤
      ((N:ℝ)/d)/8 * (envelope (n+1)*productBound L) := by
  have h := join_le hN ih n L [] (by simp only [GOE.weight,List.sum_nil,List.length_nil] at hw ⊢; omega)
  simp only [M,List.map_nil,List.prod_nil,mul_one,productBound] at h
  have hL : (L.sum:ℝ) ≤ N := by unfold GOE.weight at hw; exact_mod_cast (show L.sum ≤ N by omega)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (envelope_pos _).le (productBound_pos L).le))
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hr
  have hh := (pow_le_pow_right₀ hN' (show 4 ≤ (5:ℕ) by decide)).trans hlarge
  field_simp
  nlinarith [mul_le_mul hh hL (Nat.cast_nonneg L.sum) hD.le]

/-! ## Cutting a trace -/

private theorem cut_le {ε : ℝ} (he : 0 ≤ ε)
    (ih : ∀ L : List ℕ, GOE.weight L < R →
      |expect d (M d L) - reference L| ≤ ε * productBound L)
    (n : ℕ) (L : List ℕ) (hw : GOE.weight L+n+2 = R) :
    |(∑ k ∈ range n, expect d (T d k * (T d (n-1-k) * M d L))) -
      reference ((n+1) :: L)| ≤ ε/16 * (envelope (n+1)*productBound L) := by
  rw [GOE.reference_cons,semicircle_recursion,sum_mul,← sum_sub_distrib]
  have h (k) (hk : k ∈ range n) :
      |expect d (T d k * (T d (n-1-k) * M d L)) -
        unitSemicircleMoment k * unitSemicircleMoment (n-1-k) * reference L| ≤
        ε * ((envelope k * envelope (n-1-k)) * productBound L) := by
    have := mem_range.mp hk
    have hh := ih (k :: (n-1-k) :: L) (by rw [GOE.weight_cons,GOE.weight_cons]; omega)
    simpa only [M_cons,GOE.reference_cons,productBound_cons,mul_assoc] using hh
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (envelope_convolution n) (productBound_pos _).le) he).trans_eq (by ring)

private theorem loop_le (hd : 0 < d) (hN : R ≤ N)
    (ih : ∀ L : List ℕ, GOE.weight L < R → |expect d (M d L)| ≤ 2*productBound L)
    (n : ℕ) (L : List ℕ) (hw : GOE.weight L+n+2 = R) :
    |∑ _k ∈ range n, (d:ℝ)⁻¹ * expect d (T d (n-1) * M d L)| ≤
      ((N:ℝ)/d)/4 * (envelope (n+1)*productBound L) := by
  have h := ih ((n-1)::L) (by rw [GOE.weight_cons]; omega)
  rw [M_cons,productBound_cons] at h
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have hw' : 8*envelope (n-1) ≤ envelope (n+1) :=
    (mul_le_mul_of_nonneg_left (envelope_mono (Nat.sub_le n 1)) (by norm_num)).trans
      (envelope_succ n)
  have hl := productBound_pos L
  have hx : |expect d (T d (n-1) * M d L)| ≤ envelope (n+1)*productBound L/4 := by
    linarith only [h,mul_le_mul_of_nonneg_right hw' hl.le]
  rw [sum_const,card_range,nsmul_eq_mul,abs_mul,abs_mul,Nat.abs_cast,
    abs_of_pos (by positivity : 0 < (d:ℝ)⁻¹)]
  exact (mul_le_mul hn (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    (by positivity)).trans_eq (by ring)

/-! ## Uniform comparison at growing degrees -/

private theorem bound_of_error (hd : 0 < d) (hN : 1 ≤ N) (hl : (N:ℝ)^5 ≤ d)
    (L : List ℕ) (h : |expect d (M d L)-reference L| ≤ (N:ℝ)/d * productBound L) :
    |expect d (M d L)| ≤ 2*productBound L := by
  have hx : (N:ℝ) ≤ d :=
    (show (N:ℝ) ≤ N^5 by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hN : 1 ≤ (N:ℝ)) (show 1 ≤ (5:ℕ) by decide)).trans hl
  have hy := (div_le_one (by exact_mod_cast hd : (0:ℝ) < d)).mpr hx
  have ht := ((abs_sub_abs_le_abs_sub _ _).trans h).trans
    (mul_le_of_le_one_left (productBound_pos L).le hy)
  linarith only [ht,reference_bound L]

private theorem product_rate_aux (hd : 0 < d) (hN : 1 ≤ N) (hl : (N:ℝ)^5 ≤ d)
    (L : List ℕ) (hw : GOE.weight L ≤ N) :
    |expect d (M d L)-reference L| ≤ (N:ℝ)/d * productBound L := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hR : 0 ≤ (N:ℝ)/d := by positivity
  generalize he : GOE.weight L = R
  rw [he] at hw
  induction R using Nat.strong_induction_on generalizing L with
  | ind R ih =>
    cases L with
    | nil =>
      have h0 : expect d 1 = 1 := by
        change (∫ z, eval z (1 : Poly d) ∂stdGaussianOn
          (Idx d)) = 1
        simp [stdGaussianOn]
      simp only [M,reference,List.map_nil,List.prod_nil,h0,sub_self,abs_zero]
      exact mul_nonneg hR (productBound_pos _).le
    | cons m L =>
      rw [GOE.weight_cons] at he
      cases m with
      | zero =>
        have h0 : unitSemicircleMoment 0 = 1 := by
          simpa only [Nat.mul_zero,catalan_zero,Nat.cast_one] using unitSemicircleMoment_even 0
        rw [M_cons,T_zero hd,one_mul,GOE.reference_cons,h0,one_mul,productBound_cons,
          envelope_zero,one_mul]
        exact ih _ (by omega) _ (by omega) rfl
      | succ n =>
        have hE (J : List ℕ) (hj : GOE.weight J < R) :
            |expect d (M d J)-reference J| ≤ (N:ℝ)/d * productBound J :=
          ih _ hj J (by omega) rfl
        have hB (J : List ℕ) (hj : GOE.weight J < R) :=
          bound_of_error hd hN hl J (hE J hj)
        have he' : GOE.weight L + n + 2 = R := by omega
        have h1 := cut_le hR hE n L he'
        have h2 := loop_le hd hw hB n L he'
        have h3 := join_bound hd hN hl hw hB n L he'
        rw [M_cons,GOE.expect_succ,sum_add_distrib,productBound_cons]
        obtain ⟨ha,hb⟩ := abs_le.mp h1
        obtain ⟨hc,hd'⟩ := abs_le.mp h2
        obtain ⟨he₁,he₂⟩ := abs_le.mp h3
        rw [abs_le]
        constructor <;> linarith only [ha,hb,hc,hd',he₁,he₂]

/-- A uniform quantitative estimate on arbitrary products of traces.
Paper: Successive sections, Section 2, scalar estimate in (4). -/
theorem product_rate (hd : 0 < d) (hN : 1 ≤ N) (hl : (N:ℝ)^5 ≤ d)
    (L : List ℕ) (hw : L.sum + L.length ≤ N) :
    |expect d (M d L)-reference L| ≤ (N:ℝ)/d * productBound L :=
  product_rate_aux hd hN hl L hw

theorem moment_rate (hd : 0 < d) (n : ℕ) (hl : ((n:ℝ)+1)^5 ≤ d) :
    |expect d (T d n)-unitSemicircleMoment n| ≤ ((n:ℝ)+1)/d * 32^n := by
  have h := product_rate (N := n+1) hd (by omega) (by simpa) [n] (by simp)
  simp only [M,reference,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    productBound,Nat.cast_add,Nat.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (envelope_upper _) (by positivity))

end GOE
end EllipsoidFitting.CriticalCLT
