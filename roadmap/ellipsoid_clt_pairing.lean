import roadmap.ellipsoid_clt_residual_sample

/-!
# Removing large coefficients in the final pairing

Keep the original coefficients below a fixed cutoff. Separate the cost
of the discarded coefficients on the small exceptional set from the cost
on its complement, where the weights have a bounded Euclidean norm.
-/

noncomputable section
open Real Finset Matrix
namespace EllipsoidFitting.CriticalCLT.SupportAlignment

variable {m : ℕ}

def length (w : Fin m → ℝ) := √(∑ i, w i^2)
def direction (w : Fin m → ℝ) (i : Fin m) := w i / length w
def light (a : ℝ) (w : Fin m → ℝ) (i : Fin m) := if a < |w i| then 0 else w i
def heavy (a : ℝ) (w : Fin m → ℝ) := ∑ i with a < |w i|, |w i|

lemma length_nonneg (w : Fin m → ℝ) : 0 ≤ length w := Real.sqrt_nonneg _
lemma length_sq (w : Fin m → ℝ) : length w^2 = ∑ i, w i^2 := Real.sq_sqrt (by positivity)

lemma normed (w : Fin m → ℝ) (hw : 0 < length w) : ∑ i, direction w i ^ 2 = 1 := by
  simp_rw [direction,div_pow]
  rw [← Finset.sum_div,← length_sq,div_self (by positivity)]

private lemma light_lower (s : Finset (Fin m)) (w : Fin m → ℝ)
    (hs : ∀ i ∉ s, w i = 0) (a : ℝ) :
    (∑ i, |w i|) - heavy a w ≤ √s.card * length (light a w) := by
  have he : (∑ i, |w i|) - heavy a w = ∑ i, |light a w i| := by
    rw [heavy,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold light
    split <;> simp
  rw [he, ← sum_subset (subset_univ s) (fun i _ hi => by simp [light,hs i hi])]
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun i => |light a w i|)
  simp only [one_mul,sq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _))) (sqrt_nonneg _))

theorem light_length {s : Finset (Fin m)} {w : Fin m → ℝ} {a : ℝ}
    (hs : ∀ i ∉ s, w i = 0) (hr : 0 < s.card)
    (hm : 1/2 ≤ (∑ i, |w i|)/√s.card) (ht : heavy a w/√s.card ≤ 1/4) :
    1/4 ≤ length (light a w) := by
  have hp : 0 < √s.card := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [light_lower s w hs a, (le_div_iff₀ hp).mp hm, (div_le_iff₀ hp).mp ht]

theorem light_flat {w : Fin m → ℝ} {a D : ℝ} (hd : 0 < D) (ha : 0 < a)
    (hl : 1/4 ≤ length (light (a / √D) w)) (i : Fin m) :
    |√D * direction (light (a / √D) w) i| ≤ 2*(2*a) := by
  let u := light (a/√D) w
  have hu : |u i| ≤ a/√D := by
    unfold u light
    split
    · rw [abs_zero]; positivity
    · linarith
  have hp : 0 < length u := by unfold u; linarith
  change |√D * (u i / length u)| ≤ _
  rw [abs_mul,abs_div,abs_of_pos hp,abs_of_pos (by positivity : 0 < √D),
    ← mul_div_assoc,div_le_iff₀ hp]
  have hw := (le_div_iff₀ (by positivity : 0 < √D)).mp hu
  unfold u at *
  nlinarith [mul_le_mul_of_nonneg_left hl ha.le]

private lemma discarded_point {a p q z w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hz : |z| ≤ 3*p) (T : Prop) [Decidable T] :
    |z * w - z * (if a < |w| then 0 else w)| ≤
      3*p * (if T then |w| else 0) + 3*q * (if a < |w| then |w| else 0) +
        (if T then 0 else |w|) * √(excess q z) := by
  have hn : 0 ≤ excess q z := by unfold excess; split <;> positivity
  by_cases hw : a < |w|
  · rw [ite_eq_left hw, ite_eq_left hw, mul_zero, sub_zero, abs_mul]
    by_cases ht : T
    · simp only [ite_eq_left ht,zero_mul,add_zero]
      exact (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    simp only [ite_eq_right ht, mul_zero, zero_add]
    by_cases h : 3*q ≤ |z|
    · rw [excess,ite_eq_left h,sqrt_sq_eq_abs,mul_comm |w|]
      exact le_add_of_nonneg_left (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right hw,ite_eq_right hw,sub_self,abs_zero]
    split <;> positivity

private lemma mixed_sum {q C B : ℝ} (w z : Fin m → ℝ) (T : Finset (Fin m))
    (hc : 0 ≤ C) (hw : ∑ i ∈ Tᶜ, w i^2 ≤ C^2) (hz : ∑ i, excess q (z i) ≤ B) :
    (∑ i, (if i ∈ T then 0 else |w i|) * √(excess q (z i))) ≤ C * √B := by
  have hn (i) : 0 ≤ excess q (z i) := by unfold excess; split <;> positivity
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  have he : ∑ i, (if i ∈ T then 0 else |w i|)^2 = ∑ i ∈ Tᶜ, w i^2 := by
    rw [← show univ.filter (fun i => i ∈ Tᶜ) = Tᶜ by ext; simp, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [he, fun i => sq_sqrt (hn i)]
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨hc,hw⟩) (Real.sqrt_le_sqrt hz)
    (sqrt_nonneg _) hc

/-- Large entries incur a uniform charge depending only on the weight constraints.
Paper: Completing a narrow pilot cone, Section 5, discarded terms in (10). -/
theorem discarded_pairing {p q L C B a : ℝ} (w z : Fin m → ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hw : ∃ T : Finset (Fin m), (∑ i ∈ T, |w i|) ≤ L ∧ (∑ i ∈ Tᶜ, (w i)^2) ≤ C^2)
    (hm : ∀ i, |z i| ≤ 3*p) (hz : ∑ i, excess q (z i) ≤ B) :
    |z ⬝ᵥ w - z ⬝ᵥ light a w| ≤ 3*p*L + 3*q*heavy a w + C*√B := by
  obtain ⟨T,hT,hT'⟩ := hw
  rw [dotProduct,dotProduct,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => discarded_point (w := w i) (a := a) hp hq (hm i) (i ∈ T))).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,← sum_filter,
    show univ.filter (fun i => i ∈ T) = T by ext; simp]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hT (by positivity))
    (le_refl _)) (mixed_sum w z T hc hT' hz)

theorem length_near {r L : ℝ} (z : Fin m → ℝ) (hr : 0 < r) (hl : 2 ≤ L)
    (hz : |(∑ i, z i^2) - r| ≤ r/L^2) :
    |length z - √r| ≤ √r/L^2 ∧ √r/2 ≤ length z := by
  have h : 0 < L := by linarith
  have h₀ := length_nonneg z
  have h₁ : |length z - √r| ≤ √r/L^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √r)
    rw [div_mul_eq_mul_div,← sq, sq_sqrt hr.le]
    calc
      _ ≤ |length z - √r| * |length z + √r| := mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (by positivity)]; linarith) (abs_nonneg _)
      _ ≤ _ := by rw [← abs_mul, mul_comm, ← sq_sub_sq, length_sq, sq_sqrt hr.le]; exact hz
  have h₂ : √r / L^2 ≤ √r/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  exact ⟨h₁,by linarith [(abs_le.mp (h₁.trans h₂)).1]⟩

private lemma normed_dot (z w : Fin m → ℝ) (hz : 0 < length z) (hw : 0 < length w) :
    z ⬝ᵥ w = length z * length w * (direction z ⬝ᵥ direction w) ∧
      |direction z ⬝ᵥ direction w| ≤ 1 := by
  constructor
  · rw [dotProduct,dotProduct,mul_sum]
    exact sum_congr rfl fun i _ => by unfold direction; field_simp
  · rw [dotProduct]
    apply (abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul]
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |direction z i|)
      (fun i => |direction w i|)
    simpa only [sq_abs,normed z hz,normed w hw, Real.sqrt_one,one_mul] using h

theorem centered_pairing {r L B : ℝ} (w z : Fin m → ℝ) (a : ℝ)
    (hr : 0 < r) (hl : 2 ≤ L) (hw : 1/4 ≤ length (light a w))
    (hz : |(∑ i, z i^2) - r| ≤ r/L^2) (hb : |z ⬝ᵥ w - z ⬝ᵥ light a w| ≤ B) :
    z ⬝ᵥ w / (length (light a w)*√r) ≤ direction z ⬝ᵥ direction (light a w) +
      1/L^2 + B/(length (light a w)*√r) := by
  let u := light a w
  have hw' : 0 < length u := by unfold u; linarith
  obtain ⟨h1,h2⟩ := length_near z hr hl hz
  have hn := normed_dot z u (lt_of_lt_of_le (by positivity) h2) hw'
  have he : (length z - √r) * (direction z ⬝ᵥ direction u) ≤ √r/L^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn.2).trans h1
  have ht := (abs_le.mp hb).2
  change z ⬝ᵥ w - z ⬝ᵥ u ≤ B at ht
  rw [hn.1] at ht
  have hpos : 0 < length (light a w) * √r := mul_pos hw' (by positivity)
  rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
  change _ ≤ (direction z ⬝ᵥ direction u + 1/L^2)*(length u * √r) + B
  linear_combination ht + length u * he

theorem direction_bounds {z : Fin m → ℝ} {D L r a p : ℝ}
    (hd : 0 < D) (hl : 2 ≤ L) (hr : 0 < r) (he : r = L*D) (hp : 0 ≤ p)
    (ht : 8 ≤ √L) (ha : 3*p ≤ 2*a * √L)
    (h₂ : |(∑ i, z i^2) - r| ≤ r/L^2)
    (h₃ : |∑ i, z i^3| ≤ r / L) (h₄ : ∑ i, z i^4 ≤ (8^4+1)*r)
    (hm : ∀ i, |z i| ≤ 3*p) :
    ∑ i, direction z i^2 = 1 ∧ (∀ i, |√D * direction z i| ≤ 2*(2*a)) ∧
      |cubic (√D) (direction z)| ≤ D/r ∧
      fourth (√D) (direction z) ≤ (16*(8^4+1))*(D/r) := by
  have hl' : 0 < L := by linarith
  have hlz := (length_near z hr hl h₂).2
  have hz : 0 < length z := lt_of_lt_of_le (by positivity) hlz
  have hs : √r = √L * √D := by rw [he,sqrt_mul hl'.le]
  have hq : D/r = 1/L := by rw [he]; field_simp
  refine ⟨normed _ hz,?_,?_,?_⟩
  · intro i
    rw [direction, abs_mul, abs_div, abs_of_pos hz, abs_of_pos (by positivity : 0 < √D),
      ← mul_div_assoc,div_le_iff₀ hz]
    have ha' : 0 ≤ a := nonneg_of_mul_nonneg_left
      (by linarith only [hp,ha] : 0 ≤ a * √L) (by positivity)
    calc
      _ ≤ √D * (2*a*√L) := mul_le_mul_of_nonneg_left ((hm i).trans ha) (sqrt_nonneg _)
      _ = 2*(2*a) * (√r/2) := by rw [hs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlz (by positivity)
  · unfold cubic
    simp_rw [direction,div_pow,← Finset.mul_sum,← Finset.sum_div]
    rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < √D),
      abs_of_pos (by positivity : 0 < length z ^ 3),← mul_div_assoc,hq]
    calc
      _ ≤ √D*(r/L)/(√r/2)^3 := by gcongr
      _ = 8/(√L*L) := by
        rw [show (√r/2)^3 = r*√r/8 by rw [div_pow,pow_succ, sq_sqrt hr.le]; norm_num,hs]
        field_simp
      _ ≤ 1/L := by field_simp; exact ht
  · unfold fourth
    simp_rw [direction, div_pow,← Finset.mul_sum,← Finset.sum_div]
    rw [sq_sqrt hd.le, ← mul_div_assoc]
    calc
      _ ≤ D*((8^4+1)*r)/(√r/2)^4 := by gcongr
      _ = _ := by
        have h4 : (√r/2)^4 = r^2/16 := by
          rw [div_pow,show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt hr.le]
          norm_num
        rw [h4]
        field_simp

end EllipsoidFitting.CriticalCLT.SupportAlignment
