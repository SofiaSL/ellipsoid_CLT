import Ellipsoid.CLT.support_rounding

/-!
# Two meshes for the uniform support estimate
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
variable {m d : ℕ}

def unitScale (d : ℕ) := (d:ℝ)/lastBlockSize d
def fine (d : ℕ) := 1/(d:ℝ)^6
def mesh (d : ℕ) := unitScale d ^ 2 / √(lastBlockSize d)
def cutoff (d : ℕ) := ⌈log (d:ℝ) ^ 2500/8⌉₊
abbrev labels (d : ℕ) := bins (mesh d) (cutoff d)

private lemma count_bin {p : ℝ} (hp : 2 ≤ p) :
    ((2*⌈p^2500/8⌉₊ + 2:ℕ):ℝ) ≤ p^2500 := by
  have h : p^3 ≤ p^2500 := pow_le_pow_right₀ (by linarith) (by decide)
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp 3
  have aux {x : ℝ} (hx : 8 ≤ x) : ((2*⌈x/8⌉₊ + 2:ℕ):ℝ) ≤ x := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x/8)
    push_cast
    linarith
  exact aux (by linarith)

theorem labels_card (hp : 2 ≤ log d) : (Fintype.card (labels d) : ℝ) ≤ log d ^ 2500 := by
  exact (Nat.cast_le.mpr (bins_card _ _)).trans (count_bin hp)

private lemma mesh_scalar {D r p X : ℝ} (hd : 1 ≤ D) (hr : 0 < r)
    (hp : 0 ≤ p) (hu : r ≤ D*p^1000) (hx : p^2500/8 ≤ X) :
    (1/8)/√D ≤ X * ((D/r)^2/√r) := by
  have hd' : 0 < D := by linarith
  have h : √r ≤ √D * p^500 := by
    rw [← Real.sqrt_sq (pow_nonneg hp 500),← Real.sqrt_mul hd'.le,
      ← pow_mul]
    exact sqrt_le_sqrt hu
  have hs : r^2 ≤ D^2*p^2000 := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hr.le hu 2
  have he : r^2*√r ≤ D^2*√D*p^2500 := by
    apply (mul_le_mul hs h (sqrt_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ D^2*√D)]

theorem mesh_size (hd : 1 ≤ d) (hr : 0 < lastBlockSize d) :
    (1/8)/√d ≤ cutoff d * mesh d := by
  apply mesh_scalar (by exact_mod_cast hd) (by exact_mod_cast hr)
    (Real.log_natCast_nonneg _) _ (Nat.le_ceil _)
  exact Nat.floor_le (by positivity)

private lemma rate_scalar {D r : ℝ} (hd2 : 2 ≤ D) (hr : 0 < r)
    (hu : r ≤ D^2) :
    1/D^6 ≤ (D/r)^2/√r ∧ 2*√r ≤ D^4 ∧ 1/D ≤ D/r := by
  have hd : 1 ≤ D := by linarith
  have hd' : 0 < D := by linarith
  have hs : √r ≤ D := Real.sqrt_le_iff.mpr ⟨hd'.le,hu⟩
  have hl : 1/D ≤ D/r := by field_simp; exact hu
  refine ⟨?_,?_,hl⟩
  · apply le_trans _ (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hl 2)
      (by positivity) hs)
    field_simp
    exact one_le_pow₀ hd
  · have h := pow_le_pow_right₀ hd (by decide : 2 ≤ 4)
    nlinarith

structure Rounded (s : Finset (Fin m)) (d : ℕ) (a : ℝ) (x w z : Fin m → ℝ) (b : Fin m → labels d) : Prop where
  pair : (w,z) ∈ weightPairs s d (fine d) (d^10)
  cost : ∑ i, |z i| ≤ heavy (a/√d) x
  close : ∀ i, |(w+z) i - (-x) i| ≤ fine d
  vanish : ∀ i ∉ s, binMean b w i = 0
  small : ∀ i, |√d * binMean b w i| ≤ a
  error : gap (-(light (a/√d) x)) (binMean b w) ≤ (3 * unitScale d ^ 2)^2

private theorem split_round {s : Finset (Fin m)} {x : Fin m → ℝ} {t u : ℝ} {N : ℕ}
    (ht : 0 < t) (hu : 0 ≤ u) (hs : ∀ i ∉ s, x i = 0) (hx : ∀ i, |x i| ≤ N*t) :
    ∃ w z : Fin m → ℝ, w ∈ gridPoints s (grid t N) ∧ z ∈ gridPoints s (grid t N) ∧
      (∀ i, w i = 0 ∨ z i = 0) ∧ (∀ i, |w i| ≤ u) ∧ (∑ i, |z i| ≤ heavy u x) ∧
      (∀ i, |(w+z) i - (-x) i| ≤ t) ∧ (∀ i, |w i - (-light u x) i| ≤ t) := by
  choose y hy hh using fun i => grid_round ht (show |-x i| ≤ N*t by rw [abs_neg]; exact hx i)
  let w := fun i => if u < |x i| then (0:ℝ) else y i
  let z := fun i => if u < |x i| then y i else (0:ℝ)
  have hz (i) (hi : i ∉ s) : y i = 0 := by simpa [hs i hi] using (hh i).2
  refine ⟨w,z,mem_gridPoints.mpr ⟨?_,?_⟩,mem_gridPoints.mpr ⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i _
    unfold w; split
    · exact zero_grid _ _
    · exact hy i
  · intro i hi; simp [w,hz i hi]
  · intro i _
    unfold z; split
    · exact hy i
    · exact zero_grid _ _
  · intro i hi; simp [z,hz i hi]
  · intro i; unfold w z; split <;> simp
  · intro i
    unfold w; split
    · simpa using hu
    · have h := (hh i).2; rw [abs_neg] at h; linarith
  · rw [heavy,sum_filter]
    refine sum_le_sum fun i _ => ?_
    unfold z; split
    · simpa only [abs_neg] using (hh i).2
    · simp
  · intro i
    have h := (hh i).1
    simp only [w,z,Pi.add_apply,Pi.neg_apply]
    split <;> simpa [abs_sub_comm] using h
  · intro i
    simp only [w,light,Pi.neg_apply]
    split
    · simp [ht.le]
    · exact (abs_sub_comm _ _).le.trans (hh i).1

theorem rounding {s : Finset (Fin m)} {x : Fin m → ℝ} {a : ℝ} (hd : 2 ≤ d)
    (hr : 0 < lastBlockSize d) (hs : s.card = lastBlockSize d) (hm : m ≤ d^2)
    (ha : 0 < a) (ha' : 8*a ≤ 1) (hx : ∀ i ∉ s, x i = 0)
    (hx' : (∑ i, |x i|) / √(lastBlockSize d) ≤ 2) :
    ∃ w z b, Rounded s d a x w z b := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (0:ℝ) < lastBlockSize d := by exact_mod_cast hr
  have hsm : lastBlockSize d ≤ d^2 := hs ▸ (card_le_univ s).trans (by simpa using hm)
  obtain ⟨hf,hu,_⟩ := rate_scalar hd' hr' (by exact_mod_cast hsm)
  have hpos : 0 < fine d := by unfold fine; positivity
  have he (i) : |x i| ≤ ((d^10:ℕ):ℝ)*fine d := by
    apply (single_le_sum (s:=univ) (fun j _ => abs_nonneg (x j)) (mem_univ i)).trans
    apply ((div_le_iff₀ (by positivity)).mp hx').trans
    apply hu.trans
    unfold fine; push_cast
    exact le_of_eq (by field_simp)
  obtain ⟨w,z,hw,hz,hdis,hflat,hcost,hclose,hlight⟩ :=
    split_round hpos (by positivity : 0 ≤ a/√d) hx he
  have hmesh : 0 < mesh d := hpos.trans_le hf
  have hsize : a/√d ≤ cutoff d * mesh d :=
    (div_le_div_of_nonneg_right (by linarith : a ≤ 1/8) (by positivity)).trans
      (mesh_size (by omega) hr)
  obtain ⟨b,h0,hsmall,hgap⟩ := coarse hmesh hsize hflat
  have hvan i hi := h0 i ((mem_gridPoints.mp hw).2 i hi)
  refine ⟨w,z,b,mem_filter.mpr ⟨mem_product.mpr ⟨hw,hz⟩,hdis,?_⟩,hcost,hclose,hvan,?_,?_⟩
  · exact fun i => (hflat i).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · intro i
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hsmall i)
  · have hs' (i) (hi : i ∉ s) : (-light (a/√d) x) i = 0 := by simp [light,hx i hi]
    apply (sparse_gap hs' hvan (t := 3*mesh d) ?_).trans
    · rw [hs,mesh]
      apply le_of_eq
      field_simp
    intro i
    apply (abs_sub_le _ (w i) _).trans
    have hf' : fine d ≤ mesh d := hf
    linarith only [hgap i,hlight i,hf']

/-! ## Returning from the fine grid on the same design event -/

/-- Sum the design bound on an orthonormal basis to control the total row energy. -/
private theorem design_energy {s : Finset (Fin m)} {v : Fin m → Fin d → ℝ}
    (hv : designGood s v) : ∑ i ∈ s, radiusSq (v i) ≤ d * (25 * (s.card:ℝ)) := by
  have h (j : Fin d) : ∑ i ∈ s, (v i j)^2 ≤ 25 * (s.card:ℝ) := by
    simpa [dotProduct_single] using hv (Pi.single j 1)
  unfold radiusSq
  rw [sum_comm]
  exact (sum_le_sum (fun j _ => h j)).trans_eq (by simp)

private lemma fine_scalar {D r : ℝ} (hd : 4 ≤ D) (hr : r ≤ D^2) :
    1/D^6 * (D*(25*r) + r*√D) ≤ 1 := by
  have h0 : 0 < D := by linarith
  have hs : √D ≤ D := sqrt_le_iff.mpr ⟨h0.le,by nlinarith⟩
  have h : D*(25*r) + r*√D ≤ 26*D^3 := by
    apply (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 25)) h0.le)
      (mul_le_mul hr hs (sqrt_nonneg _) (sq_nonneg _))).trans_eq
    ring
  have h3 : 26 ≤ D^3 := by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hd 3]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ D^3)]

/-- The design event already used for concentration pays for the fine mesh too. -/
theorem support_fine (hd : 4 ≤ d) (hm : m ≤ d^2) {T : Set (MatE d)}
    (hT : ∀ x ∈ T, ‖x‖ ≤ 1) (hz : 0 ∈ T) {v : Fin m → Fin d → ℝ}
    {s : Finset (Fin m)} (hv : designGood s v) {x y : Fin m → ℝ}
    (hs : ∀ i ∉ s, x i = y i) (he : ∀ i, |x i - y i| ≤ fine d) :
    support T (sampleMatrix x (1-4/(d:ℝ)) v) ≤
      support T (sampleMatrix y (1-4/(d:ℝ)) v) + 1 := by
  let c := 1-4/(d:ℝ)
  have h : sampleMatrix x c v = sampleMatrix y c v + sampleMatrix (x-y) c v := by
    simpa using sample_linear y (x-y) c 1 1 v
  change support T (sampleMatrix x c v) ≤ _
  rw [h]
  refine (support_add hT hz _ _).trans (add_le_add le_rfl ((support_bounds hT hz _).2.trans ?_))
  refine (raw_norm (x-y) c v).trans ?_
  rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [hs i hi])]
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd')
  have hu : ‖ofMat (c • (1 : Mat d))‖ ≤ √d := by
    rw [norm_scalar,abs_of_nonneg hc,identity_norm]
    exact mul_le_of_le_one_left (sqrt_nonneg _) (sub_le_self _ (by positivity))
  have hr : s.card ≤ d^2 := (card_le_univ s).trans (by simpa using hm)
  calc
    _ ≤ ∑ i ∈ s, fine d * (radiusSq (v i) + √d) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul ((div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by norm_num))).trans (he i))
        (add_le_add le_rfl hu) (by unfold radiusSq; positivity) (by unfold fine; positivity)
    _ ≤ 1 := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (add_le_add (design_energy hv) le_rfl)
        (by unfold fine; positivity)).trans (fine_scalar hd' (by exact_mod_cast hr))

end EllipsoidFitting.CriticalCLT.Spectral
