import tighter.gordon_escape_bilinear
import tighter.gordon_escape_tis

/-!
# Gordon's min-max inequality on compact subsets of spheres (coordinates)

For compact nonempty `U ⊆ S^{n₁-1}`, `V ⊆ S^{n₂-1}` (Euclidean unit spheres, written out) and a
standard Gaussian matrix `y` on `Fin n₁ × Fin n₂`,

  `E sup_{v ∈ V} ⟨g, v⟩ - E sup_{u ∈ U} ⟨h, u⟩ ≤ E inf_{u ∈ U} sup_{v ∈ V} uᵀ y v`
  (`gordon_bilinear_compact`),

obtained from `gordon_bilinear_finite` on finite `ε`-nets. The functional
`Phi U V y = inf_u sup_v uᵀ y v` is `1`-Lipschitz for the Euclidean norm (`euclidLip_Phi`).
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology

/-- The Euclidean unit sphere of `Fin n → ℝ`. -/
def unitSphere (n : ℕ) : Set (Fin n → ℝ) := {u | ∑ a, u a ^ 2 = 1}

/-- `sup_{v ∈ V} ⟨g, v⟩`. -/
noncomputable def supOn {n : ℕ} (V : Set (Fin n → ℝ)) (g : Fin n → ℝ) : ℝ :=
  sSup ((fun v => ∑ b, g b * v b) '' V)

/-- `inf_{u ∈ U} sup_{v ∈ V} uᵀ y v`. -/
noncomputable def Phi {n₁ n₂ : ℕ} (U : Set (Fin n₁ → ℝ)) (V : Set (Fin n₂ → ℝ))
    (y : Fin n₁ × Fin n₂ → ℝ) : ℝ :=
  sInf ((fun u => sSup ((fun v => bil y u v) '' V)) '' U)

/-! ### Elementary bounds -/

lemma abs_le_one_of_mem_unitSphere {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ unitSphere n) (a : Fin n) :
    |u a| ≤ 1 := by
  have h : u a ^ 2 ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (f := fun a => u a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact abs_le.2 (abs_le_of_sq_le_sq' (by simpa using h) zero_le_one)

lemma abs_sub_le_dist {n : ℕ} (u u' : Fin n → ℝ) (a : Fin n) : |u a - u' a| ≤ dist u u' := by
  rw [← Real.dist_eq]; exact dist_le_pi_dist u u' a

/-- `∑ |y p|`. -/
noncomputable def gordonL1 {κ : Type*} [Fintype κ] (y : κ → ℝ) : ℝ := ∑ p, |y p|

lemma gordonL1_nonneg {κ : Type*} [Fintype κ] (y : κ → ℝ) : 0 ≤ gordonL1 y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma integrable_gordonL1 {κ : Type*} [Fintype κ] : Integrable (gordonL1 (κ := κ)) (stdGaussianOn κ) :=
  integrable_finsetSum _ fun p _ => (integrable_coord_on p).abs

lemma abs_bil_le {n₁ n₂ : ℕ} (y : Fin n₁ × Fin n₂ → ℝ) {u : Fin n₁ → ℝ} {v : Fin n₂ → ℝ}
    (hu : u ∈ unitSphere n₁) (hv : v ∈ unitSphere n₂) : |bil y u v| ≤ gordonL1 y := by
  unfold bil gordonL1
  rw [Fintype.sum_prod_type]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [abs_mul, abs_mul]
  have h1 := abs_le_one_of_mem_unitSphere hu a
  have h2 := abs_le_one_of_mem_unitSphere hv b
  calc |u a| * |y (a, b)| * |v b| ≤ 1 * |y (a, b)| * 1 := by gcongr
    _ = |y (a, b)| := by ring

lemma abs_bil_sub_le {n₁ n₂ : ℕ} (y : Fin n₁ × Fin n₂ → ℝ) {u u' : Fin n₁ → ℝ}
    {v v' : Fin n₂ → ℝ} (hu' : u' ∈ unitSphere n₁) (hv : v ∈ unitSphere n₂) :
    |bil y u v - bil y u' v'| ≤ gordonL1 y * (dist u u' + dist v v') := by
  unfold bil gordonL1
  rw [Fintype.sum_prod_type, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have e : u a * y (a, b) * v b - u' a * y (a, b) * v' b =
      y (a, b) * ((u a - u' a) * v b + u' a * (v b - v' b)) := by ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := abs_le_one_of_mem_unitSphere hv b
  have h2 := abs_le_one_of_mem_unitSphere hu' a
  have h3 := abs_sub_le_dist u u' a
  have h4 := abs_sub_le_dist v v' b
  nlinarith [abs_nonneg (u a - u' a), abs_nonneg (v b - v' b), abs_nonneg (v b), abs_nonneg (u' a)]

/-! ### Perturbation of suprema and infima -/

section SupInf

variable {α : Type*} {S : Set α}

lemma bddAbove_image_of_abs_le {f : α → ℝ} {M : ℝ} (hb : ∀ x ∈ S, |f x| ≤ M) :
    BddAbove (f '' S) :=
  ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hb x hx)⟩

lemma bddBelow_image_of_abs_le {f : α → ℝ} {M : ℝ} (hb : ∀ x ∈ S, |f x| ≤ M) :
    BddBelow (f '' S) :=
  ⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact (neg_abs_le _).trans' (neg_le_neg (hb x hx))⟩

lemma sSup_image_le_add (hS : S.Nonempty) {f g : α → ℝ} {M δ : ℝ} (hb : ∀ x ∈ S, |g x| ≤ M)
    (h : ∀ x ∈ S, f x ≤ g x + δ) : sSup (f '' S) ≤ sSup (g '' S) + δ :=
  csSup_le (hS.image f) (by
    rintro _ ⟨x, hx, rfl⟩
    have := le_csSup (bddAbove_image_of_abs_le hb) ⟨x, hx, rfl⟩
    linarith [h x hx])

lemma sInf_image_le_add (hS : S.Nonempty) {f g : α → ℝ} {M δ : ℝ} (hb : ∀ x ∈ S, |f x| ≤ M)
    (h : ∀ x ∈ S, f x ≤ g x + δ) : sInf (f '' S) ≤ sInf (g '' S) + δ := by
  have : sInf (f '' S) - δ ≤ sInf (g '' S) := le_csInf (hS.image g) (by
    rintro _ ⟨x, hx, rfl⟩
    have := csInf_le (bddBelow_image_of_abs_le hb) ⟨x, hx, rfl⟩
    linarith [h x hx])
  linarith

lemma abs_sSup_image_le (hS : S.Nonempty) {f : α → ℝ} {M : ℝ} (hb : ∀ x ∈ S, |f x| ≤ M) :
    |sSup (f '' S)| ≤ M := by
  obtain ⟨x0, hx0⟩ := hS
  rw [abs_le]
  constructor
  · exact (neg_le_neg (hb x0 hx0)).trans ((neg_abs_le _).trans
      (le_csSup (bddAbove_image_of_abs_le hb) ⟨x0, hx0, rfl⟩))
  · exact csSup_le ⟨_, ⟨x0, hx0, rfl⟩⟩ (by
      rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hb x hx))

lemma abs_sInf_image_le (hS : S.Nonempty) {f : α → ℝ} {M : ℝ} (hb : ∀ x ∈ S, |f x| ≤ M) :
    |sInf (f '' S)| ≤ M := by
  obtain ⟨x0, hx0⟩ := hS
  rw [abs_le]
  constructor
  · exact le_csInf ⟨_, ⟨x0, hx0, rfl⟩⟩ (by
      rintro _ ⟨x, hx, rfl⟩; exact (neg_le_neg (hb x hx)).trans (neg_abs_le _))
  · exact (csInf_le (bddBelow_image_of_abs_le hb) ⟨x0, hx0, rfl⟩).trans
      ((le_abs_self _).trans (hb x0 hx0))

lemma sSup_image_mono {T : Set α} (hT : T.Nonempty) (hTS : T ⊆ S) {f : α → ℝ} {M : ℝ}
    (hb : ∀ x ∈ S, |f x| ≤ M) : sSup (f '' T) ≤ sSup (f '' S) :=
  csSup_le_csSup (bddAbove_image_of_abs_le hb) (hT.image f) (Set.image_mono hTS)

end SupInf

lemma abs_dot_le {n : ℕ} (g : Fin n → ℝ) {v : Fin n → ℝ} (hv : v ∈ unitSphere n) :
    |∑ b, g b * v b| ≤ gordonL1 g :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
    rw [abs_mul]
    calc |g b| * |v b| ≤ |g b| * 1 :=
          mul_le_mul_of_nonneg_left (abs_le_one_of_mem_unitSphere hv b) (abs_nonneg _)
      _ = |g b| := mul_one _)

lemma abs_dot_sub_le {n : ℕ} (g : Fin n → ℝ) (v v' : Fin n → ℝ) :
    |∑ b, g b * v b - ∑ b, g b * v' b| ≤ gordonL1 g * dist v v' := by
  rw [← Finset.sum_sub_distrib, gordonL1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_dist v v' b) (abs_nonneg _)

lemma gordonL1_le {κ : Type*} [Fintype κ] (y : κ → ℝ) : gordonL1 y ≤ Fintype.card κ * ‖y‖ := by
  unfold gordonL1
  calc ∑ p, |y p| ≤ ∑ _p : κ, ‖y‖ := Finset.sum_le_sum fun p _ => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y p
    _ = Fintype.card κ * ‖y‖ := by simp

lemma bil_sub {n₁ n₂ : ℕ} (y y' : Fin n₁ × Fin n₂ → ℝ) (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    bil y u v - bil y' u v = bil (y - y') u v := by
  unfold bil
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by simp only [Pi.sub_apply]; ring

section Compact

variable {n₁ n₂ : ℕ} {U : Set (Fin n₁ → ℝ)} {V : Set (Fin n₂ → ℝ)}

lemma abs_supOn_le (hV : V.Nonempty) (hVs : V ⊆ unitSphere n₂) (g : Fin n₂ → ℝ) :
    |supOn V g| ≤ gordonL1 g :=
  abs_sSup_image_le hV fun v hv => abs_dot_le g (hVs hv)

lemma abs_supOn_sub_le (hV : V.Nonempty) (hVs : V ⊆ unitSphere n₂) (g g' : Fin n₂ → ℝ) :
    |supOn V g - supOn V g'| ≤ gordonL1 (g - g') := by
  have key : ∀ g g' : Fin n₂ → ℝ, supOn V g ≤ supOn V g' + gordonL1 (g - g') := fun g g' =>
    sSup_image_le_add hV (fun v hv => abs_dot_le g' (hVs hv)) fun v hv => by
      have := abs_dot_le (g - g') (hVs hv)
      have e : ∑ b, (g - g') b * v b = ∑ b, g b * v b - ∑ b, g' b * v b := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by
          simp only [Pi.sub_apply]; ring
      rw [e] at this
      linarith [le_abs_self (∑ b, g b * v b - ∑ b, g' b * v b)]
  have h1 := key g g'
  have h2 := key g' g
  have e : gordonL1 (g' - g) = gordonL1 (g - g') := by
    unfold gordonL1; exact Finset.sum_congr rfl fun b _ => by simp only [Pi.sub_apply]; exact abs_sub_comm _ _
  rw [e] at h2
  rw [abs_le]; constructor <;> linarith

lemma continuous_supOn (hV : V.Nonempty) (hVs : V ⊆ unitSphere n₂) : Continuous (supOn V) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Fintype.card (Fin n₂), by positivity⟩)
    fun g g' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_supOn_sub_le hV hVs g g').trans (gordonL1_le _)

lemma integrable_supOn (hV : V.Nonempty) (hVs : V ⊆ unitSphere n₂) :
    Integrable (supOn V) (stdGaussianOn (Fin n₂)) :=
  integrable_gordonL1.mono' (continuous_supOn hV hVs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact abs_supOn_le hV hVs g)

lemma abs_Phi_le (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) (y : Fin n₁ × Fin n₂ → ℝ) : |Phi U V y| ≤ gordonL1 y :=
  abs_sInf_image_le hU fun u hu => abs_sSup_image_le hV fun v hv => abs_bil_le y (hUs hu) (hVs hv)

lemma Phi_le_add (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) (y y' : Fin n₁ × Fin n₂ → ℝ) :
    Phi U V y ≤ Phi U V y' + gordonL1 (y - y') := by
  refine sInf_image_le_add hU (M := gordonL1 y)
    (fun u hu => abs_sSup_image_le hV fun v hv => abs_bil_le y (hUs hu) (hVs hv)) fun u hu => ?_
  refine sSup_image_le_add hV (M := gordonL1 y')
    (fun v hv => abs_bil_le y' (hUs hu) (hVs hv)) fun v hv => ?_
  have := abs_bil_le (y - y') (hUs hu) (hVs hv)
  rw [← bil_sub] at this
  linarith [le_abs_self (bil y u v - bil y' u v)]

lemma continuous_Phi (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) : Continuous (Phi U V) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Fintype.card (Fin n₁ × Fin n₂), by positivity⟩)
    fun y y' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have h1 := Phi_le_add hU hV hUs hVs y y'
  have h2 := Phi_le_add hU hV hUs hVs y' y
  have e : gordonL1 (y' - y) = gordonL1 (y - y') := by
    unfold gordonL1; exact Finset.sum_congr rfl fun b _ => by simp only [Pi.sub_apply]; exact abs_sub_comm _ _
  rw [e] at h2
  refine (abs_le.2 ⟨by linarith, by linarith⟩).trans (gordonL1_le _)

lemma integrable_Phi (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) : Integrable (Phi U V) (stdGaussianOn (Fin n₁ × Fin n₂)) :=
  integrable_gordonL1.mono' (continuous_Phi hU hV hUs hVs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact abs_Phi_le hU hV hUs hVs y)

end Compact

lemma sup'_subtype {α : Type*} (t : Finset α) [Nonempty {x // x ∈ t}] (f : α → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : {x // x ∈ t} => f j.1) = sSup (f '' ↑t) := by
  rw [Finset.sup'_eq_csSup_image]
  congr 1
  ext x
  simp

lemma inf'_subtype {α : Type*} (t : Finset α) [Nonempty {x // x ∈ t}] (f : α → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun j : {x // x ∈ t} => f j.1) = sInf (f '' ↑t) := by
  rw [Finset.inf'_eq_csInf_image]
  congr 1
  ext x
  simp

lemma exists_finset_net {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKn : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (Fin n → ℝ), ↑t ⊆ K ∧ t.Nonempty ∧ ∀ x ∈ K, ∃ x' ∈ t, dist x x' < ε := by
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK hε
  refine ⟨htf.toFinset, by simpa using htK, ?_, fun x hx => ?_⟩
  · obtain ⟨x0, hx0⟩ := hKn
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcov hx0)
    exact ⟨y, by simpa using hy⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact ⟨y, by simpa using hy, hxy⟩

section CompactMain

variable {n₁ n₂ : ℕ} {U : Set (Fin n₁ → ℝ)} {V : Set (Fin n₂ → ℝ)}

lemma supOn_le_net (hV : V.Nonempty) (hVs : V ⊆ unitSphere n₂) {t : Finset (Fin n₂ → ℝ)}
    (htV : ↑t ⊆ V) {ε : ℝ} (hnet : ∀ x ∈ V, ∃ x' ∈ t, dist x x' < ε) (g : Fin n₂ → ℝ) :
    supOn V g ≤ supOn ↑t g + ε * gordonL1 g := by
  refine csSup_le (hV.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨v', hv', hd⟩ := hnet v hv
  have h1 := abs_dot_sub_le g v v'
  have h2 := le_csSup (bddAbove_image_of_abs_le (S := (↑t : Set (Fin n₂ → ℝ)))
    fun w hw => abs_dot_le g (hVs (htV hw))) ⟨v', hv', rfl⟩
  have h3 : gordonL1 g * dist v v' ≤ ε * gordonL1 g := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd.le (gordonL1_nonneg g)
  unfold supOn
  linarith [le_abs_self (∑ b, g b * v b - ∑ b, g b * v' b)]

lemma Phi_net_le (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) {tU : Finset (Fin n₁ → ℝ)} {tV : Finset (Fin n₂ → ℝ)}
    (htU : ↑tU ⊆ U) (htV : ↑tV ⊆ V) (htVn : tV.Nonempty) {ε : ℝ}
    (hnet : ∀ x ∈ U, ∃ x' ∈ tU, dist x x' < ε) (y : Fin n₁ × Fin n₂ → ℝ) :
    Phi ↑tU ↑tV y ≤ Phi U V y + ε * gordonL1 y := by
  have hS : ∀ u ∈ U, sSup ((fun v => bil y u v) '' ↑tV) ≤ sSup ((fun v => bil y u v) '' V) :=
    fun u hu => sSup_image_mono (Finset.coe_nonempty.2 htVn) htV
      fun v hv => abs_bil_le y (hUs hu) (hVs hv)
  have : Phi ↑tU ↑tV y - ε * gordonL1 y ≤ Phi U V y := by
    refine le_csInf (hU.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', hd⟩ := hnet u hu
    have hb : Phi ↑tU ↑tV y ≤ sSup ((fun v => bil y u' v) '' ↑tV) :=
      csInf_le (bddBelow_image_of_abs_le (S := (↑tU : Set (Fin n₁ → ℝ))) fun w hw =>
        abs_sSup_image_le (Finset.coe_nonempty.2 htVn) fun v hv =>
          abs_bil_le y (hUs (htU hw)) (hVs (htV hv))) ⟨u', hu', rfl⟩
    have hc : sSup ((fun v => bil y u' v) '' V) ≤ sSup ((fun v => bil y u v) '' V) + ε * gordonL1 y :=
      sSup_image_le_add hV (fun v hv => abs_bil_le y (hUs hu) (hVs hv)) fun v hv => by
        have := abs_bil_sub_le y (u := u') (u' := u) (v := v) (v' := v) (hUs hu) (hVs hv)
        rw [dist_self, add_zero, dist_comm] at this
        have h3 : gordonL1 y * dist u u' ≤ ε * gordonL1 y := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd.le (gordonL1_nonneg y)
        linarith [le_abs_self (bil y u' v - bil y u v)]
    linarith [hS u' (htU hu')]
  linarith

/-- **Gordon's min-max inequality on compact subsets of spheres.** -/
theorem gordon_bilinear_compact (hUc : IsCompact U) (hVc : IsCompact V) (hU : U.Nonempty)
    (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁) (hVs : V ⊆ unitSphere n₂) :
    ∫ g, supOn V g ∂stdGaussianOn (Fin n₂) - ∫ h, supOn U h ∂stdGaussianOn (Fin n₁) ≤
      ∫ y, Phi U V y ∂stdGaussianOn (Fin n₁ × Fin n₂) := by
  classical
  set C := ∫ g, gordonL1 g ∂stdGaussianOn (Fin n₂) + ∫ y, gordonL1 y ∂stdGaussianOn (Fin n₁ × Fin n₂)
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => gordonL1_nonneg _)
    (integral_nonneg fun _ => gordonL1_nonneg _)
  have key : ∀ ε > 0, ∫ g, supOn V g ∂stdGaussianOn (Fin n₂) -
      ∫ h, supOn U h ∂stdGaussianOn (Fin n₁) ≤
        ∫ y, Phi U V y ∂stdGaussianOn (Fin n₁ × Fin n₂) + ε * C := by
    intro ε hε
    obtain ⟨tU, htU, htUn, hnetU⟩ := exists_finset_net hUc hU hε
    obtain ⟨tV, htV, htVn, hnetV⟩ := exists_finset_net hVc hV hε
    haveI : Nonempty {u // u ∈ tU} := htUn.coe_sort
    haveI : Nonempty {v // v ∈ tV} := htVn.coe_sort
    have hfin := gordon_bilinear_finite (I := {u // u ∈ tU}) (J := {v // v ∈ tV})
      (fun i => i.1) (fun j => j.1) (fun i => hUs (htU i.2)) (fun j => hVs (htV j.2))
    have e1 : ∀ g : Fin n₂ → ℝ, supDot (fun j : {v // v ∈ tV} => j.1) g = supOn ↑tV g :=
      fun g => sup'_subtype tV (fun v => ∑ b, g b * v b)
    have e2 : ∀ h : Fin n₁ → ℝ, supDot (fun i : {u // u ∈ tU} => i.1) h = supOn ↑tU h :=
      fun h => sup'_subtype tU (fun v => ∑ b, h b * v b)
    have e3 : ∀ y : Fin n₁ × Fin n₂ → ℝ,
        minmax (fun p : {u // u ∈ tU} × {v // v ∈ tV} => bil y p.1.1 p.2.1) = Phi ↑tU ↑tV y := by
      intro y
      have hin : ∀ u : Fin n₁ → ℝ, Finset.univ.sup' Finset.univ_nonempty
          (fun j : {v // v ∈ tV} => bil y u j.1) = sSup ((fun v => bil y u v) '' ↑tV) :=
        fun u => sup'_subtype tV (fun v => bil y u v)
      unfold minmax Phi
      simp only [hin]
      exact inf'_subtype tU (fun u => sSup ((fun v => bil y u v) '' ↑tV))
    simp_rw [e1, e2, e3] at hfin
    have hUt : (↑tU : Set (Fin n₁ → ℝ)).Nonempty := Finset.coe_nonempty.2 htUn
    have hVt : (↑tV : Set (Fin n₂ → ℝ)).Nonempty := Finset.coe_nonempty.2 htVn
    have hI1 : Integrable (fun g => supOn ↑tV g + ε * gordonL1 g) (stdGaussianOn (Fin n₂)) :=
      (integrable_supOn hVt (htV.trans hVs)).fun_add (integrable_gordonL1.const_mul ε)
    have hI3 : Integrable (fun y => Phi U V y + ε * gordonL1 y) (stdGaussianOn (Fin n₁ × Fin n₂)) :=
      (integrable_Phi hU hV hUs hVs).fun_add (integrable_gordonL1.const_mul ε)
    have hp2 : ∀ h : Fin n₁ → ℝ, supOn ↑tU h ≤ supOn U h := fun h =>
      sSup_image_mono hUt htU fun u hu => abs_dot_le h (hUs hu)
    have i1 := integral_mono (integrable_supOn hV hVs) hI1 (supOn_le_net hV hVs htV hnetV)
    have i2 := integral_mono (integrable_supOn hUt (htU.trans hUs)) (integrable_supOn hU hUs) hp2
    have i3 := integral_mono (integrable_Phi hUt hVt (htU.trans hUs) (htV.trans hVs)) hI3
      (Phi_net_le hU hV hUs hVs htU htV htVn hnetU)
    rw [integral_add (integrable_supOn hVt (htV.trans hVs)) (integrable_gordonL1.const_mul ε),
      integral_const_mul] at i1
    rw [integral_add (integrable_Phi hU hV hUs hVs) (integrable_gordonL1.const_mul ε),
      integral_const_mul] at i3
    simp only [C, mul_add]
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / (C + 1)) (by positivity)
  have h2 : δ / (C + 1) * C ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

end CompactMain

/-! ### Euclidean Lipschitz bound and the lower tail of `Phi` -/

lemma abs_bil_le_l2 {n₁ n₂ : ℕ} (y : Fin n₁ × Fin n₂ → ℝ) {u : Fin n₁ → ℝ} {v : Fin n₂ → ℝ}
    (hu : u ∈ unitSphere n₁) (hv : v ∈ unitSphere n₂) :
    |bil y u v| ≤ Real.sqrt (∑ p, y p ^ 2) := by
  have e : bil y u v = ∑ p : Fin n₁ × Fin n₂, (u p.1 * v p.2) * y p := by
    unfold bil; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hw : ∑ p : Fin n₁ × Fin n₂, (u p.1 * v p.2) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hu, hv, one_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin n₁ × Fin n₂ => u p.1 * v p.2) y
  rw [hw, one_mul, ← e] at h
  exact Real.abs_le_sqrt h

section Tail

variable {n₁ n₂ : ℕ} {U : Set (Fin n₁ → ℝ)} {V : Set (Fin n₂ → ℝ)}

lemma Phi_le_add_l2 (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) (y y' : Fin n₁ × Fin n₂ → ℝ) :
    Phi U V y ≤ Phi U V y' + Real.sqrt (∑ p, (y p - y' p) ^ 2) := by
  refine sInf_image_le_add hU (M := gordonL1 y)
    (fun u hu => abs_sSup_image_le hV fun v hv => abs_bil_le y (hUs hu) (hVs hv)) fun u hu => ?_
  refine sSup_image_le_add hV (M := gordonL1 y')
    (fun v hv => abs_bil_le y' (hUs hu) (hVs hv)) fun v hv => ?_
  have := abs_bil_le_l2 (y - y') (hUs hu) (hVs hv)
  rw [← bil_sub] at this
  simp only [Pi.sub_apply] at this
  linarith [le_abs_self (bil y u v - bil y' u v)]

/-- **Lower tail of `Phi`** (sharp Gaussian concentration, `Phi` is `1`-Lipschitz). -/
theorem Phi_lower_tail (hU : U.Nonempty) (hV : V.Nonempty) (hUs : U ⊆ unitSphere n₁)
    (hVs : V ⊆ unitSphere n₂) (t : ℝ) :
    stdGaussianOn (Fin n₁ × Fin n₂)
        {y | Phi U V y ≤ ∫ z, Phi U V z ∂stdGaussianOn (Fin n₁ × Fin n₂) - t} ≤
      ENNReal.ofReal (exp (-(max t 0) ^ 2 / 2)) := by
  set e := Fintype.equivFin (Fin n₁ × Fin n₂)
  set F : (Fin (Fintype.card (Fin n₁ × Fin n₂)) → ℝ) → ℝ := fun y => -Phi U V (fun k => y (e k))
  have hsq : ∀ y y' : Fin (Fintype.card (Fin n₁ × Fin n₂)) → ℝ,
      ∑ p, ((fun k => y (e k)) p - (fun k => y' (e k)) p) ^ 2 = ∑ i, (y i - y' i) ^ 2 :=
    fun y y' => Fintype.sum_equiv e _ _ fun p => rfl
  have hF : Concentration.EuclidLip F 1 := by
    intro y y'
    have h1 := Phi_le_add_l2 hU hV hUs hVs (fun k => y (e k)) (fun k => y' (e k))
    have h2 := Phi_le_add_l2 hU hV hUs hVs (fun k => y' (e k)) (fun k => y (e k))
    rw [hsq] at h1 h2
    have e2 : ∑ i, (y' i - y i) ^ 2 = ∑ i, (y i - y' i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e2] at h2
    rw [one_mul, abs_le]
    simp only [F]
    constructor <;> linarith
  have hmean : ∫ y, F y ∂stdGaussianPi _ = -∫ z, Phi U V z ∂stdGaussianOn (Fin n₁ × Fin n₂) := by
    rw [integral_reindex e (Phi U V), ← integral_neg]
  have := tis_upper (n := Fintype.card (Fin n₁ × Fin n₂)) one_pos hF t
  rw [hmean, one_pow, mul_one] at this
  rw [measure_reindex e]
  refine le_trans (measure_mono fun y hy => ?_) this
  simp only [Set.mem_setOf_eq, F] at hy ⊢
  linarith

end Tail

end EllipsoidFitting.TighterWindow
