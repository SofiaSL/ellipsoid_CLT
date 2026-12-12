import roadmap.ellipsoid_clt_transport_phase

/-!
# Passing from smoothed counts to one-sided quantile bounds
-/
noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
variable {d m : ℕ} {η r x : ℝ} {M : Model m} {s : ℂ}

variable {a g : Fin d → ℝ} {y t : ℝ}

/-- The same difference quotient controls monotonicity and the cost of moving
the argument in the polynomial correction. -/
lemma move_lip (h : Small M r) (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hxy : x ≤ y) :
    move M x ≤ move M y ∧ move M y - move M x ≤ 2*(y-x) := by
  let c := M.q*(x+y)/3 + M.p*(x^2+x*y+y^2-2)/4
  have he : move M y - move M x = (y-x)*(1+c) := by unfold c move c₂ c₃; ring
  have ha : |x+y| ≤ 6 := by linarith [abs_add_le x y]
  have hb : |x^2+x*y+y^2-2| ≤ 30 := by
    have hxy' := mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    rw [← abs_mul] at hxy'
    apply abs_le.mpr;constructor <;> nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y,
      le_abs_self (x*y),neg_le_abs (x*y)]
  have hc : |c| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_div,abs_mul,abs_of_nonneg M.p_nonneg,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [mul_le_mul h.first ha (abs_nonneg _) h.pos.le,
      mul_le_mul h.second hb (abs_nonneg _) h.pos.le,h.tiny]
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  rw [← sub_nonneg,he]
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · nlinarith

def step (r : ℝ) := 10^12*r^2

lemma step_bounds (h : Law M a η r) :
    0 < step r ∧ step r ≤ 1/100 ∧ η ≤ step r/4 ∧ η/(step r/2) ≤ r^3 ∧ η/step r ≤ r^3 := by
  have hr := h.pos
  have hh : r^6 ≤ r^5 := pow_le_pow_of_le_one hr.le (by linarith [h.tiny]) (by decide)
  unfold step
  refine ⟨by positivity,by nlinarith [pow_le_pow_left₀ hr.le h.tiny 2],by linarith [h.coarse,sq_nonneg r],
    (div_le_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩ <;>
      linarith [h.fine,show 0 < r^5 by positivity]

lemma room (hx : -9/5 ≤ x) (hu : x ≤ 2 - 3*step r/4) :
    1000*r ≤ height x := by
  have hu' : x ≤ 2 := by unfold step at hu;nlinarith
  have he := height_sq (abs_le.mpr ⟨by linarith,hu'⟩)
  apply le_of_sq_le_sq _ (height_nonneg _)
  unfold step at hu
  nlinarith [mul_nonneg (show 0 ≤ x+9/5 by linarith) (show 0 ≤ 2-x by linarith)]

lemma room_interval (ht : 0 < t) (hx : -9/5 ≤ x) (hu : x ≤ 2-3*t/4)
    (hy : x ≤ y) (hy' : y ≤ x+t/2) : height x / 3 ≤ height y := by
  have he := height_sq (x:=x) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hf := height_sq (x:=y) (abs_le.mpr ⟨by linarith,by linarith⟩)
  apply le_of_sq_le_sq _ (height_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ 3*(2-y)-(2-x) by linarith)
    (show 0 ≤ 2+x by linarith), mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2-y by linarith),
    sq_nonneg (height x)]

lemma phase_gap (h : Law zeroModel g η r) (hx : -9/5 ≤ x) (hu : x ≤ 2-3*step r/4) :
    step r * height x / 8 ≤ phase g η x - phase g η (x+step r/2) := by
  have ht := (step_bounds h).1
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := exists_hasDerivAt_eq_slope (phase g η)
    (fun y => (stieltjes g (point y η)).im) (show x < x+step r/2 by linarith)
    (fun t _ => (phase_deriv g h.eta t).continuousAt.continuousWithinAt)
    (fun t _ => phase_deriv g h.eta t)
  have hb := h.root_control (x:=y) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [zero_move] at hb
  have hd := (Complex.im_le_norm _).trans hb
  rw [Complex.sub_im,root_im,he,add_sub_cancel_left] at hd
  have hg := room hx hu
  have hh := room_interval ht hx hu hy.le hy'.le
  have hf : (phase g η (x+step r/2) - phase g η x)/(step r/2) ≤ -height x/4 := by
    linarith [h.pos]
  linarith [(div_le_iff₀ (by positivity)).mp hf]

lemma top_half (h : Law zeroModel g η r) (hdg : Antitone g) (hv : (∑ i, g i^2) / d ≤ 11/10)
    (i : Fin d) (hi : 2*i.val ≤ d) : -7/4 ≤ g i := by
  by_contra! hn
  have hd := h.dim
  have hh : (d:ℝ)/2 ≤ ((Ici i).card:ℝ) := by
    rw [Fin.card_Ici,Nat.cast_sub i.isLt.le]
    have h' : 2*(i.val:ℝ) ≤ d := by exact_mod_cast hi
    linarith
  have he : ((Ici i).card:ℝ)*3 ≤ ∑ j, g j^2 := by
    calc
      _ = ∑ _j ∈ Ici i, (3:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ici i, g j^2 := sum_le_sum fun j hj => by nlinarith [hdg (mem_Ici.mp hj)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  linarith [(div_le_iff₀ (by positivity)).mp hv,show (0:ℝ) < d by positivity]

theorem upper_quantile (ha : Law M a η r) (hg : Law zeroModel g η r) (hu : ∀ i, |g i| ≤ 2+η)
    (hv : (∑ i, g i^2) / d ≤ 11/10) (hda : Antitone a) (hdg : Antitone g)
    (i : Fin d) (hi : 2*i.val ≤ d) : move M (g i) - a i ≤ 3*step r := by
  obtain ⟨ht,ht',he,h₁,h₂⟩ := step_bounds hg
  let x := g i - step r
  have hl : -9/5 ≤ x := by dsimp [x];linarith [top_half hg hdg hv i hi]
  have hh : x ≤ 2 - 3*step r/4 := by dsimp [x];linarith [(le_abs_self _).trans (hu i)]
  have hx : |x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  suffices hz : move M x - step r ≤ a i by
    have hm := (move_lip ha.toSmall (hx.trans (by norm_num : (2:ℝ) ≤ 3))
      ((hu i).trans (by linarith : 2+η ≤ 3)) (by unfold x;linarith : x ≤ g i)).2
    unfold x at *
    linarith
  by_contra! hn
  have ha' := upper_count (g:=a) (x:=move M x) ha.dim ha.eta ht (Iio i)
    (fun j hj => by linarith [hda (le_of_not_gt (mt mem_Iio.mpr hj))])
  have hg' := lower_count (g:=g) (x:=x+step r/2) hg.dim hg.eta (half_pos ht) (Iic i)
    (fun j hj => by unfold x;linarith [hdg (mem_Iic.mp hj)])
  have hm : ((Iio i).card:ℝ)*π/d ≤ ((Iic i).card:ℝ)*π/d := by
    rw [Fin.card_Iio,Fin.card_Iic]
    gcongr;omega
  have hc := compare ha hg hu hx (by linarith)
  have hp := phase_gap hg hl hh
  have hrl := mul_le_mul_of_nonneg_left (room hl hh) (sq_nonneg r)
  have hr := ha.pos
  unfold step at hp h₁ h₂ ha' hg'
  linarith only [ha',hg',hm,h₁,h₂,hc,hp,hrl,show 0 < r^3 by positivity]

lemma Law.permute (h : Law M a η r) (σ : Equiv.Perm (Fin d)) : Law M (a ∘ σ) η r := by
  refine ⟨h.toSmall,h.dim,h.eta,h.fine,?_⟩
  have he : stieltjes (a ∘ σ) = stieltjes a := by
    ext z : 1
    unfold stieltjes
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => (z-(a i:ℂ))⁻¹)]
  intro z
  rw [he]
  exact h.law _

def Model.flip (M : Model m) : Model m :=
  ⟨M.mass,fun i => -M.pole i,M.nonneg,M.total,fun i => by rw [abs_neg];exact M.small i⟩

lemma Model.flip_q (M : Model m) : M.flip.q = -M.q := by
  simp [flip,q,mul_neg,sum_neg_distrib]
lemma Model.flip_p (M : Model m) : M.flip.p = M.p := by simp [flip,p]
lemma Model.flip_K (M : Model m) (z : ℂ) : M.flip.K (-conj z) = -conj (M.K z) := by
  simp [flip,K,part,map_sum,mul_neg,neg_div,sum_neg_distrib,add_comm]

lemma flip_stieltjes (a : Fin d → ℝ) (z : ℂ) :
    stieltjes (-a) z = -conj (stieltjes a (-conj z)) := by
  simp only [stieltjes,map_div₀,map_sum,map_inv₀,map_sub,map_neg,Complex.conj_ofReal,
    map_natCast,starRingEnd_self_apply,Pi.neg_apply,Complex.ofReal_neg,← neg_div,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← inv_neg];congr 1;ring

lemma Law.flip (h : Law M a η r) : Law M.flip (-a) η r := by
  refine ⟨⟨h.pos,h.tiny,by rw [Model.flip_q,abs_neg];exact h.first,
    by rw [Model.flip_p];exact h.second,by simpa [Model.flip] using h.tail⟩,h.dim,h.eta,h.fine,?_⟩
  intro z hi hu hz hs
  rw [flip_stieltjes,norm_neg,Complex.norm_conj] at hs
  have he := h.law (-conj z) (by simpa using hi) (by simpa using hu) (by simpa using hz) hs
  rw [flip_stieltjes,Model.flip_K,show ∀ w : ℂ, -conj w-z = -conj (w- -conj z) by
    intro w;simp;ring,norm_neg,Complex.norm_conj]
  exact he

lemma flip_move (M : Model m) (x : ℝ) : move M.flip (-x) = -move M x := by
  unfold move c₂ c₃
  rw [Model.flip_p,Model.flip_q]
  ring

theorem quantiles (ha : Law M a η r) (hg : Law zeroModel g η r) (hu : ∀ i, |g i| ≤ 2+η)
    (hv : (∑ i, g i^2) / d ≤ 11/10) (hda : Antitone a) (hdg : Antitone g) :
    (∀ i : Fin d, i.val < d/2 → move M (g i) - a i ≤ 3*step r) ∧
    (∀ i : Fin d, d/2 ≤ i.val → a i - move M (g i) ≤ 3*step r) := by
  refine ⟨fun i hi => upper_quantile ha hg hu hv hda hdg i (by omega),?_⟩
  intro i hi
  let σ : Equiv.Perm (Fin d) := Fin.revPerm
  have hf : zeroModel.flip = zeroModel := by simp [zeroModel,Model.flip]
  have hg' := hg.flip.permute σ
  rw [hf] at hg'
  have hu' (i : Fin d) : |((-g) ∘ σ) i| ≤ 2+η := by simpa using hu (σ i)
  have hv' : (∑ i, (((-g) ∘ σ) i)^2) / d ≤ 11/10 := by
    simp only [Function.comp_apply,Pi.neg_apply,neg_sq]
    rwa [Equiv.sum_comp σ (fun i => g i ^ 2)]
  have anti {f : Fin d → ℝ} (hh : Antitone f) : Antitone ((-f) ∘ σ) := by
    intro i j hij
    exact neg_le_neg (hh (Fin.rev_le_rev.mpr hij))
  have hb := upper_quantile (ha.flip.permute σ) hg' hu' hv' (anti hda) (anti hdg) i.rev
    (by rw [Fin.val_rev];omega)
  simp only [Function.comp_apply,σ,Fin.revPerm_apply,Fin.rev_rev,Pi.neg_apply,flip_move] at hb
  linarith

end EllipsoidFitting.CriticalCLT.Spectral.Transport
