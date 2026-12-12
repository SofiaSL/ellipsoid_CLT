import roadmap.ellipsoid_clt_transport_quantile

/-!
# Reverse comparison in the presence of a spectral edge bound
-/
noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
variable {d m : ℕ} {η r x : ℝ} {M : Model m} {s : ℂ}

variable {a g : Fin d → ℝ} {y t : ℝ}

lemma move_edge (M : Model m) : move M 2 = 2+M.q+M.p := by unfold move c₂ c₃;ring

lemma edge_density (ha : Law M a η r) (hx : x ∈ Set.Icc (move M 2) (move M 2 + 2*r^2)) :
    |(stieltjes a (point x η)).im| ≤ 64*r := by
  let s := stieltjes a (point x η)
  have hr := ha.pos
  have hx' : |x| ≤ 10 := by
    rw [move_edge] at hx
    have ht := abs_le.mp ha.first
    exact abs_le.mpr (by constructor <;> nlinarith only [hx.1,hx.2,ht.1,ht.2,ha.tiny,
      ha.second,M.p_nonneg,hr,pow_le_pow_left₀ hr.le ha.tiny 2])
  have hs : ‖s‖ ≤ 2 := ha.bound hx'
  have hn : s ≠ 0 := by
    have hi : s.im < 0 := stieltjes_im ha.dim a (by simpa using ha.eta)
    intro h;simp [h] at hi
  have hh := nearby ha.toSmall (x:=2) (by norm_num) hs hn ha.eta.le ha.coarse
  have hb : ‖M.K s - point (move M 2) η‖ ≤ 3*r^2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (point x η) _).trans ?_
    have he : point x η - point (move M 2) η = ((x-move M 2:ℝ):ℂ) := by simp [point]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hh' : η^4 ≤ r^2 :=
      (pow_le_of_le_one ha.eta.le (by linarith [ha.half]) (by decide : (4:ℕ) ≠ 0)).trans ha.coarse
    linarith only [show ‖M.K s - point x η‖ ≤ η^4 from ha.equation hx',hh',hx.2]
  have h4 := norm_sub_norm_le ((s-root 2)*(s-conj (root 2))/s) (M.K s - point (move M 2) η)
  rw [norm_sub_rev _ (M.K s - point (move M 2) η),norm_div,norm_mul] at h4
  have ht : height 2 = 0 := by norm_num [height]
  have hroot : root 2 = 1 := by apply Complex.ext <;> norm_num [ht]
  rw [ht,hroot,map_one] at hh
  rw [hroot,map_one] at h4
  have h₅ : ‖s-1‖*‖s-1‖/‖s‖ ≤ 36*r^2+10*r*‖s-1‖ := by linarith only [hh,h4,hb]
  have h₆ := ((div_le_iff₀ (norm_pos_iff.mpr hn)).mp h₅).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have h₇ := Complex.abs_im_le_norm (s-1)
  rw [Complex.sub_im,Complex.one_im,sub_zero] at h₇
  apply h₇.trans
  by_contra! hnot
  nlinarith only [h₆,mul_le_mul_of_nonneg_right hnot.le (norm_nonneg (s-1)),
    mul_lt_mul_of_pos_left hnot hr,sq_pos_of_pos hr]

lemma anchor_sample (h : Law M a η r) (he : ∀ i, |a i - M.q| ≤ 2+M.p+r^2) :
    phase a η (move M 2) ≤ 129*r^3 := by
  have hr := h.pos
  have hs : 0 < r^2 := by positivity
  have h₀ : phase a η (move M 2 + 2*r^2) ≤ r^3 := by
    have hb := upper_count (g:=a) (x:=move M 2+2*r^2) h.dim h.eta hs ∅ (fun i _ => by
      rw [move_edge]; linarith [(le_abs_self _).trans (he i)])
    rw [card_empty,Nat.cast_zero,zero_mul,zero_div,zero_add] at hb
    exact hb.trans ((div_le_iff₀ hs).mpr (by
      rw [← pow_add];exact h.fine.trans (pow_le_pow_of_le_one hr.le (by linarith [h.tiny]) (by decide))))
  have hv := (convex_Icc (move M 2) (move M 2+2*r^2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (phase_deriv a h.eta t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs];exact edge_density h ht)
    (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (by linarith :
    move M 2-(move M 2+2*r^2) ≤ 0)] at hv
  linarith [(le_abs_self _).trans hv]

theorem reverse_compare (h : Law M a η r) (hg : Law zeroModel g η r)
    (he : ∀ i, |a i - M.q| ≤ 2+M.p+r^2) (hx : |x| ≤ 2) (hl : -2 < x) :
    phase a η (move M x) - 4000000*r^2*(r+height x) ≤ phase g η x := by
  have h₁ := (abs_le.mp (h.increment hx hl)).2
  have h₂ := (abs_le.mp (hg.increment hx hl)).1
  rw [zero_move,zero_move] at h₂
  have hr := h.pos
  linarith only [h₁,h₂,phase_nonneg g h.eta 2,anchor_sample h he,
    mul_nonneg (sq_nonneg r) (height_nonneg x),show 0 < r^3 by positivity]

lemma phase_gap_back (h : Law zeroModel g η r) (hx : -7/4 ≤ x) (hu : x ≤ 2-step r) :
    step r * height x / 8 ≤ phase g η (x-step r/2) - phase g η x := by
  obtain ⟨ht,ht',_⟩ := step_bounds h
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := exists_hasDerivAt_eq_slope (phase g η)
    (fun y => (stieltjes g (point y η)).im) (show x-step r/2 < x by linarith)
    (fun t _ => (phase_deriv g h.eta t).continuousAt.continuousWithinAt)
    (fun t _ => phase_deriv g h.eta t)
  have hb := h.root_control (x:=y) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [zero_move] at hb
  have hd := (Complex.im_le_norm _).trans hb
  rw [Complex.sub_im,root_im,he,sub_sub_cancel] at hd
  have hg := room (x:=x) (by linarith) (by linarith : x ≤ 2-3*step r/4)
  have hh : height x / 3 ≤ height y := by
    have ha := height_sq (x:=x) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have hf := height_sq (x:=y) (abs_le.mpr ⟨by linarith,by linarith⟩)
    apply le_of_sq_le_sq _ (height_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ 3*(2+y)-(2+x) by linarith)
      (show 0 ≤ 2-x by linarith), mul_nonneg (sub_nonneg.mpr hy'.le) (show 0 ≤ 2+y by linarith),
      sq_nonneg (height x)]
  have hg' : (phase g η x - phase g η (x-step r/2))/(step r/2) ≤ -height x/4 := by
    linarith [h.pos]
  linarith [(div_le_iff₀ (by positivity)).mp hg']

theorem reverse_upper (ha : Law M a η r) (hg : Law zeroModel g η r) (hu : ∀ i, |g i| ≤ 2+η)
    (hv : (∑ i, g i^2) / d ≤ 11/10) (hda : Antitone a) (hdg : Antitone g)
    (he : ∀ i, |a i - M.q| ≤ 2+M.p+r^2) (i : Fin d) (hi : 2*i.val ≤ d) :
    a i - move M (g i) ≤ 5*step r := by
  obtain ⟨ht,ht',hη,h₁,h₂⟩ := step_bounds hg
  have hb := top_half hg hdg hv i hi
  have hi' : |g i| ≤ 3 := (hu i).trans (by linarith)
  rcases le_total (2-2*step r) (g i) with hu'|hu'
  · have hm : move M 2 - move M (g i) ≤ 4*step r := by
      rcases le_total (g i) 2 with h|h
      · linarith [(move_lip ha.toSmall hi' (by norm_num) h).2]
      · linarith [(move_lip ha.toSmall (by norm_num) hi' h).1]
    rw [move_edge] at hm
    have hr : r^2 ≤ step r := by unfold step;linarith [sq_nonneg r]
    linarith [(le_abs_self _).trans (he i)]
  let x := g i + step r
  have hl : -7/4 ≤ x := by unfold x;linarith
  have hh : x ≤ 2-step r := by unfold x;linarith
  have hx : |x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  suffices hz : a i ≤ move M x + step r by
    have hm := (move_lip ha.toSmall hi' (hx.trans (by norm_num : (2:ℝ) ≤ 3))
      (by unfold x;linarith : g i ≤ x)).2
    unfold x at *
    linarith
  by_contra! hn
  have ha' := lower_count (g:=a) (x:=move M x) ha.dim ha.eta ht (Iic i)
    (fun j hj => by linarith [hda (mem_Iic.mp hj)])
  have hg' := upper_count (g:=g) (x:=x-step r/2) hg.dim hg.eta (half_pos ht) (Iio i)
    (fun j hj => by unfold x;linarith [hdg (le_of_not_gt (mt mem_Iio.mpr hj))])
  have hm : ((Iio i).card:ℝ)*π/d ≤ ((Iic i).card:ℝ)*π/d := by
    rw [Fin.card_Iio,Fin.card_Iic]
    gcongr;omega
  have hc := reverse_compare ha hg he hx (by linarith)
  have hp := phase_gap_back hg hl hh
  have hrl := mul_le_mul_of_nonneg_left
    (room (x:=x) (by linarith) (by linarith : x ≤ 2-3*step r/4)) (sq_nonneg r)
  have hr := ha.pos
  unfold step at hp h₁ h₂ ha' hg'
  linarith only [ha',hg',hm,h₁,h₂,hc,hp,hrl,show 0 < r^3 by positivity]

theorem outward (ha : Law M a η r) (hg : Law zeroModel g η r) (hu : ∀ i, |g i| ≤ 2+η)
    (hv : (∑ i, g i^2) / d ≤ 11/10) (hda : Antitone a) (hdg : Antitone g) (he : ∀ i, |a i - M.q| ≤ 2+M.p+r^2) :
    (∀ i : Fin d, i.val < d/2 → a i - move M (g i) ≤ 5*step r) ∧
    (∀ i : Fin d, d/2 ≤ i.val → move M (g i) - a i ≤ 5*step r) := by
  refine ⟨fun i hi => reverse_upper ha hg hu hv hda hdg he i (by omega),?_⟩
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
  have he' (i : Fin d) : |((-a) ∘ σ) i - M.flip.q| ≤ 2+M.flip.p+r^2 := by
    simp only [Function.comp_apply,Pi.neg_apply,Model.flip_p,Model.flip_q,neg_sub_neg,abs_sub_comm (M.q)]
    exact he _
  have hb := reverse_upper (ha.flip.permute σ) hg' hu' hv' (anti hda) (anti hdg) he' i.rev
    (by rw [Fin.val_rev];omega)
  simp only [Function.comp_apply,σ,Fin.revPerm_apply,Fin.rev_rev,Pi.neg_apply,flip_move] at hb
  linarith

end EllipsoidFitting.CriticalCLT.Spectral.Transport
