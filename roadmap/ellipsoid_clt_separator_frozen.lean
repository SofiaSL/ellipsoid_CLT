import roadmap.ellipsoid_clt_separator_actual_net

/-!
# A uniform conditional bound for each frozen head

The two nets are chosen only after freezing the head. The estimate is
uniform over heads with sufficient Gaussian min-max gap, and does not
involve any measurable choice of a net.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator
open Offset TighterWindow

variable {d m : ℕ} {v x : Fin m → Point d} {H : Finset (Fin m)}

def redraw (H : Finset (Fin m)) (v x : Fin m → Point d) (r : Fin m) :=
  if r ∈ H then v r else x r

theorem headSphere_redraw (H : Finset (Fin m)) (v x : Fin m → Point d) :
    headSphere (redraw H v x) H = headSphere v H := by
  ext B
  have h : InSectionCone (redraw H v x) 0 (toMat B) ↔ InSectionCone v 0 (toMat B) := by
    simp [InSectionCone]
  simp only [headSphere,Set.mem_ofPred_eq,h]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun r => forall_congr' fun hr => by rw [show redraw H v x r = v r by simp [redraw,hr]]

def reject (H : Finset (Fin m)) : Set (Fin m → Point d) :=
  {v | (∀ r, Soft.Regular (v r)) ∧ ¬ HeadMargin v H}

structure NetScales (d m : ℕ) (δ β L t : ℝ) : Prop where
  hd : 0 < d
  hm : m ≤ d^2
  hp : 0 < log d
  hδ : 0 < δ
  hβ : 0 < β
  ht : 0 ≤ t
  entropy : ∀ (q N : ℕ), q ≤ d^2 → (N:ℝ) ≤ (1+2/δ)^q → log N / β ≤ L
  cost : 4*√d + m * (δ * (41*√d)) + L + t + 6000*√d +
      5952 * β^2 * (1 / (√d * log d ^ 10000)) * (10/√d)^3 * d +
      δ * ((m:ℝ) * (2*d)) + L ≤ (d:ℝ)/(64*log d ^ 2200)

variable {δ β L t : ℝ}

private theorem frozen_bound_nets (hs : NetScales d m δ β L t)
    (hg : GaussianGap v) (hH : (H.card:ℝ) ≤ d * log d ^ 20002)
    {U : Set (Fin m → ℝ)} [Fintype U] [Nonempty U]
    (hu : ∀ u ∈ U, ExceptionalDirection d H u)
    (hU : ∀ z, ExceptionalDirection d H z → ∃ u ∈ U, l2 (z-u) ≤ δ)
    (huc : log (Fintype.card U) / β ≤ L)
    {S : Set (MatE d)} [Fintype S] [Nonempty S]
    (hS : S ⊆ headSphere v H)
    (hsn : ∀ B ∈ headSphere v H, ∃ C ∈ S, ‖B-C‖ ≤ δ)
    (hsc : log (Fintype.card S) / β ≤ L) :
    (iid (stdGaussianPi d) m).real {x | redraw H v x ∈ reject H} ≤ exp (-t^2/(2*40^2)) := by
  obtain ⟨ht,hg'⟩ := hg H hH
  have hU' : U ⊆ unitSphere m := fun z hz => (hu z hz).1
  have hy := hg' U (Set.nonempty_coe_sort.mp inferInstance) (Set.toFinite U).isCompact hu
  have hmean := hy.trans (Soft.netGame_mean hs.hd hs.hβ hs.hδ.le hU' hS ht
    (fun _ h => h.1) hsn)
  let u := 4*√d + m * (δ * (41*√d)) + L
  have hgap : u + t + 6000*√d +
      5952 * β^2 * (1 / (√d * log d ^ 10000)) * (10/√d)^3 * d ≤
      ∫ b, Soft.netGame U S β b ∂iid (stdGaussian (MatE d)) m := by
    unfold u
    linarith only [hmean,hs.cost,huc]
  have hp := hs.hp
  have hd := hs.hd
  have hb := Soft.game_tail hd hs.hm hs.hβ (show 0 ≤ 1 / (√d * log d ^ 10000) by positivity)
    (z:=fun i : U => i.val) (fun i => (hu _ i.property).1) (fun i => (hu _ i.property).2.2.1)
    (S:=S) (fun _ h => (head_cap (hS h)).psd.isHermitian)
    (fun _ h => head_op_norm hd (hS h)) hs.ht hgap
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hb
  rintro x ⟨hr,hbad⟩
  constructor
  · intro r
    by_cases h : r ∈ H
    · exact Or.inr fun i => (hu _ i.property).2.1 _ h
    · exact Or.inl (by simpa only [redraw,ite_eq_right h] using hr r)
  · have hs' : S ⊆ headSphere (redraw H v x) H := by rwa [headSphere_redraw]
    exact (netGame_miss hd hs.hm hr hbad (x:=x) (fun r h => by simp [redraw,h])
      hs.hβ hu hU hs').trans (add_le_add le_rfl hsc)

theorem frozen_bound (hs : NetScales d m δ β L t)
    (hg : GaussianGap v) (hH : (H.card:ℝ) ≤ d * log d ^ 20002) :
    (iid (stdGaussianPi d) m).real {x | redraw H v x ∈ reject H} ≤ exp (-t^2/(2*40^2)) := by
  classical
  let Z := {z | ExceptionalDirection d H z}
  by_cases hz : Z.Nonempty
  · obtain ⟨U,hu,huc,hU⟩ := exists_l2_net Z (fun _ h => h.1.le) hs.hδ
    have ht := (hg H hH).1
    obtain ⟨S,hS,hsc,hsn⟩ := euclidean_net (headSphere v H) zero_lt_one hs.hδ
      (fun _ h => h.1.le)
    obtain ⟨z,hz⟩ := hz
    obtain ⟨B,hB⟩ := ht
    obtain ⟨u,hu',_⟩ := hU z hz
    obtain ⟨C,hC,_⟩ := hsn B hB
    let : Nonempty (U : Set (Fin m → ℝ)) := ⟨⟨u,hu'⟩⟩
    let : Nonempty (S : Set (MatE d)) := ⟨⟨C,hC⟩⟩
    refine frozen_bound_nets hs hg hH (U:=↑U) (fun _ h => hu h) (fun _ h => hU _ h)
      ?_ (S:=↑S) hS (fun _ h => hsn _ h) ?_
    · apply hs.entropy m _ hs.hm
      simpa using huc
    · apply hs.entropy (d^2) _ le_rfl
      simpa only [Index,Fintype.card_prod,Fintype.card_fin,← sq,mul_one,Finset.coe_sort_coe,
        Fintype.card_coe] using hsc
  · have he : {x | redraw H v x ∈ reject H} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hx.2 ?_
      exact fun z hz' => (hz ⟨z,hz'⟩).elim
    rw [he, measureReal_empty]
    exact (exp_pos _).le

end EllipsoidFitting.CriticalCLT.Separator
