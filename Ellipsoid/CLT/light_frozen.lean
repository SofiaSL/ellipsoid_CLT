import Ellipsoid.CLT.light_game

/-! # Detection with the head held fixed

Paper: Proposition 3.14 (related estimate). Choose the mesh first. Then set the inverse temperature
to a fixed multiple of d and make the allowed coordinate bound small enough
for the simultaneous row comparison. No net for the head values is needed. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open Offset TighterWindow
open private mean_gap miss from Ellipsoid.CLT.light_game

variable {d m : ℕ} {δ R A : ℝ}

/-- The same entropy bound covers the weight net and the matrix net.
Paper: Proposition 3.14 (related estimate). -/
theorem entropy (hd : 0 < d) (hδ : 0 < δ) (hr : R = 1000*(1+2/δ))
    {q N : ℕ} (hq : q ≤ d^2) (hn : (N:ℝ) ≤ (1+2/δ)^q) :
    log N / (R*d) ≤ (d:ℝ)/1000 := by
  subst R
  by_cases h : N = 0
  · simp [h]; positivity
  have hl := log_le_log (by positivity : (0:ℝ) < N) hn
  rw [log_pow] at hl
  have hq' : (q:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity)]
  refine hl.trans ((mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one))
    (Nat.cast_nonneg q)).trans ?_)
  exact (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ 1+2/δ)).trans_eq (by ring)

private theorem transfer_cost (hd : 0 < d) (hr : 0 < R) (ha : A = 6000000000*R^2) :
    5952 * (R*d)^2 * (1/(A*√d)) * (10/√d)^3 * d ≤ (d:ℝ)/1000 := by
  have hd' : (0:ℝ) < d := by positivity
  have h4 : (√(d:ℝ))^4 = (d:ℝ)^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt hd'.le]
  subst A
  field_simp
  rw [h4]
  nlinarith only [sq_nonneg (d:ℝ)]

private theorem coord_bound (hd : 0 < d) (ha : 0 < A)
    {H : Finset (Fin m)} {z : Fin m → ℝ} (hz : z ∈ lightSphere (A^2) d H) (i : Fin m) :
    |z i| ≤ 1/(A*√d) := by
  have hi := hz.2.1 i
  rw [hz.2.2] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,div_pow,one_pow,mul_pow,sq_sqrt (by positivity)]
  exact hi

private lemma budget {D x y z w : ℝ} (h : 0 ≤ D) (hx : x ≤ D/1000)
    (hy : y ≤ D/1000) (hz : z ≤ D/1000) (hw : w ≤ D/1000) :
    D/100 + x + y + z + w ≤ D/25 := by linarith

private theorem frozen_nets (hd : 0 < d) (hm : (m:ℝ) ≤ 3 * (d:ℝ)^2 / 10)
    (hδ : 0 < δ) (hc : δ ≤ 1/1000) (hr : R = 1000*(1+2/δ))
    (ha : A = 6000000000*R^2) (ht : deviation d ≤ (d:ℝ)/1000)
    (hsqrt : 6000*√d ≤ (d:ℝ)/1000)
    {H : Finset (Fin m)} {U : Set (Fin m → ℝ)} [Fintype U] [Nonempty U]
    (hu : U ⊆ lightSphere (A^2) d H)
    (hi : (Fintype.card U:ℝ) ≤ (1+2/δ)^m)
    (v : Fin m → Point d) (hne : (tests v H).Nonempty)
    (hw : 3*(d:ℝ)/5 ≤ gaussWidth (tests v H))
    {S : Set (MatE d)} [Fintype S] [Nonempty S]
    (hS : S ⊆ tests v H) (hn : ∀ B ∈ tests v H, ∃ C ∈ S, ‖B-C‖ ≤ δ)
    (hs : (Fintype.card S:ℝ) ≤ (1+2/δ)^(d^2))
    (hdim : m ≤ d^2) :
    (iid (stdGaussianPi d) m).real
      {x | (∀ i, Soft.Regular (redraw H v x i)) ∧ ¬ Wins (redraw H v x) H U}
        ≤ exp (-(deviation d)^2/(2*40^2)) := by
  have hR : 0 < R := by rw [hr]; positivity
  have hA : 0 < A := by rw [ha]; positivity
  have hβ : 0 < R*d := by positivity
  have hj := entropy hd hδ hr (q:=d^2) le_rfl hs
  have hmean := mean_gap hd hm hβ hδ.le hc (U:=U) (fun _ h => (hu h).2.2)
    (entropy hd hδ hr hdim hi) hne hw (S:=S) hS (fun _ h => hn _ h)
  have hcost := transfer_cost hd hR ha
  have hdev : 0 ≤ deviation d := by unfold deviation; positivity
  have hbudget := (budget (Nat.cast_nonneg d) hj ht hsqrt hcost).trans hmean
  have hb := Soft.game_tail hd hdim hβ (show 0 ≤ 1/(A*√d) by positivity)
    (z:=fun i : U => i.val) (fun i => (hu i.property).2.2)
    (fun i => coord_bound hd hA (hu i.property))
    (S:=S) (fun _ h => (hS h).2.1) (fun _ h => (hS h).2.2.1) hdev
    (u:=(d:ℝ)/100 + log (Fintype.card S) / (R*d))
    hbudget
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hb
  rintro x ⟨hreg,hbad⟩
  refine ⟨?_,miss x hβ (fun _ h => (hu h).1) hS hbad⟩
  intro i
  by_cases h : i ∈ H
  · exact Or.inr fun z => (hu z.property).1 i h
  · exact Or.inl (by simpa only [redraw,ite_eq_right h] using hreg i)

/-- Uniform conditional failure estimate. The test net may depend arbitrarily
on the frozen data. The outer net is chosen independently. Paper: Proposition 3.14 (related estimate). -/
theorem frozen_bound (hd : 0 < d) (hm : (m:ℝ) ≤ 3 * (d:ℝ)^2 / 10)
    (hδ : 0 < δ) (hc : δ ≤ 1/1000) (hr : R = 1000*(1+2/δ))
    (ha : A = 6000000000*R^2) (ht : deviation d ≤ (d:ℝ)/1000)
    (hsqrt : 6000*√d ≤ (d:ℝ)/1000)
    {H : Finset (Fin m)} {U : Set (Fin m → ℝ)} [Fintype U]
    (hu : U ⊆ lightSphere (A^2) d H)
    (hi : (Fintype.card U:ℝ) ≤ (1+2/δ)^m)
    (v : Fin m → Point d) (hne : (tests v H).Nonempty)
    (hw : 3*(d:ℝ)/5 ≤ gaussWidth (tests v H)) :
    (iid (stdGaussianPi d) m).real
      {x | (∀ i, Soft.Regular (redraw H v x i)) ∧ ¬ Wins (redraw H v x) H U}
        ≤ exp (-(deviation d)^2/(2*40^2)) := by
  classical
  by_cases hU : U.Nonempty
  · let : Nonempty U := Set.nonempty_coe_sort.mpr hU
    obtain ⟨S,hS,hs,hn⟩ := euclidean_net (tests v H) zero_lt_one hδ
      (fun _ h => h.1.le)
    have hsn : (S : Set (MatE d)).Nonempty := by
      obtain ⟨B,hB⟩ := hne
      obtain ⟨C,hC,_⟩ := hn B hB
      exact ⟨C,hC⟩
    let : Nonempty (S : Set (MatE d)) := Set.nonempty_coe_sort.mpr hsn
    have hdim : m ≤ d^2 := by
      have hm' : (m:ℝ) ≤ (d:ℝ)^2 := by linarith only [hm,sq_nonneg (d:ℝ)]
      exact_mod_cast hm'
    refine frozen_nets hd hm hδ hc hr ha ht hsqrt hu hi v hne hw
      (S:=↑S) hS (fun _ h => hn _ h) ?_ hdim
    simpa only [Index,Fintype.card_prod,Fintype.card_fin,← sq,mul_one,Finset.coe_sort_coe,
      Fintype.card_coe] using hs
  · have he : {x | (∀ i, Soft.Regular (redraw H v x i)) ∧ ¬ Wins (redraw H v x) H U} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun x hx => hx.2 (fun z hz => (hU ⟨z,hz⟩).elim)
    rw [he, measureReal_empty]
    exact (exp_pos _).le

end EllipsoidFitting.CriticalCLT.Separator.Light
