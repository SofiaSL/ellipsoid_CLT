import roadmap.critical_escape_profiles
import roadmap.critical_pinned_word_prices

/-! # Signed prices for a fixed horizontal profile

Each of the four source trees and four complete tails has its own signed
coefficient function. The estimate retains its exact falling-factorial
pin counts inside the squared word norm. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

/-- The exact nonnegative response assigned to a signed family on one
complete word. Its word-dependent address counts stay inside the sum. -/
noncomputable def signedWordPrice (d m a b j : ℕ) (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (v : (Fin j → f.support) → ℝ) : ℝ :=
  8^(1+4*a+2*b)*((4*d)*∑w : Fin j → f.support,
    ((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ)*
      γ^(∑l,(w l).val.cost)*(v w)^2)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))

/-- The native profiled network with arbitrary signed restrictions on each
source and complete tail is bounded in its actual weighted word measures.
The bounds apply at arbitrary word sizes and pin counts. -/
theorem fixed_profile_signed_word_prices {r c d m n : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (v : (u : ProfileGroup) → (Fin (groupLength n u) → f.support) → ℝ)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    let κ (u : ProfileGroup) (F : FourierIndex d m) := |groupKernel wordShape
      (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F|
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u) κ ≤
      Real.sqrt (∏u,signedWordPrice d m (R u) (C u) (groupLength n u) γ f (v u)) := by
  intro R C κ
  apply (profileMass_le_sqrt _ _ _ _ _ (fun _ _ => abs_nonneg _)).trans (Real.sqrt_le_sqrt _)
  apply Finset.prod_le_prod₀ (fun u _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro u _
  have hr := Fintype.card_le_of_embedding (M.rowPin rs u)
  have hc := Fintype.card_le_of_embedding (M.colPin cs u)
  simp only [Fintype.card_fin] at hr hc
  have hp : 0<(m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hr) (by exact_mod_cast Nat.descFactorial_pos.mpr hc)
  let j := groupLength n u
  have raw := signed_pinned_word_kernel hd hγ hcal (groupLength_pos n u) f hf (v u) (M.rowPin rs u) (M.colPin cs u)
  unfold signedWordPrice
  apply (le_div_iff₀ hp).mpr
  have h8 : (Fintype.card ProfileGroup:ℝ)=8 := by norm_num [ProfileGroup]
  rw [h8,mul_assoc,mul_comm _ ((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [κ,sq_abs,Nat.cast_mul,mul_assoc] using raw

end EllipsoidFitting.Graph.HorizontalPins
