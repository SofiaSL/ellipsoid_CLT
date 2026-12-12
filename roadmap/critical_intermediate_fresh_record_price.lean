import roadmap.critical_pinned_word_boundaries
import graph.polynomial.vertical.created_fourth

/-! At deficit at most four the fresh record uses its actual pinned
physical Fourier energy. Recovering the two boundary orientations
leaves one word-volume choice for each prescribed pin. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open HorizontalPins Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private degreeExponent profile_price_bound from graph.polynomial.vertical.initial_expansion
open private recordPrice from graph.polynomial.vertical.created_fourth

/-- Fixed numerical factor in the bounded-deficit profile price at reference
volume 256. -/
def lowProfileConstant : ℝ := 2^50000*(256:ℝ)^67

/-- For bounded deficit the reference volume is dimension independent. The
production profile inventory therefore retains its full dimensional price. -/
theorem low_stratum_scaled_le {d m z : ℕ} (hz : 2 ≤ z) (hu : z ≤ 4)
    (hd : 512 ≤ d) (hm : 512 ≤ m) (hlo : d^2 ≤ 8*m) (hhi : m ≤ d^2) :
    initialProfileStratum d m 256 z * (d:ℝ)^z ≤ lowProfileConstant*d := by
  let F := lowProfileConstant*d/(d:ℝ)^z
  let q := 2*z+59
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0< d by omega)
  have hq : 0 < (q:ℝ) := by dsimp [q];positivity
  have hF : 0 ≤ F := by dsimp only [F,lowProfileConstant];positivity
  have hp (r c : ℕ) (hr : r < q) (hc : c < q) (M : Membership r c) (hv : InitialProfileValid 256 z M) :
      ((q:ℝ)^2*16^(r+c)*initialProfilePrice d m 256 r c M) ≤ F := by
    apply (le_div_iff₀ (pow_pos hd0 _)).mpr
    have hh := profile_price_bound M (by omega : 1≤ d) (by decide : 1≤256) hlo hhi hm hd
      (by dsimp [q] at hr;omega) (by dsimp [q] at hc;omega) hv
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ hd0.le
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ (by norm_num) ?_)
      (by positivity) (by positivity)
    dsimp only [degreeExponent]
    rw [ite_eq_left (by omega)]
    omega
  have hinner (r c : ℕ) (hr : r< q) (hc : c< q) :
      (∑ M : Membership r c,if InitialProfileValid 256 z M then initialProfilePrice d m 256 r c M else 0) ≤ F/(q:ℝ)^2 := by
    have hh (M : Membership r c) : (if InitialProfileValid 256 z M then initialProfilePrice d m 256 r c M else 0) ≤
        F/(q:ℝ)^2/16^(r+c) := by
      split
      · next hv =>
        rw [le_div_iff₀ (by positivity),le_div_iff₀ (sq_pos_of_pos hq)]
        exact (le_of_eq (by ring)).trans (hp r c hr hc M hv)
      · positivity
    apply (Finset.sum_le_sum fun M _ => hh M).trans_eq
    have hcM : (Fintype.card (Membership r c):ℝ)=16^(r+c) := by exact_mod_cast ((Nat.card_eq_fintype_card).symm.trans (membership_card r c))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcM]
    field_simp
  apply (le_div_iff₀ (pow_pos hd0 _)).mp
  change initialProfileStratum d m 256 z ≤ F
  unfold initialProfileStratum
  apply (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun c hc =>
    hinner r c (Finset.mem_range.mp hr) (Finset.mem_range.mp hc)).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (q:ℝ)*((q:ℝ)*(F/(q:ℝ)^2))=F
  field_simp

private theorem sharp_kernel_row {d m j a b S N : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1) (hj : 0< j) (hN : 2*(j*S)+1 ≤ N)
    (pr : Fin a ↪ Fin m) (pc : Fin b ↪ Fin d) :
    4^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins pr pc),(horizontalWordKernel f hj F)^2) ≤
      (2*(N:ℝ)^(a+b))*sourceSquare 4 d m 256 a b := by
  have hr := Fintype.card_le_of_embedding pr
  have hc := Fintype.card_le_of_embedding pc
  simp only [Fintype.card_fin] at hr hc
  let P := (m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)
  have hP : 0< P := mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hr) (by exact_mod_cast Nat.descFactorial_pos.mpr hc)
  let W := ∑ F ∈ Finset.univ.filter (UsesPins pr pc),(horizontalWordKernel f hj F)^2
  have hh := pinned_word_kernel_two_boundaries hd hγ hcal hj f hf hs hv pr pc
  have h' : P*W ≤ (N:ℝ)^(a+b)*(4*d) := by
    apply (by simpa only [P,W,horizontalWordKernel,Nat.cast_mul] using hh : P*W ≤ _).trans
    rw [pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ha : (j:ℝ)*S ≤ N := by exact_mod_cast (show j*S ≤ N by omega)
    have hb : ((2*(j*S)+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hN
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha _) (pow_le_pow_left₀ (by positivity) hb _)
      (by positivity) (by positivity)
  have hw : W ≤ (N:ℝ)^(a+b)*(4*d)/P := (le_div_iff₀ hP).mpr (by simpa only [mul_comm W] using h')
  apply (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 4^(1+4*a+2*b))).trans
  calc _ = (2*(N:ℝ)^(a+b)) * (4^(1+4*a+2*b)*(2*d)/P) := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         unfold sourceSquare
         apply div_le_div_of_nonneg_right _ hP.le
         push_cast
         have h256 : (1:ℝ) ≤ 256^(a+b+2) := one_le_pow₀ (by norm_num)
         have hf := mul_le_mul_of_nonneg_left h256 (by positivity : (0:ℝ) ≤ 4^(1+4*a+2*b))
         rw [mul_one] at hf
         exact mul_le_mul_of_nonneg_right hf (by positivity)

private theorem sharp_profile_kernel {d m j S N B : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1) (hj : 0< j) (hN : 2*(j*S)+1 ≤ N)
    {A C : Fin 4 → ℕ} (pr : ∀u,Fin (A u) ↪ Fin m) (pc : ∀u,Fin (C u) ↪ Fin d)
    (E : Fin 4 → FourierIndex d m) (hpins : (∑u,A u)+(∑u,C u) ≤ 2*B) :
    profileMass pr pc E (fun u => 1+4*A u+2*C u) (fun _ => horizontalWordKernel f hj) ≤
      (4*(N:ℝ)^B) * Real.sqrt (∏u,sourceSquare 4 d m 256 (A u) (C u)) := by
  apply (profileMass_le_sqrt _ _ _ _ _ (fun _ => word_kernel_nonneg hj f)).trans
  rw [←Real.sqrt_sq (show 0≤4*(N:ℝ)^B by positivity),←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  let F := fun u => sourceSquare 4 d m 256 (A u) (C u)
  have hF : 0 ≤ ∏u,F u := Finset.prod_nonneg (fun _ _ => by dsimp [F,sourceSquare];positivity)
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
    (f:=fun u => 4^(1+4*A u+2*C u)*(∑ Z ∈ Finset.univ.filter (UsesPins (pr u) (pc u)),(horizontalWordKernel f hj Z)^2))
    (fun u _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun u _ => sharp_kernel_row hd hγ hcal f hf hs hv hj hN (pr u) (pc u))
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  apply hh.trans
  change (∏u : Fin 4,(2*(N:ℝ)^(A u+C u))*F u) ≤ _ * (∏u,F u)
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ hF
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,mul_pow,←pow_mul]
  norm_num
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1≤ N by omega)) (by omega)

/-- A physical four-copy kernel estimate transfers to the corresponding
finite sum on a single record at the constant reference volume. -/
theorem fixed_record_sum_at_kernel {d m j N z : ℕ} {f : DerivationTree →₀ ℝ} {Y : ℝ}
    (hj : 0< j) (k : Fin 4 → Fin 5) (hz : z ≤ 4) (P : Record z d m) (hY : 0≤ Y)
    (hk : profileMass (rowPin P.M P.rs) (colPin P.M P.cs) (placeTables P.M P.rs P.cs P.T)
      (fun u => 1+4*Fintype.card (Row P.M u)+2*Fintype.card (Col P.M u)) (fun _ => horizontalWordKernel f hj)
      ≤ Y * Real.sqrt (∏u,sourceSquare 4 d m 256 (Fintype.card (Row P.M u)) (Fintype.card (Col P.M u)))) :
    (∑ x : Raw f j d m, if P.Covers N k hj x then rawTerm k x else 0) ≤ Y*recordPrice P 256 := by
  classical
  by_cases h : InitialProfileValid N z P.M
  · let A := Finset.univ.filter (fun x : Raw f j d m => P.Covers N k hj x)
    have hV : InitialProfileValid 256 z P.M := by
      refine ⟨h.1,h.2.1,?_,?_⟩
      · intro u
        have hu := Fintype.card_subtype_le (fun i => u∈P.M.1 i)
        simp only [Fintype.card_fin] at hu
        change Fintype.card (Row P.M u) ≤ 256
        have hr := P.1.isLt
        exact hu.trans (by omega)
      · intro u
        have hu := Fintype.card_subtype_le (fun i => u∈P.M.2 i)
        simp only [Fintype.card_fin] at hu
        have hc := P.2.1.isLt
        exact hu.trans (by omega)
    have hw := fixed_slice_mass hj A P.rs P.cs (rowPin P.M P.rs) (colPin P.M P.cs)
      (placeTables P.M P.rs P.cs P.T) P.B (fun _ hx => (Finset.mem_filter.mp hx).2.2.1)
      (fun _ hx => (Finset.mem_filter.mp hx).2.2.2.1)
    have hfac : 0 ≤ P.factor := by dsimp [Record.factor]; positivity
    rw [←Finset.sum_filter,recordPrice,ite_eq_left hV]
    calc
      _ ≤ ∑ x ∈ A,P.factor*rawFourierWeight hj x := Finset.sum_le_sum (fun _ hx => (Finset.mem_filter.mp hx).2.2.2.2)
      _ = P.factor*(∑x∈A,rawFourierWeight hj x) := (Finset.mul_sum ..).symm
      _ ≤ P.factor*(((P.1.val:ℝ)^4*(P.2.1.val:ℝ)^8)*_) :=
        mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hk (by positivity))) hfac
      _ = _ := by ring
  · have he : (∑ x : Raw f j d m,if P.Covers N k hj x then rawTerm k x else 0)=0 :=
      Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun hc => h hc.1))
    rw [he]
    apply mul_nonneg hY
    unfold recordPrice
    split <;> first | exact le_rfl | exact mul_nonneg (mul_nonneg (by dsimp [Record.factor];positivity) (by positivity)) (Real.sqrt_nonneg _)

/-- A fixed Fourier record costs one volume factor per pair of physical pins. -/
theorem fixed_record_sum_at_incidence {d m j S N z : ℕ} {γ : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 1≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (k : Fin 4 → Fin 5) (hz : z ≤ 4)
    (P : Record z d m) {B : ℕ} (hpins : P.R+(∑u,Fintype.card (Col P.M u)) ≤ 2*B) :
    (∑ x : Raw f j d m,if P.Covers N k hj x then rawTerm k x else 0) ≤
      (4*(N:ℝ)^B)*recordPrice P 256 := by
  apply fixed_record_sum_at_kernel hj k hz P (by positivity)
  exact sharp_profile_kernel hd hγ hcal f hf hs hv hj hN (rowPin P.M P.rs) (colPin P.M P.cs)
    (placeTables P.M P.rs P.cs P.T) hpins

/-- The actual pinned Fourier slice at a bounded deficit is charged at most
3z+9 powers of the *full* physical word volume. -/
theorem fixed_fresh_record_sum_at_low_volume {d m j S N z : ℕ} {γ : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 1≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (k : Fin 4 → Fin 5) (hz : z ≤ 4)
    (P : Record z d m) (hpins : P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*z+18) :
    (∑ x : Raw f j d m,if P.Covers N k hj x then rawTerm k x else 0) ≤
      (4*(N:ℝ)^(3*z+9))*recordPrice P 256 := by
  apply fixed_record_sum_at_incidence hd hγ hcal hf hs hv hj hN k hz P
  omega

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins
