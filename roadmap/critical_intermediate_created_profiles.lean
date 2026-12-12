import proof.polynomial.vertical.created.witness
import roadmap.critical_intermediate_scalar_constant

/-! On the full intermediate degree schedule the four-copy signed creation
estimate can discard all marked raw terms of deficit at least five. The
remaining finite sums are evaluated at each original arity and stem depth. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins
  OriginalEstimatesProof Quantitative ProperRecursion HorizontalMPEvolution VerticalTailVariance
open private degreeExponent profile_price_bound from graph.polynomial.vertical.initial_expansion
open private fixed_record sum_record_prices from graph.polynomial.vertical.created_fourth

private theorem absorb_high_price {d N z : ℕ} {v : ℝ} (hdim : 1≤ d) (hz : 5≤ z)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000≤(d:ℝ)^(1/660:ℝ))
    (hv : v*(d:ℝ)^z ≤ 2^(10000*(z+1))*(N:ℝ)^(degreeExponent z)*d) :
    v ≤ (d:ℝ)^(-(2/3:ℝ))*(1/2:ℝ)^(z-5) := by
  let x := (d:ℝ)^(1/660:ℝ)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdim
  have hx10 : (2:ℝ)^10000≤ x := hlarge
  have hx2 : (2:ℝ)≤ x := (show (2:ℝ)≤2^10000 by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 1≤10000)).trans hx10
  have hx : 1≤ x := by linarith only [hx2]
  have hxp := zero_lt_one.trans_le hx
  have hd : x^660=(d:ℝ) := by dsimp [x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hxp3 : x^30=(d:ℝ)^(1/22:ℝ) := by dsimp [x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hroot : x^440=(d:ℝ)^(2/3:ℝ) := by dsimp [x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hd0 : (0:ℝ)< d := lt_of_lt_of_le zero_lt_one hd1
  have he : (z+1)+30*degreeExponent z+660+440+(z-5)≤660*z := by
    dsimp only [degreeExponent];split <;> omega
  have hs : v*(d:ℝ)^z*(x^440*2^(z-5)) ≤ (d:ℝ)^z := by
    calc
      _ ≤ (2^(10000*(z+1))*(N:ℝ)^(degreeExponent z)*d)*(x^440*2^(z-5)) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ (x^(z+1)*(x^30)^(degreeExponent z)*x^660)*(x^440*x^(z-5)) := by
        rw [pow_mul,hd]
        gcongr
        exact hvol.trans_eq hxp3.symm
      _ = x^((z+1)+30*degreeExponent z+660+440+(z-5)) := by simp only [pow_add,pow_mul,mul_assoc]
      _ ≤ x^(660*z) := pow_le_pow_right₀ hx he
      _ = _ := by rw [pow_mul,hd]
  have h := (mul_le_mul_iff_left₀ (pow_pos hd0 z)).mp (show v*(x^440*2^(z-5))*(d:ℝ)^z ≤ 1*(d:ℝ)^z by
    simpa only [one_mul,mul_right_comm v,x] using hs)
  rw [Real.rpow_neg hd0.le,←hroot,one_div,inv_pow,←mul_inv,←one_div]
  exact (le_div_iff₀ (by positivity)).mpr h

private theorem high_profile_budget {d m N : ℕ} (hd : 1≤ d) (hN : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hNm : 2*N≤ m) (hNd : 2*N≤ d)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000≤(d:ℝ)^(1/660:ℝ))
    (Z : Finset ℕ) (hZ : ∀z∈Z,5≤ z) :
    ∑ z∈Z,initialProfileStratum d m N z ≤ 2*(d:ℝ)^(-(2/3:ℝ)) := by
  apply OriginalEstimatesProof.CorePhysical.finite_low_excess_mass_le (by positivity) 5 Z hZ
  intro z hz
  let q := 2*z+59
  let F := (d:ℝ)^(-(2/3:ℝ))*(1/2:ℝ)^(z-5)
  have hq : (0:ℝ)< q := by dsimp [q];positivity
  have hF : 0≤ F := by dsimp only [F];positivity
  have hinner (r c : ℕ) (hr : r< q) (hc : c< q) :
      (∑ M : Membership r c, if InitialProfileValid N z M then initialProfilePrice d m N r c M else 0) ≤ F/(q:ℝ)^2 := by
    have hcard : (Fintype.card (Membership r c):ℝ)=16^(r+c) := by exact_mod_cast ((Nat.card_eq_fintype_card).symm.trans (membership_card r c))
    have hh (M : Membership r c) :
        (if InitialProfileValid N z M then initialProfilePrice d m N r c M else 0) ≤ (F/(q:ℝ)^2)/16^(r+c) := by
      split
      · rename_i hv
        have hb := absorb_high_price hd (hZ z hz) hvol hlarge (profile_price_bound M hd hN hm hm' hNm hNd
          (by dsimp [q] at hr;omega) (by dsimp [q] at hc;omega) hv)
        rw [le_div_iff₀ (by positivity),le_div_iff₀ (sq_pos_of_pos hq)]
        convert hb using 1
        dsimp only [q,F]
        ring
      · positivity
    apply (Finset.sum_le_sum (fun M _ => hh M)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    field_simp
  unfold initialProfileStratum
  apply (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun c hc =>
    hinner r c (Finset.mem_range.mp hr) (Finset.mem_range.mp hc)).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (q:ℝ)*((q:ℝ)*(F/(q:ℝ)^2))=F
  field_simp


private noncomputable def rawDeficit {d m j : ℕ} {f : DerivationTree →₀ ℝ} (x : Raw f j d m) : ℕ :=
  (dimensionDeficit x.2.pattern).toNat

/-- The absolute four-copy marked sum on precisely the three remaining deficits. -/
noncomputable def lowFreshRaw (f : DerivationTree →₀ ℝ) (j d m : ℕ) : ℝ :=
  ∑ k : Fin 4 → Fin 5, if ∀ b,k b≠0 then
    ∑ x : Raw f j d m, if 2 ≤ rawDeficit x ∧ rawDeficit x < 5 then rawTerm k x else 0 else 0

theorem high_raw_sector_of_records {d m j S N : ℕ} {f : DerivationTree →₀ ℝ} {γ : ℝ}
    (hd : 1≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ)) (k : Fin 4 → Fin 5) (covering : ∀x : Raw f j d m,rawTerm k x≠0 →
      ∃P : Record (rawDeficit x) d m, P.Covers N k hj x) :
    (∑ x : Raw f j d m, if 5 ≤ rawDeficit x then rawTerm k x else 0) ≤ 2*(d:ℝ)^(-(2/3:ℝ)) := by
  classical
  let Z := (Finset.univ.image (rawDeficit (d:=d) (m:=m) (j:=j) (f:=f))).filter (fun z => 5 ≤ z)
  let I := Σ z : Z,Record z.val d m
  let cover := fun (P : I) (x : Raw f j d m) => P.2.Covers N k hj x
  let live := fun x : Raw f j d m => 5 ≤ rawDeficit x ∧ rawTerm k x ≠ 0
  have hc (x) (hx : live x) : ∃ P : I, cover P x := by
    obtain ⟨P,hP⟩ := covering x hx.2
    have hz : rawDeficit x ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),hx.1⟩
    exact ⟨⟨⟨_,hz⟩,P⟩,hP⟩
  have hcover := sum_le_cover live cover (rawTerm k) (rawTerm_nonneg k) hc
  calc
    _ = ∑ x : Raw f j d m, if live x then rawTerm k x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : rawTerm k x=0 <;> simp [live,h]
    _ ≤ ∑ P : I, ∑ x : Raw f j d m, if cover P x then rawTerm k x else 0 := by
      convert hcover using 1
      exact Finset.sum_congr rfl (fun x _ => by by_cases hl : live x <;> simp only [hl,ite_true,ite_false])
    _ ≤ ∑ P : I, _ := Finset.sum_le_sum (fun P _ => fixed_record P.2 hd hγ hcal hf hs hv hj hN k)
    _ = ∑ z∈Z,initialProfileStratum d m N z := by rw [Fintype.sum_sigma]; simp_rw [sum_record_prices]; exact Finset.sum_coe_sort Z _
    _ ≤ _ := high_profile_budget hd (by omega) hm hm' hNm hNd hvol hlarge Z (fun _ hz => (Finset.mem_filter.mp hz).2)

private theorem high_raw_sector {d m j S N : ℕ} {f : DerivationTree →₀ ℝ} {γ : ℝ}
    (hd : 1≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ)) (k : Fin 4 → Fin 5) (hk : ∀b,k b≠0) :
    (∑ x : Raw f j d m, if 5 ≤ rawDeficit x then rawTerm k x else 0) ≤ 2*(d:ℝ)^(-(2/3:ℝ)) := by
  apply high_raw_sector_of_records hd hγ hcal hf hs hv hj hN hm hm' hNm hNd hvol hlarge k
  intro x hx
  obtain ⟨_,P,hP⟩ := record_of_source_geometry hj (positive_word_geometry hj hf) hs hN k (fun w p W mark => by
    have h := fresh_dimensionDeficit p k W (fun b => positive_word_geometry hj hf (w b)) mark hk (by decide)
    omega) x hx
  exact ⟨P,hP⟩

private theorem fresh_raw_sub_low {d m j S N : ℕ} {f : DerivationTree →₀ ℝ} {γ : ℝ}
    (hd : 1≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ)) :
    (∑ k : Fin 4 → Fin 5, if ∀ b,k b≠0 then ∑ x : Raw f j d m,rawTerm k x else 0) ≤
      lowFreshRaw f j d m + 5^4*(2*(d:ℝ)^(-(2/3:ℝ))) := by
  let B := 2*(d:ℝ)^(-(2/3:ℝ))
  have hB : 0≤ B := by dsimp [B];positivity
  have he k (hk : ∀ b,k b≠0) : (∑ x : Raw f j d m, rawTerm k x) =
      (∑ x : Raw f j d m, if 2 ≤ rawDeficit x ∧ rawDeficit x<5 then rawTerm k x else 0) +
      ∑ x : Raw f j d m, if 5 ≤ rawDeficit x then rawTerm k x else 0 := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h0 : rawTerm k x=0
    · simp [h0]
    have hpos := positive_word_geometry hj hf
    have h2 : 2 ≤ rawDeficit x := (record_of_source_geometry hj hpos hs hN k (fun w p W mark => by
      have h := fresh_dimensionDeficit p k W (fun b => hpos (w b)) mark hk (by decide)
      omega) x h0).1
    by_cases h : rawDeficit x < 5 <;> simp [h,h2,le_of_not_gt,not_le_of_gt]
  unfold lowFreshRaw
  rw [show (5:ℝ)^4*(2*(d:ℝ)^(-(2/3:ℝ))) = ∑ _k : Fin 4 → Fin 5, B by norm_num [B], ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hk
  · rw [he k hk]
    exact add_le_add_right (high_raw_sector hd hγ hcal hf hs hv hj hN hm hm' hNm hNd hvol hlarge k hk) _
  · simpa only [zero_add] using hB

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalTailVariance
  InitialRootedWick.SourcePins HorizontalSpaceSupport VerticalLongNormalOccupied MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect FreshBoundaryCovariance RemainingScaffold.RadialCoefficientTransfer

/-- The original horizontal word at depth zero and its actual encoded stem at
each positive depth, restricted only by the marked trace deficit. -/
noncomputable def lowFreshAt (f : DerivationTree →₀ ℝ) (j : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, d, m => lowFreshRaw f j d m
  | n+1, d, m => lowFreshRaw (stemWordInput f j n) 1 d m

private theorem created_stem_chain_low {d m S N : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (j l : ℕ) (hj : 2 ≤ j) (hN : 2*(j*S+l)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ)) :
    (∫v : Fin m → Fin d → ℝ, ‖principalCreatedSource (properHorizontalChain f j) v l‖^4 ∂gaussianSample d m) ≤ 2^4*(lowFreshAt f j l d m + 5^4*(2*(d:ℝ)^(-(2/3):ℝ))) := by
  let H := properHorizontalChain f j
  let p := boundarySourceDepth l
  have hg := horizontalSpace_support (properHorizontalChain_mem_horizontalSpace f j hf hj)
  have hr := sourceMap_degreeFourRows H hg p
  have hc (τ : FramedShape) (hτ : τ∈(sourceMap H p).support) : τ.RegularColumns := by
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
    have hh := InitialRootedWick.horizontal_source_regularColumns (hg _ hσ)
    cases p with
    | none => exact hh
    | some n => exact FramedShape.stem_regularColumns n (FramedShape.wrap_regularColumns hh)
  have he (v : Fin m → Fin d → ℝ) :
      ‖principalCreatedSource (properHorizontalChain f j) v l‖=‖freshCreatedLinear v (sourceMap H p)‖ := by
    rw [freshCreatedLinear_eq_eval _ _ hr hc]
    simp only [principalCreatedSource,stemSourcePolynomial_eq_sourceMap,map_neg,norm_neg,H,p]
  simp_rw [he]
  have bound (g : DerivationTree →₀ ℝ) (a U : ℕ) (ha : 0< a) (hU : 2*(a*U)+1 ≤ N)
      (hproper : ∀t∈g.support,Cactus.Proper t) (hsize : ∀t∈g.support,t.cost ≤ U) (hmass : orderedMass γ g ≤ 1) :=
    (fresh_chain_le_raw g a d m).trans (mul_le_mul_of_nonneg_left
      (fresh_raw_sub_low hd hγ hcal hproper hsize hmass ha hU hm hm' hNm hNd hvol hlarge) (by norm_num : (0:ℝ) ≤ 2^4))
  cases l with
  | zero =>
    change (∫v : Fin m → Fin d → ℝ,‖freshCreatedLinear v (sourceMap H none)‖^4 ∂gaussianSample d m) ≤ _
    rw [sourceMap_none]
    exact bound f j S (by omega) (by simpa using hN) hf hs hv
  | succ n =>
    change (∫v : Fin m → Fin d → ℝ,‖freshCreatedLinear v (sourceMap (properHorizontalChain f j) (some n))‖^4
      ∂gaussianSample d m) ≤ _
    rw [←stemWordInput_chain f (by omega : 0< j) n]
    exact bound _ 1 (j*S+n+1) (by decide) (by simpa [Nat.add_assoc] using hN)
      (stemWordInput_proper f hj hf n) (stemWordInput_cost f j n S hs) (stemWordInput_mass_le hγ hu f hv j n)

/-- Fourth-moment aggregation with the actual absolute coefficient mass. -/
theorem signedCreated_fourth_low_of_abs_sum {d m D S L N : ℕ} (hd : 1 ≤ d) {γ B : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (b : ℕ→ℝ) (hb : (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val), |b j.val|) ≤ B) (hN : 2*(D*S+L)+1 ≤ N)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ))
    {Q : ℝ} (hQ : 0 ≤ Q) (hlow : ∀ j, 2 ≤ j → j ≤ D → ∀ l ≤ L, lowFreshAt f j l d m ≤ Q) :
    (∫v : Fin m → Fin d → ℝ,‖signedCreatedField (properHorizontalPolynomial b D f) v L‖^4 ∂gaussianSample d m) ≤ (L+1:ℝ)^4*(B^4*(2^4*(Q+5^4*(2*(d:ℝ)^(-(2/3):ℝ))))) := by
  let H := properHorizontalPolynomial b D f
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let A := 2^4*(Q+5^4*(2*(d:ℝ)^(-(2/3):ℝ)))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have coord (l : ℕ) (v : Fin m → Fin d → ℝ) (X : FramedCombination) :
      principalCreatedSource X v l = -principalCreatedStemSourceLinear v l X := by
    simp only [principalCreatedSource,principalCreatedStemSourceLinear_apply,map_neg]
  have hI (l : ℕ) (X : FramedCombination) : Integrable (fun v : Fin m → Fin d → ℝ => ‖principalCreatedSource X v l‖^4) (gaussianSample d m) :=
    integrable_polynomial_matrix_norm_pow _ (principalCreatedSource_isPolyFn X l) 4
  have hdepth (l : ℕ) (hl : l ≤ L) :
      (∫v : Fin m → Fin d → ℝ, ‖principalCreatedSource H v l‖^4 ∂gaussianSample d m) ≤ B^4*A := by
    have hlin (v : Fin m → Fin d → ℝ) : principalCreatedSource H v l =
        ∑j∈s,b j.val • principalCreatedSource (properHorizontalChain f j.val) v l := by
      simp only [coord,H,properHorizontalPolynomial,map_sum,map_smul,Finset.sum_neg_distrib,smul_neg,s]
    simp_rw [hlin]
    apply integral_weighted_matrix_fourth_le s (fun j => b j.val) _ hA
    · exact hb
    · exact fun j _ => hI l _
    · intro j hj
      have hn : j.val*S+l ≤ D*S+L := Nat.add_le_add (Nat.mul_le_mul_right S (by omega : j.val ≤ D)) hl
      apply (created_stem_chain_low hd hγ hu hcal f hf hs hv j l (Finset.mem_filter.mp hj).2 (by omega)
        hm hm' hNm hNd hvol hlarge).trans
      exact mul_le_mul_of_nonneg_left (add_le_add_left (hlow j (Finset.mem_filter.mp hj).2 (by omega) l hl) _) (by norm_num)
  simp only [signedCreatedField,←sum_principalCreatedSource_eq_jointCreated_finite_signed_stem]
  apply integral_weighted_matrix_fourth_le _ _ _ (mul_nonneg (by positivity : 0 ≤ B^4) hA)
  · simp
  · exact fun l _ => hI l H
  · exact fun l hl => hdepth l (by have := Finset.mem_range.mp hl; omega)

theorem signedCreated_fourth_low {d m D S L N : ℕ} (hd : 1 ≤ d) {γ B : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (b : ℕ→ℝ) (hB : 0 ≤ B) (hb : ∀j,|b j| ≤ B) (hN : 2*(D*S+L)+1 ≤ N)
    (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ) ≤ (d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ))
    {Q : ℝ} (hQ : 0 ≤ Q) (hlow : ∀ j, 2 ≤ j → j ≤ D → ∀ l ≤ L, lowFreshAt f j l d m ≤ Q) :
    (∫v : Fin m → Fin d → ℝ,‖signedCreatedField (properHorizontalPolynomial b D f) v L‖^4 ∂gaussianSample d m) ≤ (L+1:ℝ)^4*(((D+1:ℝ)*B)^4*(2^4*(Q+5^4*(2*(d:ℝ)^(-(2/3):ℝ))))) := by
  apply signedCreated_fourth_low_of_abs_sum hd hγ hu hcal f hf hs hv b _ hN hm hm' hNm hNd hvol hlarge hQ hlow
  calc
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val), B :=
      Finset.sum_le_sum fun j _ => hb j.val
    _ ≤ ∑ _j : Fin (D+1), B := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => hB)
    _ = _ := by simp

end EllipsoidFitting.Quantitative.polynomialWitness

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  RemainingScaffold Quantitative.polynomialWitness VerticalTailVariance

/-- The largest residual finite marked sum over the actual nonlinear arities
and all stem depths, with zero at the unused linear and constant modes. -/
noncomputable def createdLowDeficitMaximum (f : DerivationTree →₀ ℝ) (D L d m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : Fin (D+1) × Fin (L+1) =>
    if 2 ≤ u.1.val then lowFreshAt f u.1.val u.2.val d m else 0)

/-- The unrestricted source volume fits in the fourth-moment table at small degree. -/
theorem calibrated_created_profile_dimensions {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop,
      let D := 12*degree ε d+2
      let S := (witness hε hu).size d
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      let N := 2*(D*S+L)+1
      2*N ≤ d ∧ (N:ℝ) ≤ (d:ℝ)^(1/22:ℝ) ∧ (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ) := by
  let C : ℝ := 45*(witnessCutoff+1)+10
  have hC : 0 ≤ C := by dsimp [C];linarith only [witnessCutoff_pos]
  have hlim {u : ℝ} (h : 0 < u) := (tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    (hlim (by norm_num : (0:ℝ)<1/22-2/45)).eventually_ge_atTop (8*C),
    (hlim (by norm_num : (0:ℝ)<1-1/22)).eventually_ge_atTop 2,
    (hlim (by norm_num : (0:ℝ)<1/660)).eventually_ge_atTop ((2:ℝ)^10000)] with
    d hdata hk hcap h8 h2 hlarge D S L N
  let k : ℝ := degree ε d
  let V := 3*(D*S)+1
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hdata.1
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hdata.1
  have hK : k ≤ 2*(d:ℝ)^(1/45:ℝ) := (degree_bounds hu hdata.1).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hκ) (by norm_num))
  obtain ⟨hD,hL,_,hV⟩ := calibrated_coordinate_dimensions hε hu hk hcap.2.2
  change (D:ℝ)+1 ≤ 15*k at hD
  change (L:ℝ)+1 ≤ 2*k at hL
  change (V:ℝ)+L+2 ≤ C*k^2 at hV
  have hNk : (N:ℝ) ≤ 2*C*k^2 := by
    calc _ ≤ 2*((V:ℝ)+L+2) := by dsimp only [N,V];push_cast;linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg S)]
         _ ≤ _ := (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hN : (N:ℝ) ≤ (d:ℝ)^(1/22:ℝ) := calc
    _ ≤ 2*C*(2*(d:ℝ)^(1/45:ℝ))^2 := hNk.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hK _) (by positivity))
    _ = (8*C)*(d:ℝ)^(2/45:ℝ) := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le];norm_num;ring
    _ ≤ (d:ℝ)^(1/22-2/45:ℝ)*(d:ℝ)^(2/45:ℝ) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0];norm_num
  have hNd : 2*N ≤ d := by
    have h : 2*(N:ℝ) ≤ d := (mul_le_mul h2 hN (Nat.cast_nonneg _) (by positivity)).trans_eq (by
      change (d:ℝ)^(1-1/22:ℝ)*(d:ℝ)^(1/22:ℝ) = _
      rw [←Real.rpow_add hd0];norm_num)
    exact_mod_cast h
  exact ⟨hNd,hN,hlarge⟩

/-- At every degree up to d^(1/45) the complete fourth moment is bounded by
the explicit deficit-two-through-four sums plus an unconditional d^(-22/45)
term for all larger deficits, including arity and depth aggregation. -/
theorem calibrated_created_fourth_low_deficits {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop,
      let f := retainedWith ε c (witness hε hu).size d
      let D := 12*degree ε d+2
      let L := ⌈1280*Real.log (d:ℝ)⌉₊
      (∫ v : Fin (m d) → Fin d → ℝ, ‖signedCreatedField (source ε c (witness hε hu).size d) v L‖^4
        ∂gaussianSample d (m d)) ≤
        A*((d:ℝ)^(8/45:ℝ)*createdLowDeficitMaximum f D L d (m d) + (d:ℝ)^(-(22/45:ℝ))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let A : ℝ := 2^4*75^4*2^4*2^8
  let B : ℝ := 5^4*2
  refine ⟨A*B,by dsimp [A,B];positivity,?_⟩
  filter_upwards [ha.aspect_range, feedback_dimensions ha, ProfileEscape.calibrated_profile_inputs hε hu fam,
    calibrated_created_profile_dimensions hε hu hκ fam, (degree_tendsto hu).eventually_ge_atTop 1,
    eventually_cap_near_optimal (κ:=1280) hu (by norm_num)] with d hg hdim hdata ⟨hNd,hN,hlarge⟩ hk hcap f D L
  let k : ℝ := degree ε d
  let S := (witness hε hu).size d
  let N := 2*(D*S+L)+1
  let Q := createdLowDeficitMaximum f D L d (m d)
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hdata.1
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hdata.1
  have hK : k ≤ 2*(d:ℝ)^(1/45:ℝ) := (degree_bounds hu hdata.1).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hκ) (by norm_num))
  obtain ⟨hD,hL,_,_⟩ := calibrated_coordinate_dimensions hε hu hk hcap.2.2
  change (D:ℝ)+1 ≤ 15*k at hD
  change (L:ℝ)+1 ≤ 2*k at hL
  let F := fun u : Fin (D+1) × Fin (L+1) => if 2 ≤ u.1.val then lowFreshAt f u.1.val u.2.val d (m d) else 0
  have hs (u : Fin (D+1) × Fin (L+1)) : F u ≤ Q := Finset.le_sup' F (Finset.mem_univ u)
  have hQ : 0 ≤ Q := by simpa only [F,Fin.val_zero,show ¬ 2 ≤ 0 by decide,ite_false] using hs (0,0)
  have hlow j (hj : 2 ≤ j) (hjD : j ≤ D) l (hl : l ≤ L) : lowFreshAt f j l d (m d) ≤ Q := by
    simpa only [F,hj,ite_true] using hs (⟨j,by omega⟩,⟨l,by omega⟩)
  have hmom := signedCreated_fourth_low (D:=D) (S:=S) (L:=L) hdata.1 (γ:=aspect d (m d))
    (by unfold aspect; positivity) (hg.2.trans (by norm_num)) (by unfold aspect;exact le_of_eq (by ring))
    f hdata.2.2.2.1 hdata.2.2.2.2.1 hdata.2.2.2.2.2.1
    (activationCoefficients (degree ε d)) (by norm_num : (0:ℝ)≤5) (activationCoefficients_abs_le _)
    (le_refl N) hdata.2.1 hdim.2.1 (hNd.trans hdata.2.2.1) hNd hN hlarge hQ hlow
  apply hmom.trans
  let p := (d:ℝ)^(1/45:ℝ)
  let u := (d:ℝ)^(-(2/3:ℝ))
  have hprice := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 8)
    (show 0 ≤ Q+B*u by dsimp [B,u];positivity)
  have hterm : 0 ≤ Q + 5^4*(2*(d:ℝ)^(-(2/3:ℝ))) := by positivity
  calc
    _ ≤ (2*k)^4*(((15*k)*5)^4*(2^4*(Q+5^4*(2*u)))) := by dsimp only [u]; gcongr
    _ = (2^4*75^4*2^4)*(k^8*(Q+B*u)) := by dsimp only [B];ring
    _ ≤ (2^4*75^4*2^4)*((2*p)^8*(Q+B*u)) := mul_le_mul_of_nonneg_left hprice (by norm_num)
    _ = A*((d:ℝ)^(8/45:ℝ)*Q+B*(d:ℝ)^(-(22/45:ℝ))) := by
      have h8 : p^8 = (d:ℝ)^(8/45:ℝ) := by dsimp only [p];rw [←Real.rpow_mul_natCast hd0.le];norm_num
      have he : p^8*u = (d:ℝ)^(-(22/45:ℝ)) := by rw [h8];dsimp only [u];rw [←Real.rpow_add hd0];norm_num
      rw [←he,←h8];dsimp only [A];ring
    _ ≤ _ := by
      change A*(_*Q+B*_) ≤ A*B*(_*Q+_)
      have h := mul_nonneg (Real.rpow_nonneg hd0.le (8/45:ℝ)) hQ
      dsimp only [A,B]
      linarith only [h]

end EllipsoidFitting.Roadmap.VerticalPolynomial
