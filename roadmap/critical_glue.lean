import roadmap.critical_glue_fiber_root_count

/-!
# Critical glue

This module collects the following parts, each in its own section:

- `critical_glue_energy_labels`: Summing the tilted row multiplicities at fixed tree costs
- `critical_glue_energy`: Frobenius energies of the actual signed glue branches
- `critical_glue_energy_calibrated`: Shared-row estimates for the two calibrated glue matrices
- `critical_glue_energy_tail`: Operator estimates for high shared-row glue branches
- `critical_glue_energy_good`: Glue sectors at the probability budget of a single location
- `critical_glue_fiber_pinned_count`: Simultaneous root-row and two-endpoint label prices
- `critical_glue_energy_pinned`: Second moments with both external columns and the common sample row fixed
-/

/-! ## `critical_glue_energy_labels` -/

section

/-! # Summing the tilted row multiplicities at fixed tree costs

The shared boundary root is already specified on both trees. Only later
coincident sample rows need two position choices. Every shared row removes
one freely chosen sample label. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem root_count {d m h : ℕ} (t u : DerivationTree) (P : CactusPair t u d m → Prop)
    (hp : ∀ L,P L → L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=h+1) :
    Nat.card {L : CactusPair t u d m // P L}*m^(h+1) ≤
      (m^(t.cost+u.cost)*d^(2*t.cost+2*u.cost+1))*(t.cost*u.cost)^h := by
  rw [Nat.card_eq_fintype_card]
  exact glue_root_label_count t u P hp

theorem tilted_label_sum_scaled {d m H A : ℕ} (hA : 0 < A) (hm : 0 < m) (t u : DerivationTree)
    (P : CactusPair t u d m → Prop) (hP : ∀ L,P L → L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ H+1≤ rowRepeats L)
    (hcard : ∀ q, Nat.card {L : CactusPair t u d m // P L ∧ rowRepeats L=q+1}*A*m^(q+1) ≤
      (m^(t.cost+u.cost)*d^(2*t.cost+2*u.cost+1))*(t.cost*u.cost)^q)
    (hroom : 512*(t.cost:ℝ)*u.cost/m ≤ 1/2) :
    let D := (m:ℝ)^(t.cost+u.cost)*(d:ℝ)^(2*t.cost+2*u.cost+1)
    (∑ L∈Finset.univ.filter P,(512:ℝ)^rowRepeats L) ≤
      2*(D/(A:ℝ))*(512/(m:ℝ))*(512*(t.cost:ℝ)*u.cost/m)^H := by
  intro D
  let E := Finset.univ.filter P
  let x := 512*(t.cost:ℝ)*u.cost/m
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hx : 0≤ x := by dsimp [x]; positivity
  have hD : 0≤ D := by dsimp [D]; positivity
  let I := E.image (fun L => rowRepeats L-(H+1))
  have hsum_half : (∑ r∈I,(1/2:ℝ)^r)≤2 :=
    (summable_geometric_two.sum_le_tsum I (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  have hs (r : ℕ) : (∑ L∈E.filter (fun L => rowRepeats L-(H+1)=r),(512:ℝ)^rowRepeats L) ≤ ((D/(A:ℝ))*(512/(m:ℝ)))*x^H*(1/2:ℝ)^r := by
    let Q (L : CactusPair t u d m) := P L ∧ rowRepeats L-(H+1)=r
    have hcnt (L) (h : Q L) : L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=H+r+1 := by
      have hp := hP L h.1
      exact ⟨hp.1,by have := hp.2; have := h.2; omega⟩
    let T := E.filter (fun L => rowRepeats L-(H+1)=r)
    have hE : T=Finset.univ.filter Q := by ext L; simp [T,E,Q]
    have hall := hcard (H+r)
    have hcast : (T.card:ℝ)*(A:ℝ)*(m:ℝ)^(H+r+1) ≤ D*((t.cost:ℝ)*u.cost)^(H+r) := by
      have he : T = Finset.univ.filter (fun L => P L ∧ rowRepeats L=H+r+1) := by
        ext L
        simp only [T,E,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro hh
          exact ⟨hh.1,(hcnt _ hh).2⟩
        · rintro ⟨hh,hr⟩
          exact ⟨hh,by omega⟩
      rw [he,←Fintype.card_subtype,←Nat.card_eq_fintype_card]
      dsimp only [D]
      exact_mod_cast hall
    have hc : (T.card:ℝ)*(m:ℝ)^(H+r+1) ≤ (D/(A:ℝ))*((t.cost:ℝ)*u.cost)^(H+r) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (show (0:ℝ)< A by exact_mod_cast hA)).mpr
      convert hcast using 1; ring
    calc _ = (T.card:ℝ)*(512:ℝ)^(H+r+1) := by
                apply Eq.trans (Finset.sum_congr rfl (fun L hL => congrArg ((512:ℝ)^·)
                  (hcnt L ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2,(Finset.mem_filter.mp hL).2⟩).2))
                simp [T,E]
         _ = ((T.card:ℝ)*(m:ℝ)^(H+r+1))*(512/(m:ℝ))^(H+r+1) := by rw [div_pow]; field_simp
         _ ≤ ((D/(A:ℝ))*((t.cost:ℝ)*u.cost)^(H+r))*(512/(m:ℝ))^(H+r+1) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
         _ = ((D/(A:ℝ))*(512/(m:ℝ)))*(x^H*x^r) := by
                dsimp only [x]
                rw [←pow_add, pow_succ,div_pow,div_pow]
                simp only [mul_pow]
                ring
         _ ≤ _ := by
                rw [←mul_assoc]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hroom r) (by positivity)
  change (∑ L∈E,(512:ℝ)^rowRepeats L)≤_
  rw [←Finset.sum_fiberwise_of_maps_to (s:=E) (t:=I) (g:=fun L => rowRepeats L-(H+1))
    (fun L hL => Finset.mem_image_of_mem _ hL) (fun L => (512:ℝ)^rowRepeats L)]
  apply (Finset.sum_le_sum (fun i _ => hs i)).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum_half (by positivity : 0≤((D/(A:ℝ))*(512/(m:ℝ)))*x^H)).trans_eq (by ring)

theorem tilted_label_sum {d m H : ℕ} (hm : 0 < m) (t u : DerivationTree)
    (P : CactusPair t u d m → Prop) (hP : ∀ L,P L → L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ H+1≤ rowRepeats L)
    (hroom : 512*(t.cost:ℝ)*u.cost/m ≤ 1/2) :
    let D := (m:ℝ)^(t.cost+u.cost)*(d:ℝ)^(2*t.cost+2*u.cost+1)
    (∑ L∈Finset.univ.filter P,(512:ℝ)^rowRepeats L) ≤
      2*D*(512/(m:ℝ))*(512*(t.cost:ℝ)*u.cost/m)^H := by
  simpa only [Nat.cast_one,div_one] using tilted_label_sum_scaled (A:=1) (by decide) hm t u P hP
    (fun q => by simpa only [mul_one] using root_count (h:=q) t u _ (fun L h => ⟨(hP L h.1).1,h.2⟩)) hroom

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy` -/

section

/-! # Frobenius energies of the actual signed glue branches

Both tree cost moments are available at the full witness cutoff. The
quadratic branch has bounded glue multiplicity. The contraction can
have dimension-many glue labels; its corresponding factor is retained. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap.FirstFluctuation (root_count)
open private rho tilt from roadmap.critical_glue_fiber_root_count

variable {d m S : ℕ} {γ : ℝ}

noncomputable def glueMultiplicity (d : ℕ) (n : Fin 3) : ℝ := if n=2 then 8 else d

private theorem branch_square_le (f : DerivationTree →₀ ℝ) (z : PairRecord f d m) (h : glueOverlap z)
    (n : Fin 3) (hn : n=0 ∨ n=2) :
    (glueFactor d n)^2*fourierWeight (glueIndex z n) ≤ 2*((Cactus.encode z.1.val).toShape.hermiteNorm d*
      (Cactus.encode z.2.1.val).toShape.hermiteNorm d) := by
  let N := (Cactus.encode z.1.val).toShape.hermiteNorm d*(Cactus.encode z.2.1.val).toShape.hermiteNorm d
  have hN : 0≤ N := by dsimp [N,hermiteNorm]; positivity
  have he := glue_branch_energies z h
  simp_rw [integral_coordinateHermite_sq] at he
  change fourierWeight (glueBranch z h 2)=2*N ∧ (1/(d:ℝ))^2*fourierWeight (glueBranch z h 0)=N at he
  rcases hn with rfl|rfl
  · simp only [glueFactor,ite_true,glueIndex,dite_eq_left h,he.2]
    change N≤2*N
    linarith only [hN]
  · simpa only [glueFactor,show (2:Fin 3)≠0 by decide,ite_false,one_pow,one_mul,glueIndex,dite_eq_left h] using he.1.le

/-- Uniform in every deterministic subfamily. Each of the first two
shared rows can use one cost moment from each tree. Additional rows
through the full cutoff have price at most 512 S²/m. -/
theorem glueSector_priced_energy_le {s j A : ℕ} (hA : 0 < A) {T : ℝ} (hT : 0< T) (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (hS : ∀ t∈f.support,t.cost≤ S) (hroom : 512*(S:ℝ)^2/m≤1/2)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z ∧ s+j+1≤ rowRepeats z.2.2)
    (hcard : ∀ (t u : f.support) q, Nat.card {L : CactusPair t.val u.val d m // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*A*m^(q+1) ≤
      (m^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q)
    (hcost : ∀ z,P z → ((z.1.val.cost:ℝ)^s*(z.2.1.val.cost:ℝ)^s)*T ≤
      (z.1.val.cost:ℝ)^2*(z.2.1.val.cost:ℝ)^2)
    (n : Fin 3) (hn : n=0 ∨ n=2) :
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d m) ≤
      (1048576:ℝ)*glueMultiplicity d n*d*(512/(m:ℝ))^(s+1)*(512*(S:ℝ)^2/m)^j*
        (FiniteForcing.costMoment γ f)^2/T/(A:ℝ) := by
  let U := (512/(m:ℝ))^(s+1)*(512*(S:ℝ)^2/m)^j
  let B := glueMultiplicity d n*32*(2:ℝ)^12
  have hB : 0≤ B := by dsimp [B,glueMultiplicity]; split_ifs <;> positivity
  have count (k : ℕ) (i j : Fin d) (F : FourierIndex d m) :
      (∑ z∈Finset.univ.filter (fun z : PairRecord f d m =>
        ((P z ∧ rowRepeats z.2.2=k) ∧ z.source=i ∧ z.target=j) ∧ glueIndex z n=F),rho z) ≤ B*(256:ℝ)^k := by
    let Q := fun z : PairRecord f d m => P z ∧ rowRepeats z.2.2=k
    have hQ (z) (h : Q z) : glueOverlap z ∧ rowRepeats z.2.2=k := ⟨(hP z h.1).1,h.2⟩
    have he : B*(256:ℝ)^k=glueMultiplicity d n*32*2^(8*k+12) := by
      dsimp only [B]; rw [pow_add,pow_mul]; norm_num; ring
    rw [he]
    rcases hn with rfl|rfl
    · change _≤(d:ℝ)*32*2^(8*k+12)
      apply le_trans _ (glue_contacts_orbit_sum_le 0 f hf Q hQ i j F)
      apply le_of_eq
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [Q,Finset.mem_filter,Finset.mem_univ,true_and]
    · change _≤(8:ℝ)*32*2^(8*k+12)
      apply le_trans _ (glue_quadratic_orbit_sum_le f hf Q hQ i j F)
      apply le_of_eq
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [Q,Finset.mem_filter,Finset.mem_univ,true_and]
  apply (glueSector_tilted_parseval hB f a P n count).trans
  let Y (t : f.support) := γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2
  let C := ((4:ℝ)*d/(A:ℝ))*(U/T)
  have hY : ∑ t,Y t = FiniteForcing.costMoment γ f := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hsum : (∑ z : PairRecord f d m, if P z then
      ((glueFactor d n*a z.1 z.2.1)^2/tilt z)*fourierWeight (glueIndex z n) else 0) ≤
        C*(FiniteForcing.costMoment γ f)^2 := by
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    apply le_trans _ (show (∑ t,∑ u,C*(Y t*Y u))=C*(FiniteForcing.costMoment γ f)^2 by
      simp_rw [←Finset.mul_sum,←Finset.sum_mul,hY]; ring).le
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
    let Q := fun L : CactusPair t.val u.val d m => P ⟨t,u,L⟩
    by_cases hnon : (Finset.univ.filter Q).Nonempty
    swap
    · rw [←Finset.sum_filter]
      have he : Finset.univ.filter Q=∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      change (∑ L∈Finset.univ.filter Q,_)≤_
      rw [he,Finset.sum_empty]
      dsimp only [C,Y,U]; positivity
    obtain ⟨L₀,hL₀⟩ := hnon
    have hcu := (le_div_iff₀ hT).mpr (hcost ⟨t,u,L₀⟩ (Finset.mem_filter.mp hL₀).2)
    let o := orbitPrice t.val*orbitPrice u.val
    let W := (Cactus.encode t.val).toShape.hermiteNorm d*(Cactus.encode u.val).toShape.hermiteNorm d
    let D := (m:ℝ)^(t.val.cost+u.val.cost)*(d:ℝ)^(2*t.val.cost+2*u.val.cost+1)
    let Z (t : f.support) := (Cactus.encode t.val).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode t.val) d m
    let p (t : f.support) := γ^t.val.cost*(f t.val)^2
    let x := 512*(t.val.cost:ℝ)*u.val.cost/m
    have ho : 0< o := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
    have hW : 0≤ W := by dsimp [W,hermiteNorm]; positivity
    have hxS : x ≤ 512*(S:ℝ)^2/m := by
      dsimp only [x]
      rw [mul_assoc,sq (S:ℝ)]
      gcongr
      · exact hS _ t.property
      · exact hS _ u.property
    have hx0 : 0≤ x := by dsimp [x]; positivity
    have hcnt := tilted_label_sum_scaled (H:=s+j) hA hm t.val u.val Q (fun L h => ⟨glue_roots_coincide ⟨t,u,L⟩ (hP _ h).1,(hP _ h).2⟩)
      (hcard t u) (hxS.trans hroom)
    have hZ (w : f.support) : Z w=orbitPrice w.val*γ^w.val.cost := by
      rw [show Z w=_ from encode_norm_mul_backtrackPower w.val hd hcal,orbitPrice,div_pow]; ring
    have hWD : W*D=(d:ℝ)*(Z t*Z u) := by
      dsimp only [W,D,Z,backtrackPowerFactor]
      simp only [Cactus.encode_circles,Nat.add_sub_cancel,FramedShape.toShape_squares,Cactus.encode_squares,pow_add,pow_one]
      ring
    have hnorm : (a t u)^2/o*(Z t*Z u) ≤ p t*p u := by
      rw [hZ,hZ]
      calc _ = (a t u)^2*(γ^t.val.cost*γ^u.val.cost) := by
                 dsimp only [o]; field_simp [(orbitPrice_pos _).ne',(orbitPrice_pos _).ne']
           _ ≤ _ := (mul_le_mul_of_nonneg_right (ha t u) (by positivity)).trans_eq (by dsimp [p]; ring)
    have hprice : (512/(m:ℝ))*x^(s+j) ≤ (U/T)*((t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2) := by
      have hs' : x^s=(512/(m:ℝ))^s*((t.val.cost:ℝ)^s*(u.val.cost:ℝ)^s) := by dsimp only [x]; simp only [div_pow,mul_pow]; ring
      rw [pow_add,hs']
      have h' := mul_le_mul (mul_le_mul_of_nonneg_left hcu (by positivity : 0≤(512/(m:ℝ))^s))
        (pow_le_pow_left₀ hx0 hxS j) (by positivity) (by positivity)
      apply (mul_le_mul_of_nonneg_left h' (by positivity : 0≤512/(m:ℝ))).trans_eq
      dsimp only [U]; rw [pow_succ]; ring
    have h0 : 0≤(a t u)^2/o := div_nonneg (sq_nonneg _) ho.le
    rw [←Finset.sum_filter]
    calc _ ≤ ∑ L∈Finset.univ.filter Q,((a t u)^2/o*(2*W))*((512:ℝ)^rowRepeats L) := by
               refine Finset.sum_le_sum fun L hL => ?_
               let z : PairRecord f d m := ⟨t,u,L⟩
               have hb := branch_square_le f z (hP z (Finset.mem_filter.mp hL).2).1 n hn
               have hmult := mul_le_mul_of_nonneg_left hb (mul_nonneg h0 (by positivity : 0≤(512:ℝ)^rowRepeats L))
               change (glueFactor d n*a t u)^2/(o/(512:ℝ)^rowRepeats L)*fourierWeight (glueIndex z n) ≤ _
               rw [div_div_eq_mul_div]
               change (a t u)^2/o*(512:ℝ)^rowRepeats L*((glueFactor d n)^2*fourierWeight (glueIndex z n)) ≤ _ at hmult
               convert hmult using 1 <;> ring
         _ = ((a t u)^2/o*(2*W))*(∑ L∈Finset.univ.filter Q,(512:ℝ)^rowRepeats L) := (Finset.mul_sum ..).symm
         _ ≤ ((a t u)^2/o*(2*W))*(2*(D/(A:ℝ))*(512/(m:ℝ))*x^(s+j)) := mul_le_mul_of_nonneg_left hcnt (mul_nonneg h0 (by positivity))
         _ = (4*(d:ℝ)/(A:ℝ))*((a t u)^2/o*(Z t*Z u))*((512/(m:ℝ))*x^(s+j)) := by linear_combination (4/(A:ℝ)*((a t u)^2/o)*(512/(m:ℝ))*x^(s+j)) * hWD
         _ ≤ (4*(d:ℝ)/(A:ℝ))*(p t*p u)*((U/T)*((t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2)) :=
               mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by positivity)) hprice (by positivity) (by dsimp [p]; positivity)
         _ = _ := by dsimp [C,Y,p]; ring
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤2*B)).trans_eq
  dsimp only [B,C,U]
  ring

theorem glueSector_cost_energy_le {s j : ℕ} {T : ℝ} (hT : 0< T) (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (hS : ∀ t∈f.support,t.cost≤ S) (hroom : 512*(S:ℝ)^2/m≤1/2)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z ∧ s+j+1≤ rowRepeats z.2.2)
    (hcost : ∀ z,P z → ((z.1.val.cost:ℝ)^s*(z.2.1.val.cost:ℝ)^s)*T ≤
      (z.1.val.cost:ℝ)^2*(z.2.1.val.cost:ℝ)^2)
    (n : Fin 3) (hn : n=0 ∨ n=2) :
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d m) ≤
      (1048576:ℝ)*glueMultiplicity d n*d*(512/(m:ℝ))^(s+1)*(512*(S:ℝ)^2/m)^j*
        (FiniteForcing.costMoment γ f)^2/T := by
  have hc (t u : f.support) (q : ℕ) : Nat.card {L : CactusPair t.val u.val d m // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*1*m^(q+1) ≤
      (m^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q := by
    rw [mul_one]
    apply root_count
    exact fun L h => ⟨glue_roots_coincide ⟨t,u,L⟩ (hP _ h.1).1,h.2⟩
  simpa only [Nat.cast_one,div_one] using glueSector_priced_energy_le (A:=1) (by decide) hT hd hm hg hcal f hf hS hroom a ha P hP hc hcost n hn

theorem glueSector_energy_le {s j : ℕ} (hs : s≤2) (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (hS : ∀ t∈f.support,t.cost≤ S) (hroom : 512*(S:ℝ)^2/m≤1/2)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z ∧ s+j+1≤ rowRepeats z.2.2)
    (n : Fin 3) (hn : n=0 ∨ n=2) :
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d m) ≤
      (1048576:ℝ)*glueMultiplicity d n*d*(512/(m:ℝ))^(s+1)*(512*(S:ℝ)^2/m)^j*
        (FiniteForcing.costMoment γ f)^2
    := by
  have hh (z : PairRecord f d m) (_ : P z) : ((z.1.val.cost:ℝ)^s*(z.2.1.val.cost:ℝ)^s)*1 ≤
      (z.1.val.cost:ℝ)^2*(z.2.1.val.cost:ℝ)^2 := by
    rw [mul_one]
    apply mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast z.1.val.cost_pos) hs)
      (pow_le_pow_right₀ (by exact_mod_cast z.2.1.val.cost_pos) hs) <;> positivity
  simpa only [div_one] using (glueSector_cost_energy_le (s:=s) (j:=j) (T:=1) (by norm_num) hd hm hg hcal f hf hS hroom a ha P hP hh n hn)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy_calibrated` -/

section

/-! # Shared-row estimates for the two calibrated glue matrices

The variance-weighted contracted field includes all choices of the erased
glue. This costs one more dimension than the visible quadratic branch.
The inequalities hold for arbitrary deterministic subfamilies, including
masks that depend on both tree costs. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap.FirstFluctuation (root_count)
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

abbrev CalibratedGlueEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (e : ℕ) : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2) →
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d (m d)) ≤ C/(d:ℝ)^e

abbrev CalibratedGlueCostEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (e c : ℕ) : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    0< T → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ T ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d (m d)) ≤ C/((d:ℝ)^e*T^c)

abbrev CalibratedGluePricedEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (e c : ℕ) : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (A : ℕ) (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    0 < A → 0< T → (∀ (t u : f.support) q, Nat.card {L : CactusPair t.val u.val d (m d) // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*A*(m d)^(q+1) ≤
      ((m d)^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q) → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ T ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d (m d)) ≤ C/((d:ℝ)^e*T^c)/(A:ℝ)

theorem calibrated_priced_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {s j e : ℕ} (hcost : s≤2) {n : Fin 3} (hn : n=0 ∨ n=2)
    (he : (if n=2 then 1 else 2)+e=2*(s+1)+j) :
    CalibratedGluePricedEnergy hε hu m b (s+j+1) n e (2-s) := by
  let C := (1048576:ℝ)*8*4096^(s+1)*300000000^2
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [witness_contact_sample_lower hε hu fam,witness_pair_columns hε hu,
    calibrated_backtrack_inputs hε hu hs fam,hlim.eventually_ge_atTop 4096,eventually_ge_atTop (2:ℕ)]
    with d hm2 hcol ⟨hd,hm,hb,_,_,hM⟩ hbig h2 f A T a P hA hT hcard ha hP
  let S := (witness hε hu).size d
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  let w := (if n=2 then 1 else 2 : ℕ)
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hm0 : 0<(m d:ℝ) := by exact_mod_cast hd.trans_le hm
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hM0 : 0≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hsiz : (S:ℝ)^2≤(d:ℝ)^(1/2:ℝ) := by
    apply le_trans _ hcol
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    linarith only [Nat.cast_nonneg (α:=ℝ) S]
  have ha₁ : 512/(m d:ℝ) ≤ 4096/(d:ℝ)^2 := by
    apply (div_le_div_iff₀ hm0 (by positivity)).mpr
    linarith only [hm2]
  have ha₂ : 512*(S:ℝ)^2/(m d:ℝ) ≤ 1/(d:ℝ) := by
    have h := mul_le_mul (show (4096:ℝ)≤(d:ℝ)^(1/2:ℝ) from hbig) hsiz
      (sq_nonneg _) (Real.rpow_nonneg hd0.le _)
    rw [←Real.rpow_add hd0,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at h
    apply (div_le_div_iff₀ hm0 hd0).mpr
    linarith only [mul_le_mul_of_nonneg_right h hd0.le,hm2]
  have hroom := ha₂.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by exact_mod_cast h2))
  have hmul : glueMultiplicity d n*(d:ℝ)≤8*(d:ℝ)^w := by
    by_cases hh : n=2
    · simp [glueMultiplicity,w,hh]
    · simp only [glueMultiplicity,w,hh,ite_false]
      nlinarith only [sq_nonneg (d:ℝ)]
  have hpin (z : PairRecord f d (m d)) (hz : P z) :
      ((z.1.val.cost:ℝ)^s*(z.2.1.val.cost:ℝ)^s)*T^(2-s) ≤
        (z.1.val.cost:ℝ)^2*(z.2.1.val.cost:ℝ)^2 := by
    have hl : 1≤(z.1.val.cost:ℝ) := by exact_mod_cast z.1.val.cost_pos
    have hr : 1≤(z.2.1.val.cost:ℝ) := by exact_mod_cast z.2.1.val.cost_pos
    have hm' : T≤(z.1.val.cost:ℝ)*(z.2.1.val.cost:ℝ) :=
      (hP z hz).2.2.trans (max_le (le_mul_of_one_le_right (by positivity) hr) (le_mul_of_one_le_left (by positivity) hl))
    rw [←mul_pow,←mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hm' (2-s)) (by positivity)).trans_eq
      (by rw [←pow_add,show s+(2-s)=2 by omega])
  have hx := glueSector_priced_energy_le (s:=s) (j:=j) hA (pow_pos hT (2-s)) hd (hd.trans_le hm) hg hcal f
    (retained_support_proper _ _ _ _ hb) (fun _ h => retained_support_cost _ _ _ _ _ h)
    hroom a ha P (fun z hz => ⟨(hP z hz).1,(hP z hz).2.1⟩) hcard hpin n hn
  apply hx.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg A)
  rw [←div_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hT.le _)
  have hprod := mul_le_mul (pow_le_pow_left₀ (by positivity) ha₁ (s+1))
    (pow_le_pow_left₀ (by positivity) ha₂ j) (by positivity) (by positivity)
  have hcmp := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ)≤1048576))
    hprod (by positivity) (by positivity)) (pow_le_pow_left₀ hM0 hM 2) (by positivity) (by positivity)
  calc _ = (1048576*(glueMultiplicity d n*(d:ℝ)))*((512/(m d:ℝ))^(s+1)*(512*(S:ℝ)^2/m d)^j)*M^2 := by ring
       _ ≤ _ := hcmp.trans_eq (by
         dsimp only [C]
         rw [div_pow,div_pow,one_pow]
         have he' : (d:ℝ)^w*(d:ℝ)^e = ((d:ℝ)^2)^(s+1)*(d:ℝ)^j := by
           rw [←pow_add,←pow_mul,←pow_add,show w+e=2*(s+1)+j from he]
         field_simp
         linear_combination he')

private theorem calibrated_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {s j e : ℕ} (hcost : s≤2) {n : Fin 3} (hn : n=0 ∨ n=2)
    (he : (if n=2 then 1 else 2)+e=2*(s+1)+j) :
    CalibratedGlueCostEnergy hε hu m b (s+j+1) n e (2-s) := by
  obtain ⟨C,hC,hd⟩ := calibrated_priced_energy hε hu hs fam hcost hn he
  refine ⟨C,hC,?_⟩
  filter_upwards [hd] with d h f T a P hT ha hp
  have hcard (t u : f.support) (q : ℕ) : Nat.card {L : CactusPair t.val u.val d (m d) // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*1*(m d)^(q+1) ≤
      ((m d)^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q := by
    rw [mul_one]
    apply root_count
    exact fun L h => ⟨glue_roots_coincide ⟨t,u,L⟩ (hp _ h.1).1,h.2⟩
  simpa only [Nat.cast_one,div_one] using h 1 T a P (by decide) hT hcard ha hp

private theorem calibrated_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {s j e : ℕ} (hcost : s≤2) {n : Fin 3} (hn : n=0 ∨ n=2)
    (he : (if n=2 then 1 else 2)+e=2*(s+1)+j) :
    CalibratedGlueEnergy hε hu m b (s+j+1) n e := by
  obtain ⟨C,hC,hd⟩ := calibrated_cost_energy hε hu hs fam hcost hn he
  refine ⟨C,hC,?_⟩
  filter_upwards [hd] with d h f a P ha hp
  simpa only [one_pow,mul_one] using h 1 a P (by norm_num) ha (fun z hz =>
    ⟨(hp z hz).1,(hp z hz).2,le_max_of_le_left (by exact_mod_cast z.1.val.cost_pos)⟩)

theorem calibrated_contracted_one_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueEnergy hε hu m b 1 0 0 :=
  calibrated_energy (s:=0) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide)

theorem calibrated_contracted_two_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueEnergy hε hu m b 2 0 2 :=
  calibrated_energy (s:=1) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide)

theorem calibrated_contracted_three_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueEnergy hε hu m b 3 0 3 :=
  calibrated_energy (s:=1) (j:=1) hε hu hs fam (by decide) (Or.inl rfl) (by decide)

/-- The shared boundary root needs no pair of tree-position choices. Three
row identifications therefore consume only the two available cost moments. -/
theorem calibrated_contracted_three_energy_fourth {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueEnergy hε hu m b 3 0 4 :=
  calibrated_energy (s:=2) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide)

theorem calibrated_quadratic_one_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueEnergy hε hu m b 1 2 1 :=
  calibrated_energy (s:=0) (j:=0) hε hu hs fam (by decide) (Or.inr rfl) (by decide)

theorem calibrated_quadratic_two_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueEnergy hε hu m b 2 2 3 :=
  calibrated_energy (s:=1) (j:=0) hε hu hs fam (by decide) (Or.inr rfl) (by decide)

theorem calibrated_contracted_one_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueCostEnergy hε hu m b 1 0 0 2 :=
  calibrated_cost_energy (s:=0) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide)

theorem calibrated_contracted_two_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueCostEnergy hε hu m b 2 0 2 1 :=
  calibrated_cost_energy (s:=1) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide)

theorem calibrated_quadratic_one_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedGlueCostEnergy hε hu m b 1 2 1 2 :=
  calibrated_cost_energy (s:=0) (j:=0) hε hu hs fam (by decide) (Or.inr rfl) (by decide)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy_tail` -/

section

/-! # Operator estimates for high shared-row glue branches

The operator norm is bounded by the Frobenius norm on the same sample.
An inverse-cube squared energy budget gives inverse-square probability at
any fixed fraction of the critical radius. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

abbrev CalibratedGlueTail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (η L B : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2) →
    gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖glueSector f a P n v‖} ≤ ENNReal.ofReal (1/(B*(d:ℝ)^2))

theorem calibrated_glue_tail_of_energy {ε : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {H : ℕ} {n : Fin 3} {η L B : ℝ}
    (hη : 0<η) (hL : 0< L) (hB : 0< B) (hE : CalibratedGlueEnergy hε hu m b H n 3) :
    CalibratedGlueTail hε hu m b H n η L B := by
  obtain ⟨C,hC,hE⟩ := hE
  have ht := (tendsto_rpow_atTop (show 0<2*η by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hE,ht.eventually_ge_atTop (C*L^2*B),eventually_ge_atTop (1:ℕ)] with d hE hpow hd f a P ha hP
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hr : 0<(d:ℝ)^(-(1/2:ℝ)+η)/L := by positivity
  apply (glueSector_tail_of_energy f a P n hr (hE a P ha hP)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,div_div,←mul_div_assoc,div_div_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he : (d:ℝ)^3*((d:ℝ)^(-(1/2:ℝ)+η))^2=(d:ℝ)^2*(d:ℝ)^(2*η) := by
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_ofNat (d:ℝ) 3,←Real.rpow_ofNat (d:ℝ) 2,←Real.rpow_add hd0,←Real.rpow_add hd0]
    congr 1; push_cast; ring
  have hb : C*L^2*B≤(d:ℝ)^(2*η) := hpow
  rw [one_mul,he]
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (d:ℝ))]

theorem calibrated_contracted_high_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) : CalibratedGlueTail hε hu m b 3 0 η L B :=
  calibrated_glue_tail_of_energy hη hL hB (calibrated_contracted_three_energy hε hu hs fam)

theorem calibrated_quadratic_high_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) : CalibratedGlueTail hε hu m b 2 2 η L B :=
  calibrated_glue_tail_of_energy hη hL hB (calibrated_quadratic_two_energy hε hu hs fam)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy_good` -/

section

/-! # Glue sectors at the probability budget of a single location

Frobenius energy of order at most the inverse dimension suffices at the
first location for every positive exponent slack. The operator threshold
may be divided by any fixed constant. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem calibrated_glue_weak_tail {ε η L : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {H e : ℕ} {n : Fin 3}
    (hη : 0<η) (hL : 0< L) (he : 1≤ e) (hE : CalibratedGlueEnergy hε hu m b H n e) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖glueSector f a P n v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-η)) := by
  obtain ⟨C,hC,henergy⟩ := hE
  have ht := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [henergy,ht.eventually_ge_atTop (C*L^2),eventually_ge_atTop (1:ℕ)]
    with d henergy hc hd f a P ha hp
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hde : (d:ℝ)≤(d:ℝ)^e := by simpa only [pow_one] using pow_le_pow_right₀ hd1 he
  have hE₁ := (henergy a P ha hp).trans (div_le_div_of_nonneg_left hC hd0 hde)
  apply (glueSector_tail_of_energy f a P n (div_pos (Real.rpow_pos_of_pos hd0 _) hL) hE₁).trans
  apply ENNReal.ofReal_le_ofReal
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  calc C/d/(r/L)^2 = C*L^2/(d*r^2) := by field_simp
       _ ≤ (d:ℝ)^(-η) := by
         apply (div_le_iff₀ (by positivity)).mpr
         apply (show C*L^2≤(d:ℝ)^η from hc).trans_eq
         dsimp only [r]
         rw [←Real.rpow_mul_natCast hd0.le]
         calc (d:ℝ)^η = ((d:ℝ)^(-η)*(d:ℝ)^(1:ℝ))*(d:ℝ)^((-(1/2:ℝ)+η)*(2:ℕ)) := by
                rw [←Real.rpow_add hd0,←Real.rpow_add hd0]
                congr 1
                push_cast
                ring
              _ = _ := by rw [Real.rpow_one]; ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber_pinned_count` -/

section

/-! # Simultaneous root-row and two-endpoint label prices

Relabel the prescribed root and the two distinct endpoints. Their labels in
the resulting configuration recover all three relabeling parameters, so this
map is injective even when the original mask is not permutation invariant. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private rowHits from roadmap.critical_nonback_geometry_orbits
open private boundary_row from roadmap.critical_glue_fiber_root_count
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex)
variable {d m : ℕ} {t u : DerivationTree}

theorem glue_left_root_eq_overlap {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (h : glueOverlap z) :
    z.2.2.leftSquare (glueRoot z.1.val)=overlapRow z h :=
  boundary_row z.1.val _ _ _ (Or.inr rfl) _ (show leftIndex z.2.2 (overlapRow z h) z.glue≠0 by
    rw [(overlapRow_spec z h).1]; decide)

private def relabel (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin d)) (L : CactusPair t u d m) : CactusPair t u d m :=
  ⟨L.leftSquare.trans a.toEmbedding,L.rightSquare.trans a.toEmbedding,
   L.leftCircle.trans b.toEmbedding,L.rightCircle.trans b.toEmbedding,congrArg b L.glue⟩

private theorem relabel_inj (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin d)) :
    Function.Injective (relabel (t:=t) (u:=u) a b) := by
  intro L K h
  apply PairLabeling.ext <;> apply Function.Embedding.ext <;> intro x
  · exact a.injective (congrArg (fun M : CactusPair t u d m => M.leftSquare x) h)
  · exact a.injective (congrArg (fun M : CactusPair t u d m => M.rightSquare x) h)
  · exact b.injective (congrArg (fun M : CactusPair t u d m => M.leftCircle x) h)
  · exact b.injective (congrArg (fun M : CactusPair t u d m => M.rightCircle x) h)

private theorem relabel_rows (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin d)) (L : CactusPair t u d m) :
    rowRepeats (relabel a b L)=rowRepeats L := by
  rw [←rowHits,←rowHits]
  congr 1
  ext x
  rw [ContactCode.mem_hits,ContactCode.mem_hits]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,a.injective hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,congrArg a hy⟩

private abbrev PinChoices (i : Fin d) (m : ℕ) := Fin d × {k : Fin d // k≠i} × Fin m

private def columnMove (i j : Fin d) (k : PinChoices i m) :=
  (Equiv.swap j k.2.1.val).trans (Equiv.swap i k.1)

private theorem columnMove_source (i j : Fin d) (hij : i≠j) (k : PinChoices i m) :
    columnMove i j k i=k.1 := by
  rw [columnMove,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hij (Ne.symm k.2.1.property),Equiv.swap_apply_left]

private theorem columnMove_target (i j : Fin d) (k : PinChoices i m) :
    columnMove i j k j=Equiv.swap i k.1 k.2.1.val := by
  rw [columnMove,Equiv.trans_apply,Equiv.swap_apply_left]

/-- Fixing the shared root row and the two distinct external columns gives
the exact factor `m * d * (d-1)` against the unpinned shared-root count. -/
theorem glue_pinned_label_count {q : ℕ} (t u : DerivationTree) (P : CactusPair t u d m → Prop)
    (i j : Fin d) (r : Fin m) (hij : i≠j)
    (hP : ∀ L,P L → (L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1) ∧
      L.leftCircle (Cactus.encode t).toShape.left=i ∧ L.rightCircle (Cactus.encode u).toShape.right=j ∧
      L.leftSquare (glueRoot t)=r) :
    Fintype.card {L : CactusPair t u d m // P L}*(d*(d-1)*m) ≤
      Fintype.card {L : CactusPair t u d m // L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1} := by
  let X := {L : CactusPair t u d m // P L}
  let Y := {L : CactusPair t u d m // L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1}
  let F (x : X × PinChoices i m) : Y := ⟨relabel (Equiv.swap r x.2.2.2) (columnMove i j x.2) x.1.val,
    congrArg (Equiv.swap r x.2.2.2) (hP _ x.1.property).1.1,(relabel_rows ..).trans (hP _ x.1.property).1.2⟩
  have hi (x : X × PinChoices i m) : (F x).val.leftCircle (Cactus.encode t).toShape.left=x.2.1 := by
    change columnMove i j x.2 _=_
    rw [(hP _ x.1.property).2.1,columnMove_source _ _ hij]
  have hj (x : X × PinChoices i m) : (F x).val.rightCircle (Cactus.encode u).toShape.right=Equiv.swap i x.2.1 x.2.2.1.val := by
    change columnMove i j x.2 _=_
    rw [(hP _ x.1.property).2.2.1,columnMove_target]
  have hr (x : X × PinChoices i m) : (F x).val.leftSquare (glueRoot t)=x.2.2.2 := by
    change Equiv.swap r x.2.2.2 _=_
    rw [(hP _ x.1.property).2.2.2,Equiv.swap_apply_left]
  have hinj : Function.Injective F := by
    rintro ⟨x,p,s,v⟩ ⟨y,p',s',v'⟩ he
    obtain rfl : p=p' := (hi _).symm.trans ((congrArg (fun z : Y => z.val.leftCircle (Cactus.encode t).toShape.left) he).trans (hi _))
    obtain rfl : s=s' := Subtype.ext ((Equiv.swap i p).injective ((hj _).symm.trans
      ((congrArg (fun z : Y => z.val.rightCircle (Cactus.encode u).toShape.right) he).trans (hj _))))
    obtain rfl : v=v' := (hr _).symm.trans ((congrArg (fun z : Y => z.val.leftSquare (glueRoot t)) he).trans (hr _))
    congr 1
    exact Subtype.ext ((relabel_inj (Equiv.swap r v) (columnMove i j (p,s,v))) (congrArg Subtype.val he))
  have hc := Fintype.card_le_of_injective F hinj
  have hn : Fintype.card {k : Fin d // k≠i}=d-1 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,show Fintype.card {k : Fin d // k=i}=1 from Fintype.card_unique]
  simpa only [PinChoices,Fintype.card_prod,Fintype.card_fin,hn,Nat.mul_assoc,X,Y] using hc

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy_pinned` -/

section

/-! # Second moments with both external columns and the common sample row fixed

A forced ordered endpoint pair and one forced root row save
`d (d-1) m` in the tilted label sum. The signed matrix may use an
arbitrary further mask, including a clean-block or tree-cost restriction. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open EllipsoidFitting.Roadmap.FirstFluctuation (root_count)
open private rowHits from roadmap.critical_nonback_geometry_orbits

variable {d m : ℕ}

def gluePins {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (i j : Fin d) (r : Fin m) : Prop :=
  z.source=i ∧ z.target=j ∧ z.2.2.leftSquare (glueRoot z.1.val)=r

theorem glueOverlap_has_row {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (h : glueOverlap z) :
    1≤ rowRepeats z.2.2 := by
  rw [←rowHits]
  exact Finset.card_pos.mpr ⟨_,ContactCode.mem_hits.mpr ⟨_,glue_roots_coincide z h⟩⟩

private theorem pinned_card {q : ℕ} (t u : DerivationTree) (Q : CactusPair t u d m → Prop)
    (i j : Fin d) (r : Fin m) (hij : i≠j)
    (hp : ∀ L,Q L → (L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1) ∧
      L.leftCircle (Cactus.encode t).toShape.left=i ∧ L.rightCircle (Cactus.encode u).toShape.right=j ∧
      L.leftSquare (glueRoot t)=r) :
    Nat.card {L : CactusPair t u d m // Q L}*(d*(d-1)*m) ≤
      Nat.card {L : CactusPair t u d m // L.leftSquare (glueRoot t)=L.rightSquare (glueRoot u) ∧ rowRepeats L=q+1} := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact glue_pinned_label_count t u Q i j r hij hp

private theorem pinned_count {f : DerivationTree →₀ ℝ} (t u : f.support) (q : ℕ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (r : Fin m) (hij : i≠j)
    (hP : ∀ z,P z → glueOverlap z ∧ gluePins z i j r) :
    Nat.card {L : CactusPair t.val u.val d m // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*(d*(d-1)*m)*m^(q+1) ≤
      (m^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q := by
  let Q := fun L : CactusPair t.val u.val d m => P ⟨t,u,L⟩ ∧ rowRepeats L=q+1
  let R := fun L : CactusPair t.val u.val d m =>
    L.leftSquare (glueRoot t.val)=L.rightSquare (glueRoot u.val) ∧ rowRepeats L=q+1
  have hpin := pinned_card (q:=q) t.val u.val Q i j r hij (fun L h =>
    ⟨⟨glue_roots_coincide ⟨t,u,L⟩ (hP _ h.1).1,h.2⟩,(hP _ h.1).2⟩)
  exact (Nat.mul_le_mul_right (m^(q+1)) hpin).trans (root_count t.val u.val R (fun _ h => h))

/-- Uniform over labels, coefficients, and masks. The full Frobenius integral
of the pinned matrix is its single entry's second moment. -/
theorem calibrated_contracted_root_pinned_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (r : Fin (m d)), i≠j → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z ∧ gluePins z i j r) →
        (∫ v,frobInner (glueSector f a P 0 v) (glueSector f a P 0 v) ∂gaussianSample d (m d)) ≤
          C/((d:ℝ)^2*(m d:ℝ)) := by
  obtain ⟨C,hC,h⟩ := calibrated_priced_energy (s:=0) (j:=0) (n:=0) (e:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with d hd hd2 f a P i j r hij ha hp
  have hm : 0 < m d := Nat.zero_lt_of_lt r.isLt
  have hA : 0 < d*(d-1)*m d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hm
  have he := hd (d*(d-1)*m d) 1 a P hA (by norm_num) (fun t u q => pinned_count t u q P i j r hij hp) ha
    (fun z hz => ⟨(hp z hz).1,glueOverlap_has_row z (hp z hz).1,le_max_of_le_left (by exact_mod_cast z.1.val.cost_pos)⟩)
  simp only [pow_zero,one_pow,mul_one,div_one,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one] at he
  apply he.trans
  have hd0 : (0:ℝ)< d := by exact_mod_cast (by omega : 0< d)
  have hd1 : (1:ℝ)< d := by exact_mod_cast (by omega : 1< d)
  have hm0 : (0:ℝ) < m d := by exact_mod_cast hm
  apply (div_le_div_iff₀ (mul_pos (mul_pos hd0 (sub_pos.mpr hd1)) hm0) (by positivity)).mpr
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hC hd0.le) hm0.le) (sub_nonneg.mpr (show (2:ℝ)≤ d by exact_mod_cast hd2))]

private theorem glue_entry_sq_le_frob {f : DerivationTree →₀ ℝ} (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (i j : Fin d) :
    (∫ v,(glueSector f a P n v i j)^2 ∂gaussianSample d m) ≤
      ∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d m := by
  simp only [frobInner_eq_sum,←sq]
  apply integral_mono ((glueSector_poly f a P n i j).pow 2).integrable
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ((glueSector_poly f a P n k l).pow 2).integrable)
  intro v
  exact (Finset.single_le_sum (f:=fun l => (glueSector f a P n v i l)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun k => ∑ l,(glueSector f a P n v k l)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem calibrated_contracted_row_entry_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (r : Fin (m d)), i≠j → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z) →
        (∫ v,(glueSector f a (fun z => P z ∧ z.2.2.leftSquare (glueRoot z.1.val)=r) 0 v i j)^2 ∂gaussianSample d (m d)) ≤
          C/((d:ℝ)^2*(m d:ℝ)) := by
  obtain ⟨C,hC,hd⟩ := calibrated_contracted_root_pinned_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [hd] with d h f a P i j r hij ha hP
  let Q := fun z : PairRecord f d (m d) => P z ∧ gluePins z i j r
  have he := h a Q i j r hij ha (fun z hz => ⟨hP z hz.1,hz.2⟩)
  have heq (v) : glueSector f a (fun z => P z ∧ z.2.2.leftSquare (glueRoot z.1.val)=r) 0 v i j =
      glueSector f a Q 0 v i j := by
    unfold glueSector
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    simp only [Q,gluePins]
    apply propext
    tauto
  simp_rw [heq]
  exact (glue_entry_sq_le_frob a Q 0 i j).trans he

end EllipsoidFitting.Roadmap.FirstFluctuation

end
