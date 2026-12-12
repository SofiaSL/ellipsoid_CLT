import roadmap.critical_observed_low_deficits
import roadmap.critical_source_pin_prices
import roadmap.critical_source_contacts

/-! # Low fourth-trace deficits with few exceptional incidences

Each of the four single-tree inputs carries a prescribed row or column.
Its first cost moment pays for that local address. At fixed deficit this
controls the original signed diagrams whenever the total number of
exceptional incidences fits the stated bound. This includes every
sixth-deficit diagram and removes the contribution of that entire stratum.
-/

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins HorizontalChainMoments
variable {d m n N : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin 4 → Bool}
open private recovered_counts_by_volume from roadmap.critical_native_high_deficit
open private number_sum from graph.polynomial.horizontal.profile_asymptotics
open private native_placed_exceptional from graph.polynomial.horizontal.native_moment
/-- Every surviving fourth-trace sector has a jointly supported profile
whose per-group bound is the observed complete-word volume. -/
theorem native_sector_joint_profile_cover_for (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z)
    (hN : ∀u,2*rowVolume (recoveredSectorTables l u)+1≤ N)
    (Q : {a b : ℕ} → PinMembership a b → Prop)
    (hQ : Q (nativePinMembership (p:=l.2.val.pattern) flip)) :
    ∃P : ProfileSpace z m d, ProfileFits N P (recoveredSectorTables l) ∧
      LiveTable P.2.2.1.rows P.2.2.1.cols (jointDigits P.2.2.1 P.2.2.2.2) ∧
      P.1.val≤8*N ∧ P.2.1.val≤8*N ∧ Q P.2.2.1 := by
  have ofClass (w : Fin (4*(n+2)) → f.support) {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
      (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
      (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
      (hz : dimensionDeficit (fun a => (w a).val) p=z) (hN : ∀u,2*rowVolume (physicalTable h u rs cs)+1≤ N) (hQ' : Q (nativePinMembership (p:=p) flip)) :
      ∃P : ProfileSpace z m d, ProfileFits N P (fun u => physicalTable h u rs cs) ∧
        LiveTable P.2.2.1.rows P.2.2.1.cols (jointDigits P.2.2.1 P.2.2.2.2) ∧
        P.1.val≤8*N ∧ P.2.1.val≤8*N ∧ Q P.2.2.1 := by
    let RG := nativeRowGroups (p:=p) flip
    let CG := nativeColGroups (p:=p) flip
    let M := nativePinMembership (p:=p) flip
    let rows := nativeRowPlacement flip rs
    let cols := nativeColPlacement flip cs
    let r := (tripleGroupClasses RG).card
    let c := (tripleGroupClasses CG).card
    obtain ⟨hsur,hinc,hcount⟩ := native_inventory_bounds h W z hz
    change r+c ≤ _ at hcount
    obtain ⟨X,hX⟩ := native_inventory_fits h W rs cs
    obtain ⟨T,hT⟩ := native_placed_exceptional h W rs cs
    let P : ProfileSpace z m d := ⟨⟨r,by omega⟩,⟨c,by omega⟩,M,⟨rows,cols⟩,T⟩
    have hsmall (u) : rowCount M u≤ N ∧ colCount M u≤ N := by
      have he := recovered_counts_by_volume (sectorFromClassLabels w h rs cs) u (M.rowPin rows u) (M.colPin cols u)
      rw [recoveredSectorTables_eq_physical] at he
      have hh := he (hX u).1
      change Fintype.card (M.Rows u)≤ rowVolume (physicalTable h u rs cs) ∧ Fintype.card (M.Cols u)≤2*rowVolume (physicalTable h u rs cs)+1 at hh
      change Fintype.card (M.Rows u)≤ N ∧ Fintype.card (M.Cols u)≤ N
      have := hN u
      omega
    have canon : T=nativeExceptionalTables h M (numberedClasses RG) (numberedClasses CG) := by
      funext u j
      apply Subtype.ext
      funext i
      rw [←M.placeTables_on rows cols T u i j,hT]
      have hr := (numberedClasses_range RG _).mp ⟨i.val,rfl⟩
      have hc := (numberedClasses_range CG _).mp ⟨j.val,rfl⟩
      change nativeExceptionalTable h rs cs u (rs (numberedClasses RG i.val)) (cs (numberedClasses CG j.val))=_
      unfold nativeExceptionalTable
      split
      · exact Fin.ext (physicalTable_on h u rs cs _ _)
      next hn => exact False.elim (hn ⟨by rw [physicalRowGroups_on];exact hr,by rw [physicalColGroups_on];exact hc⟩)
    have size {k : ℕ} (B : Fin k → Finset ProfileGroup) (hc : ∀i,3≤(B i).card) (hb : ∀u,Fintype.card {i // u∈B i}≤ N) :
        k≤8*N := by
      have h₁ : k≤∑i,(B i).card := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
          (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (by have := hc i;omega : 1≤(B i).card)))
      rw [←number_sum B] at h₁
      have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hb u)
      have hres := h₁.trans h₂
      norm_num [ProfileGroup] at hres
      exact hres
    refine ⟨P,⟨⟨fun u => (hsmall u).1,fun u => (hsmall u).2,hsur,hinc,hcount⟩,X,?_⟩,?_,?_,?_,hQ'⟩
    · change ∀u,Fits _ _ (M.placeTables rows cols T) _ _ _ _
      rw [hT]
      exact hX
    · change LiveTable M.rows M.cols (jointDigits M T)
      rw [canon]
      exact native_joint_digits h W _ _ M (fun _ => rfl) (fun _ => rfl)
    · exact size M.rows (fun i => (numberedClasses_range RG _).mp ⟨i,rfl⟩) (fun u => (hsmall u).1)
    · exact size M.cols (fun i => (numberedClasses_range CG _).mp ⟨i,rfl⟩) (fun u => (hsmall u).2)
  obtain ⟨w,⟨L,h⟩⟩ := l
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (traceClassLabelingEquiv _ d m).surjective L
  change p.ofClassLabels rs cs=L at hl
  subst L
  change recoveredPatternSector _ centered flip (p.ofClassLabels rs cs).pattern at h
  change OverlapWickWitness (p.ofClassLabels rs cs).pattern at W
  change dimensionDeficit _ (p.ofClassLabels rs cs).pattern=_ at hz
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h W hz
  have hN' : ∀u,2*rowVolume (physicalTable h u rs cs)+1≤ N := by
    intro u
    rw [←congrFun (recoveredSectorTables_eq_physical w h rs cs) u]
    exact hN u
  change Q (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) flip) at hQ
  rw [TraceOverlapPattern.ofClassLabels_pattern] at hQ
  have out := ofClass w h W rs cs hz hN' hQ
  rwa [←recoveredSectorTables_eq_physical w h rs cs] at out


end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
open private local_product pin_count_choices from graph.polynomial.horizontal.profile
open private number_sum sum_bound from graph.polynomial.horizontal.profile_asymptotics
open private jointBound from roadmap.critical_native_high_deficit
open private selected_word_price_bound from roadmap.critical_observed_profile
/-- Any prescribed number of its original addresses can be paid by the same cost moment of the single-tree source. -/
theorem source_address_moment {d m a b N q : ℕ} (hab : q≤ a+b) {γ : ℝ} (hγ : 0≤γ)
    (f : DerivationTree →₀ ℝ) :
    let v (w : Fin 1 → f.support) := if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
    (N:ℝ)^q*signedWordPrice d m a b 1 γ f v ≤
      ((3:ℝ)^q*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^q)*recoveredGroupSquare d m N a b := by
  intro v
  let w₀ (w : Fin 1 → f.support) := w 0
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hp t : 0≤ p t := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have price (w : Fin 1 → f.support) :
      (N:ℝ)^q*((((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*
        γ^(∑l,(w l).val.cost)*(v w)^2) ≤ (N:ℝ)^(a+b)*((3:ℝ)^q*(p (w 0)*((w 0).val.cost:ℝ)^q)) := by
    have g := (TerminalChain.word_fourier_geometry (by decide : 0<1) w).2.2.2
    dsimp only [v]
    rw [Fin.sum_univ_one,Fin.prod_univ_one]
    simp only [Fin.sum_univ_one] at g
    by_cases hn : 2*(w 0).val.cost+1≤ N
    · rw [ite_eq_left hn,sq_abs]
      let C := (w 0).val.cost
      have hc : 0< C := (w 0).val.cost_pos
      have num : (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b≤(3*C)^q*N^(a+b-q) := by
        calc _ ≤ (2*C+1)^a*(2*C+1)^b := Nat.mul_le_mul
                 ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (g.1.le.trans (by dsimp [C];omega)) _))
                 ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left g.2.le _))
             _ = (2*C+1)^(a+b) := (pow_add ..).symm
             _ = (2*C+1)^q*(2*C+1)^(a+b-q) := by nth_rw 1 [show a+b=q+(a+b-q) by omega];rw [pow_add]
             _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hn _)
      have hreal : (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)≤
          ((3:ℝ)*C)^q*(N:ℝ)^(a+b-q) := by exact_mod_cast num
      rw [mul_assoc _ (γ^_),show γ^(w 0).val.cost*(f (w 0).val)^2=p (w 0) by rfl]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreal (hp _)) (pow_nonneg (Nat.cast_nonneg _) q)).trans_eq
      have cut : (N:ℝ)^(a+b)=(N:ℝ)^q*(N:ℝ)^(a+b-q) := by nth_rw 1 [show a+b=q+(a+b-q) by omega];rw [pow_add]
      rw [cut,mul_pow];dsimp only [C];ring
    · rw [ite_eq_right hn]
      simp only [zero_pow (by decide : 2≠0),mul_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (pow_nonneg (by norm_num) q) (mul_nonneg (hp _) (pow_nonneg (Nat.cast_nonneg _) q)))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => price w)
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at sum
  have one : (∑w : Fin 1 → f.support,p (w 0)*((w 0).val.cost:ℝ)^q)=∑t : f.support,p t*(t.val.cost:ℝ)^q := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
    intro w
    rfl
  rw [one] at sum
  unfold signedWordPrice recoveredGroupSquare
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ = (8^(1+4*a+2*b)*(4*(d:ℝ)))*((N:ℝ)^q*∑w : Fin 1 → f.support,
        (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*γ^(∑l,(w l).val.cost)*(v w)^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left sum (by positivity)
       _ = _ := by dsimp only [p];ring

/-- Sparse-table choices and per-group pin addresses at the actual row
and column incidence counts. -/
def jointInventoryPower (z t s : ℕ) :=
  (if z<100 then 0 else min s (2*t))+(t+s+1)/2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- Combined dimension and volume cost of the actual sparse fourth-trace
profile. The incidence bound makes the asymptotic volume coefficient 21/4
per unit of deficit. -/
theorem joint_profile_inventory_budget {d m N r c z : ℕ} (R C : ProfileGroup → ℕ)
    (hd : 1≤ d) (hN : 1≤ N) (hm : d^2≤8*m) (hm' : m≤ d^2)
    (hr : ∀u,2*R u ≤ m) (hc : ∀u,2*C u ≤ d)
    (hsur : 2*(∑u,R u)+(∑u,C u)=4*r+2*c+2*z+6)
    (hcap : 2*(∑u,R u)+(∑u,C u)≤6*z+18) (hcount : r+c≤6*z+18)
    (hnumr : r≤8*N) (hnumc : c≤8*N) :
    16*(m:ℝ)^r*d^c*256^(r+c)*
      (min ((1+r*6561)^(∑u,C u)) ((1+c*6561)^(2*∑u,R u)):ℕ)*
      16^(12*z+36)*Real.sqrt (∏u,recoveredGroupSquare d m N (R u) (C u))*(d:ℝ)^z ≤
        16*(2:ℝ)^(500*(z+4))*(N:ℝ)^(jointInventoryPower z (∑u,R u) (∑u,C u))*d := by
  let t := ∑u,R u
  let s := ∑u,C u
  let k₀ := min s (2*t)
  let k := if z<100 then 0 else k₀
  let T := min ((1+r*6561)^s) ((1+c*6561)^(2*t))
  let L := ∏u,pinnedGroupSquare d m N (R u) (C u)
  let A : ℝ := 16*(m:ℝ)^r*d^c*256^(r+c)*T*16^(12*z+36)
  let e := 4+8*(r+c)+23*k₀+4*(12*z+36)
  let P := jointInventoryPower z t s + 8
  have hdR : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hNR : (1:ℝ)≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := Finset.prod_nonneg fun u _ => by unfold pinnedGroupSquare;positivity
  have hT (E : ℕ) (h₁ : 1+r*6561≤ E) (h₂ : 1+c*6561≤ E) : T ≤ E^k₀ := by
    by_cases hx : s≤2*t
    · exact (min_le_left _ _).trans (by simpa only [k₀,min_eq_left hx] using Nat.pow_le_pow_left h₁ s)
    · exact (min_le_right _ _).trans (by simpa only [k₀,min_eq_right (le_of_not_ge hx)] using Nat.pow_le_pow_left h₂ (2*t))
  have hTR : (T:ℝ)≤(2:ℝ)^(23*k₀)*(N:ℝ)^k := by
    by_cases hz : z<100
    · have h := hT (2^23) (by norm_num;omega) (by norm_num;omega)
      simpa only [k,ite_eq_left hz,pow_zero,mul_one,pow_mul,Nat.cast_pow,Nat.cast_ofNat] using
        (show (T:ℝ)≤((2:ℝ)^23)^k₀ by exact_mod_cast h)
    · have h := hT (2^23*N) (by norm_num;omega) (by norm_num;omega)
      simpa only [k,ite_eq_right hz,pow_mul,mul_pow] using (show (T:ℝ)≤((2:ℝ)^23*N)^k₀ by exact_mod_cast h)
  have hmR : (m:ℝ)^r ≤ ((d:ℝ)^2)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm') r
  have hA : A ≤ 2^e*(d:ℝ)^(2*r+c)*(N:ℝ)^k := by
    calc
      _ ≤ 16*((d:ℝ)^2)^r*d^c*256^(r+c)*((2:ℝ)^(23*k₀)*(N:ℝ)^k)*16^(12*z+36) := by
        dsimp only [A]
        gcongr
      _ = _ := by
        dsimp [e]
        rw [show (16:ℝ)=2^4 by norm_num,show (256:ℝ)=2^8 by norm_num,
          ←pow_mul,←pow_mul,←pow_mul]
        simp only [pow_add]
        ring
  have hprod := local_product (N:=N) hd hm hr hc
  change L*(d:ℝ)^(2*t+s) ≤ 2^(32+16*t+7*s)*(N:ℝ)^(t+s+16)*d^8 at hprod
  let Q := 4*r+2*c+6
  have hden : 2*z+Q=2*t+s := by dsimp only [Q,t,s]; omega
  have hdistr : 2*(2*r+c)+8=2+Q := by dsimp only [Q]; omega
  have hexp : 2*e+(32+16*t+7*s) ≤ 2*(500*(z+4)) := by dsimp only [e,k₀,t,s];omega
  have hNexp : 2*k+(t+s+16) ≤ 2*P := by
    dsimp only [P,k,k₀,jointInventoryPower]
    split_ifs <;> omega
  have hpowD : 0 < (d:ℝ)^Q := pow_pos hdR _
  have hT0 : 0≤(T:ℝ) := Nat.cast_nonneg _
  have hAp : 0≤ A := mul_nonneg (mul_nonneg (by positivity) hT0) (pow_nonneg (by norm_num) _)
  have hbig := mul_le_mul (pow_le_pow_left₀ hAp hA 2) hprod (mul_nonneg hL (pow_nonneg hdR.le _)) (sq_nonneg _)
  have hs : (A*Real.sqrt L*(d:ℝ)^z)^2 * (d:ℝ)^Q ≤
      ((2:ℝ)^(500*(z+4))*(N:ℝ)^P*d)^2*(d:ℝ)^Q := by
    calc
      _ = A^2*(L*(d:ℝ)^(2*t+s)) := by
        have he : (d:ℝ)^(2*t+s) = ((d:ℝ)^z)^2*(d:ℝ)^Q := by
          rw [←hden,pow_add _ (2*z) Q,pow_mul' (d:ℝ) 2 z]
        rw [he]
        simp only [mul_pow,Real.sq_sqrt hL]
        ring
      _ ≤ _ := hbig
      _ = (2:ℝ)^(2*e+(32+16*t+7*s))*(N:ℝ)^(2*k+(t+s+16))*(d:ℝ)^(2*(2*r+c)+8) := by
        simp only [pow_add,pow_mul',mul_pow]
        ring
      _ ≤ (2:ℝ)^(2*(500*(z+4)))*(N:ℝ)^(2*P)*(d:ℝ)^(2+Q) := by
        rw [hdistr]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp)
          (pow_le_pow_right₀ hNR hNexp) (by positivity) (by positivity)) (by positivity)
      _ = _ := by simp only [pow_add,pow_mul',mul_pow]; ring
  have hbound : A*Real.sqrt L*(d:ℝ)^z≤(2:ℝ)^(500*(z+4))*(N:ℝ)^P*d :=
    (sq_le_sq₀ (mul_nonneg (mul_nonneg hAp (Real.sqrt_nonneg _)) (pow_nonneg hdR.le _))
      (by positivity)).mp ((mul_le_mul_iff_left₀ hpowD).mp hs)
  let E := ∏u,recoveredGroupSquare d m N (R u) (C u)
  have hscale : (N:ℝ)^8*Real.sqrt E=16*Real.sqrt L := recovered_profile_sqrt_scale d m N R C
  apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le hNR : 0<(N:ℝ)) 8)).mp
  change (N:ℝ)^8*(A*Real.sqrt E*(d:ℝ)^z) ≤ _
  calc
    _ = 16*(A*Real.sqrt L*(d:ℝ)^z) := by
      rw [show (N:ℝ)^8*(A*Real.sqrt E*(d:ℝ)^z)=A*((N:ℝ)^8*Real.sqrt E)*(d:ℝ)^z by ring,hscale]
      ring
    _ ≤ 16*((2:ℝ)^(500*(z+4))*(N:ℝ)^P*d) := by gcongr
    _ = _ := by dsimp only [P];rw [pow_add];ring


/-- The incidence threshold at which the eight original groups pay the
fourth-trace bound, after using one marked address in each source. -/
def SourceIncidenceWindow {a b : ℕ} (z : ℕ) (M : PinMembership a b) : Prop :=
  (∑u,rowCount M u)+(∑u,colCount M u)≤12*(z-2)+8

/-- Every valid sixth-deficit profile qualifies. At lower deficits, exceptional
row incidences substitute for column incidences twice in the exact budget. -/
theorem source_incidence_window_of_rows {a b z N : ℕ} {M : PinMembership a b} (h : Valid M N z)
    (hz : 2≤ z) (hrow : 34≤6*z+(∑u,rowCount M u)) : SourceIncidenceWindow z M := by
  have hx := h.incidences
  unfold SourceIncidenceWindow
  omega

private theorem absorb_low_source_inventory {d N t s z : ℕ} {v : ℝ} (hz : 2≤ z) (hz' : z≤6)
    (hd : 1≤ d) (hn : 1≤ N) (hvol : (N:ℝ)^6≤ d) (hp : t+s≤12*(z-2)+8)
    (hv : v*(d:ℝ)^z≤16*2^(500*(z+4))*(N:ℝ)^(jointInventoryPower z t s)*d) :
    ((6*z+19:ℕ):ℝ)^2*v ≤ (2:ℝ)^6000*(N:ℝ)^4/d := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hn' : (1:ℝ)≤ N := by exact_mod_cast hn
  have he : jointInventoryPower z t s≤6*(z-2)+4 := by simp only [jointInventoryPower,ite_eq_left (by omega : z<100),zero_add];omega
  have hnvol : (N:ℝ)^(jointInventoryPower z t s)≤(d:ℝ)^(z-2)*(N:ℝ)^4 := by
    apply (pow_le_pow_right₀ hn' he).trans
    rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hvol _) (by positivity)
  have hcount : ((6*z+19:ℕ):ℝ)^2≤(2:ℝ)^12 := by
    calc _ ≤ (64:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 6*z+19≤64 by omega)) _
         _ = _ := by norm_num
  have hconst : ((6*z+19:ℕ):ℝ)^2*(16*2^(500*(z+4)))≤(2:ℝ)^6000 := by
    apply (mul_le_mul_of_nonneg_right hcount (by positivity)).trans
    rw [show (16:ℝ)=2^4 by norm_num,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (mul_le_mul_iff_left₀ (pow_pos hd0 z)).mp
  calc
    _ = ((6*z+19:ℕ):ℝ)^2*(v*(d:ℝ)^z) := by ring
    _ ≤ ((6*z+19:ℕ):ℝ)^2*(16*2^(500*(z+4))*(N:ℝ)^(jointInventoryPower z t s)*d) :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = (((6*z+19:ℕ):ℝ)^2*(16*2^(500*(z+4))))*(N:ℝ)^(jointInventoryPower z t s)*d := by ring
    _ ≤ (2:ℝ)^6000*((d:ℝ)^(z-2)*(N:ℝ)^4)*d := by gcongr
    _ = (2:ℝ)^6000*(N:ℝ)^4/d*(d:ℝ)^z := by
      nth_rw 2 [show z=(z-2)+2 by omega]
      rw [pow_add]
      field_simp

private noncomputable def lowSourceBound {z m d : ℕ} (N : ℕ) (P : JointProfileSpace z m d) :=
  if SourceIncidenceWindow z P.2.2.1 then jointBound N P else 0

/-- Summing the jointly supported fourth-trace profiles above the fixed
deficit threshold requires only a sixth-root word volume. -/
theorem low_source_profile_sum {d m N z : ℕ} (hd : 1≤ d) (hn : 1≤ N) (hz : 2≤ z) (hz' : z≤6)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) :
    16*16^(12*z+36)*(∑ P : JointProfileSpace z m d,lowSourceBound N P) ≤
      (2:ℝ)^6000*(N:ℝ)^4/d := by
  let g := (2:ℝ)^6000*(N:ℝ)^4/d
  have hg : 0≤ g := by dsimp only [g];positivity
  change _≤ g
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro r
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro c
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro M
  apply sum_bound _ _ (by positivity) hg
  intro pl
  by_cases hwin : SourceIncidenceWindow z M
  · dsimp only [lowSourceBound]
    rw [ite_eq_left hwin]
    dsimp only [jointBound]
    split
    next hv =>
      obtain ⟨hv,hsr,hsc⟩ := hv
      let R := rowCount M
      let C := colCount M
      have hp := joint_profile_inventory_budget R C hd hn hm hm'
        (fun u => (Nat.mul_le_mul_left 2 (hv.rows u)).trans hR) (fun u => (Nat.mul_le_mul_left 2 (hv.cols u)).trans hC)
        hv.surplus hv.incidences hv.pins hsr hsc
      apply le_trans _ (absorb_low_source_inventory hz hz' hd hn hvol hwin hp)
      have hpin : (Fintype.card ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)):ℝ)≤(m:ℝ)^r.val*d^c.val := by
        exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinPlacement_card r.val c.val m d)
      have htab : (Fintype.card (SharedExceptional M):ℝ) ≤
          (min ((1+r.val*6561)^(∑u,C u)) ((1+c.val*6561)^(2*∑u,R u)):ℕ) := by
        have num := shared_exceptional_card M
        rw [←number_sum,←number_sum] at num
        exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using num)
      have hmem : (Fintype.card (PinMembership r.val c.val):ℝ)=256^(r.val+c.val) := by
        exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinMembership_card r.val c.val)
      simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,hmem]
      simp only [Fintype.card_prod,Nat.cast_mul] at hpin
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hpin htab (Nat.cast_nonneg _) (by positivity)) (by positivity)) (Real.sqrt_nonneg _)) _
      dsimp only [R,C]
      apply le_of_eq
      push_cast
      ring
    next => simpa only [mul_zero] using hg
  · simpa only [lowSourceBound,ite_eq_right hwin,mul_zero] using hg

/-- Native labeled mass with the actual row and column incidence constraint. -/
theorem incidence_native_profile_stratum {d m n N z : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hz : 2≤ z) (hz' : z≤6) (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (C : Fin 4 → Bool) :
    16*((N:ℝ)^2*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ SourceIncidenceWindow z (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2)) then
      nativeSectorMass l else 0)) ≤ (3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))^2*((2:ℝ)^6000*(N:ℝ)^4/d) := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let V (F : ProfileGroup → FourierIndex d m) := ∀u,2*rowVolume (F u)+1≤ N
  let K : ℝ := 3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  let Wn (l : L) := SourceIncidenceWindow z (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2))
  let Q {a b : ℕ} (M : PinMembership a b) := SourceIncidenceWindow z M ∧ ∀i,1≤ rowCount M (i,true)+colCount M (i,true)
  let good (l : L) := V (recoveredSectorTables l) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ Wn l
  let cover (P : JointProfileSpace z m d) (l : L) := ProfileFits N (jointProfileForget P) (recoveredSectorTables l) ∧
    V (recoveredSectorTables l) ∧ P.1.val≤8*N ∧ P.2.1.val≤8*N ∧ Q P.2.2.1
  have hc (l : L) (hl : good l) : ∃P,cover P l := by
    obtain ⟨hw,he,hLive,hwn⟩ := hl
    obtain ⟨W,hW⟩ := hLive.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hW
    change 2≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    obtain ⟨⟨r,c,M,pl,T⟩,hfits,hT,hr,hc,hM⟩ := native_sector_joint_profile_cover_for l W z
      (by unfold nativeSectorDeficit at he;omega) hw (@Q) ⟨hwn,fun i => native_source_pin_positive l.2.property W i⟩
    exact ⟨⟨r,c,M,pl,T,hT⟩,hfits,hw,hr,hc,hM⟩
  have factor :
      (∑l : L,if (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ Wn l then nativeSectorMass l else 0) =
      16^(12*z+36)*∑l : L,@ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have eq : (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ↔ V (recoveredSectorTables l) := by
      simp only [V,native_group_cost_observable]
    by_cases h : good l
    · rw [ite_eq_left ⟨eq.mpr h.1,h.2⟩,ite_eq_left h]
      simp only [nativeSectorMass,h.2.1,sectorWeight]
    · rw [ite_eq_right (fun hh => h ⟨eq.mp hh.1,hh.2⟩),ite_eq_right h,mul_zero]
  change 16*((N:ℝ)^2*_ )≤ K^2*_
  rw [factor]
  have weights : (N:ℝ)^2*(∑l : L,@ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0)≤
      K^2*(∑P : JointProfileSpace z m d,lowSourceBound N P) := by
    apply (mul_le_mul_of_nonneg_left (sum_le_cover good cover sectorWeight sectorWeight_nonneg hc) (sq_nonneg _)).trans
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    rintro ⟨r,c,M,⟨rs,cs⟩,T⟩ _
    let P : ProfileSpace z m d := ⟨r,c,M,⟨rs,cs⟩,T.val⟩
    apply (mul_le_mul_of_nonneg_left (sector_mass_by_tables f C (alternatingFlip 2)
      (fun F => ProfileFits N P F ∧ V F ∧ r.val≤8*N ∧ c.val≤8*N ∧ Q M)) (sq_nonneg _)).trans
    by_cases hok : Valid M N z ∧ r.val≤8*N ∧ c.val≤8*N ∧ Q M
    · unfold lowSourceBound
      rw [ite_eq_left hok.2.2.2.1]
      unfold jointBound
      rw [ite_eq_left ⟨hok.1,hok.2.1,hok.2.2.1⟩]
      apply le_trans _ (fixed_profile_source_saving (n:=n) (N:=N) hd hγ hcal f hf hv M rs cs T.val hok.2.2.2.2)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold profileMass
      apply le_of_eq
      apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro F _
      dsimp only [ProfileFits,P]
      simp only [hok.1,true_and,hok.2.1,hok.2.2.1,hok.2.2.2,and_true]
      by_cases hV : V F
      · have eq (u) : (if 2*rowVolume (F u)+1≤ N then eightKernel f n u (F u) else 0)=eightKernel f n u (F u) :=
          ite_eq_left (hV u)
        simp only [hV,and_true,eq]
      · simp only [hV,and_false,ite_false]
        obtain ⟨u,hu⟩ := not_forall.mp hV
        have zero := Finset.prod_eq_zero (f:=fun v : ProfileGroup => if 2*rowVolume (F v)+1≤ N then eightKernel f n v (F v) else 0) (Finset.mem_univ u) (ite_eq_right hu :
          (if 2*rowVolume (F u)+1≤ N then eightKernel f n u (F u) else 0)=0)
        split <;> first | exact zero.symm | rfl
    · have null (F) : ¬(ProfileFits N P F ∧ V F ∧ r.val≤8*N ∧ c.val≤8*N ∧ Q M) :=
        fun h => hok ⟨h.1.1,h.2.2⟩
      simp only [null,ite_false,Finset.sum_const_zero,mul_zero]
      unfold lowSourceBound jointBound
      split_ifs <;> positivity
  calc
    _ = (16*16^(12*z+36))*((N:ℝ)^2*(∑l : L,@ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0)) := by ring
    _ ≤ (16*16^(12*z+36))*(K^2*(∑P : JointProfileSpace z m d,lowSourceBound N P)) :=
      mul_le_mul_of_nonneg_left weights (by positivity)
    _ = K^2*(16*16^(12*z+36)*(∑P : JointProfileSpace z m d,lowSourceBound N P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (low_source_profile_sum hd hn hz hz' hm hm' hR hC hvol) (sq_nonneg _)

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision HorizontalChainMoments EllipsoidFitting.Graph.HorizontalJoin HorizontalPins Matrix MeasureTheory
open private PatternLive rawPattern NativePatternLive.sector raw_fiber_sum labeled_raw_le from graph.polynomial.horizontal.native_moment
noncomputable local instance sparseRemainderWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) : Fintype (OverlapWickWitness p) := Fintype.ofFinite _
variable {n d m : ℕ} {f : DerivationTree →₀ ℝ}
private theorem collision_fourth_pattern_bins (hd : 0< d) (C : Fin 4 → Bool) (P : (w : Fin (4*(n+2)) → f.support) → TraceOverlapPattern (Shapes (fun a => (w a).val)) → ℕ → Prop) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 X.pattern (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0) ≤
    ∑ z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if P z.1 z.2.val.pattern (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0 := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun a => (w a).val
  let B (p : TraceOverlapPattern (Shapes ts)) :=
    if P w p (dimensionDeficit ts p).toNat ∧ PatternLive d m C w p then rawPattern d w p else 0
  let S := fun l : TraceOccurrenceLabeling (Shapes ts) d m => recoveredPatternSector ts C (alternatingFlip 2) l.pattern
  calc
    _ ≤ ∑ p : TraceOverlapPattern (Shapes ts), (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * B p := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun p _ => raw_fiber_sum w p (P w p))
    _ = ∑ l : TraceOccurrenceLabeling (Shapes ts) d m, B l.pattern :=
      (sum_traceOccurrenceLabelings _ d m B).symm
    _ = ∑ l : {l // S l}, B l.val.pattern := by
      rw [←Finset.sum_subtype (Finset.univ.filter S) (by intro l; simp) (fun l => B l.pattern)]
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro l _ hmiss
      have hs : ¬ S l := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hmiss
      exact ite_eq_right (fun h => hs (NativePatternLive.sector h.2))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      let z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m := ⟨w,l⟩
      change (if P z.1 z.2.val.pattern (nativeSectorDeficit z) ∧ NativeSectorLive z then rawPattern d w l.val.pattern else 0) ≤
        if P z.1 z.2.val.pattern (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0
      split_ifs with h
      · exact labeled_raw_le hd z h.2
      · exact le_rfl

set_option maxHeartbeats 1800000 in
/-- The absolute native fourth-trace mass of a fixed low deficit in the
source-paid incidence window. The finite threshold depends only on the
original dimension deficit and the eight groups' exceptional addresses. -/
theorem native_incidence_fourth {d m n N z : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hz : 2≤ z) (hz' : z≤6) (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1) :
    (∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
      if (∀u,2*nativeGroupCost (alternatingFlip 2) X.1 u+1≤ N) ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
        SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) then
        |collisionFourthTerm d m C X| else 0) ≤
      (3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))^2*((2:ℝ)^6000*(N:ℝ)^2/d) := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let V (w : Fin (4*(n+2)) → f.support) := ∀u,2*nativeGroupCost (alternatingFlip 2) w u+1≤ N
  let Win (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
      SourceIncidenceWindow z (nativePinMembership (p:=p) (alternatingFlip 2))
  let K : ℝ := 3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  let A (C : Fin 4 → Bool) := ∑X : I, if V X.1 ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧ Win X.1 X.pattern
    then |collisionFourthTerm d m C X| else 0
  let B := K^2*((2:ℝ)^6000*(N:ℝ)^2/d)
  have hn0 : (0:ℝ)< N := by exact_mod_cast hn
  have per (C : Fin 4 → Bool) : 16*A C≤ B := by
    have H := incidence_native_profile_stratum (n:=n) hd hn hz hz' hm hm' hR hC hvol hγ hcal f hf hv C
    have raw := collision_fourth_pattern_bins (n:=n) (f:=f) (m:=m) hd C (fun w p k => V w ∧ k=z ∧ Win w p)
    let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
    have raw' : A C≤∑l : L,if V l.1 ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ Win l.1 l.2.val.pattern
                then nativeSectorMass l else 0 := by
      apply le_trans _ (raw.trans ?_)
      · apply Finset.sum_le_sum
        intro X _
        split_ifs <;> first | exact le_rfl | contradiction
      · apply Finset.sum_le_sum
        intro l _
        by_cases hh : (V l.1 ∧ nativeSectorDeficit l=z ∧ Win l.1 l.2.val.pattern) ∧ NativeSectorLive l
        · have hh' : V l.1 ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ Win l.1 l.2.val.pattern :=
            ⟨hh.1.1,hh.1.2.1,hh.2,hh.1.2.2⟩
          simp only [hh,hh',true_and,ite_true,le_refl]
        · have hh' : ¬(V l.1 ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ Win l.1 l.2.val.pattern) :=
            fun H => hh ⟨⟨H.1,H.2.1,H.2.2.2⟩,H.2.2.1⟩
          simp only [hh,hh',ite_false,le_refl]
    apply (mul_le_mul_iff_right₀ (pow_pos hn0 2)).mp
    calc (N:ℝ)^2*(16*A C) = 16*((N:ℝ)^2*A C) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left raw' (sq_nonneg _)) (by norm_num : (0:ℝ)≤16)
         _ ≤ _ := H
         _ = (N:ℝ)^2*B := by dsimp only [B,K];ring
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => per C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card (Fin 4 → Bool)=16 by simp] at all
  change (∑C,A C)≤ B
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp (by simpa only [Nat.cast_ofNat] using all)

/-- In a surviving original diagram each exceptional row uses two units
of weighted incidence. This forces every sixth-deficit term, and the
row-rich lower-deficit terms, into the four-source price window. -/
theorem native_incidence_of_row_count {n d m z : ℕ} {f : DerivationTree →₀ ℝ}
    (hd : 0< d) (hz : 2≤ z) (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hl : collisionFourthTerm d m C X≠0) (hdim : (dimensionDeficit X.trees X.pattern).toNat=z)
    (hrows : 34≤6*z+(∑u,rowCount (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) u)) :
    SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) := by
  have hmin := collisionFourthTerm_deficit hd C X hl
  have hs : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    simp only [collisionFourthTerm] at hl
    split at hl
    next H => exact H.1
    next => exact False.elim (hl rfl)
  have hD : dimensionDeficit X.trees X.pattern=z := by omega
  have raw := (native_inventory_bounds hs X.witness z hD).2.1
  let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
  change 2*(∑u,rowCount M u)+(∑u,colCount M u)≤6*z+18 at raw
  change 34≤6*z+(∑u,rowCount M u) at hrows
  change (∑u,rowCount M u)+(∑u,colCount M u)≤12*(z-2)+8
  omega

private theorem masked_sparse_of_bin_bound {d m n N : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (P : (Fin (n+2) → f.support) → Prop)
    (hP : ∀w : Fin (4*(n+2)) → f.support,(∀i,P (unflattenOriented (alternatingFlip 2) w i)) →
      ∀u,2*nativeGroupCost (alternatingFlip 2) w u+1≤ N)
    (B : ℝ) (bin : ∀ z∈Finset.Icc 2 6,
      (∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
        if (∀u,2*nativeGroupCost (alternatingFlip 2) X.1 u+1≤ N) ∧
           (dimensionDeficit X.trees X.pattern).toNat=z ∧
           SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) then
          |collisionFourthTerm d m C X| else 0) ≤ B) :
    |(∫v : Fin m → Fin d → ℝ,let A := ∑b : Bool,maskedNativeSector f P b v
       ((A*A.transpose)^2).trace ∂gaussianSample d m)-
      ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
       let z := (dimensionDeficit X.trees X.pattern).toNat
       if (∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)) ∧ 2≤ z ∧ z≤5 ∧
          ¬SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
       then collisionFourthTerm d m C X else 0| ≤ 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)+
       5*B := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let E := Finset.Icc 2 6
  let R (X : I) := ∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)
  let F (X : I) := dimensionDeficit X.trees X.pattern
  let Z (X : I) := (F X).toNat
  let W (X : I) := SourceIncidenceWindow (Z X) (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
  let V (X : I) := ∀u,2*nativeGroupCost (alternatingFlip 2) X.1 u+1≤ N
  let T := ∑C : Fin 4 → Bool,∑X : I,if R X ∧ 2≤ F X ∧ F X<7 then collisionFourthTerm d m C X else 0
  let L := ∑C : Fin 4 → Bool,∑X : I,if R X ∧ 2≤ Z X ∧ Z X≤5 ∧ ¬W X then collisionFourthTerm d m C X else 0
  have bound (z) (hz : z∈E) : (∑C : Fin 4 → Bool,∑X : I,
      if V X ∧ Z X=z ∧ W X then |collisionFourthTerm d m C X| else 0)≤ B := by
    have H := bin z hz
    apply le_trans _ H
    apply Finset.sum_le_sum
    intro C _
    apply Finset.sum_le_sum
    intro X _
    dsimp only [V,W,Z,F]
    by_cases he : (dimensionDeficit X.trees X.pattern).toNat=z
    · simp [he]
    · simp [he]
  have delta : |T-L|≤5*B := by
    dsimp only [T,L]
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑C : Fin 4 → Bool,∑X : I,∑z∈E,
      if V X ∧ Z X=z ∧ W X then |collisionFourthTerm d m C X| else 0)
    · apply Finset.sum_le_sum
      intro C _
      rw [←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro X _
      have member : Z X∈E ↔ 2≤ Z X ∧ Z X≤6 := Finset.mem_Icc
      have hn0 : 0≤∑z∈E,if V X ∧ Z X=z ∧ W X then |collisionFourthTerm d m C X| else 0 :=
        Finset.sum_nonneg fun _ _ => by split <;> positivity
      by_cases hR' : R X
      · have hV := hP X.1 hR'
        change V X at hV
        by_cases live : collisionFourthTerm d m C X=0
        · simp [live]
        have fpos : 2≤ F X := collisionFourthTerm_deficit hd C X live
        have he : F X=(Z X:ℤ) := by dsimp only [Z];omega
        by_cases hwin : W X
        · by_cases hcut : Z X≤6
          · have hfin := member.mpr ⟨by omega,hcut⟩
            have hF : F X<7 := by omega
            simp [hR',fpos,hF,hwin,hV,hfin]
          · have hF : ¬F X<7 := by omega
            simp only [hR',fpos,hF,true_and,false_and,and_false,ite_false,hwin,not_true_eq_false,sub_self,abs_zero]
            simpa only [hwin] using hn0
        · have neq : Z X≠6 := by
            intro hh
            apply hwin
            dsimp only [W]
            rw [hh]
            exact native_incidence_of_row_count hd (by decide : 2≤6) C X live hh (by omega)
          by_cases hZ : Z X≤5
          · have hF : F X<7 := by omega
            have hz2 : 2≤ Z X := by omega
            simp [hR',fpos,hF,hZ,hz2,hwin]
          · have hF : ¬F X<7 := by omega
            simp [hR',fpos,hF,hZ,hwin]
      · simp only [hR',false_and,ite_false,sub_self,abs_zero]
        exact hn0
    · calc _ = ∑z∈E,∑C : Fin 4 → Bool,∑X : I,if V X ∧ Z X=z ∧ W X then |collisionFourthTerm d m C X| else 0 := by
               simp_rw [Finset.sum_comm (s:=Finset.univ (α:=I)) (t:=E)]
               rw [Finset.sum_comm]
           _ ≤ ∑_z∈E,B := Finset.sum_le_sum bound
           _ = _ := by norm_num [E,Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
  have main := masked_native_fourth_sub_low hd hn hm hm' hR hC hvol hbig hγ hcal f hf hv P hP
  change |_-T|≤_ at main
  change |_-L|≤_
  apply (abs_sub_le _ T _).trans
  exact add_le_add main delta

/-- After subtracting the incidence-deficient terms of deficits two
through five, the remaining fourth trace costs at most a constant times
the square of the complete word volume divided by the dimension. -/
theorem masked_native_fourth_sub_sparse {d m n N : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (P : (Fin (n+2) → f.support) → Prop)
    (hP : ∀w : Fin (4*(n+2)) → f.support,(∀i,P (unflattenOriented (alternatingFlip 2) w i)) →
      ∀u,2*nativeGroupCost (alternatingFlip 2) w u+1≤ N) :
    |(∫v : Fin m → Fin d → ℝ,let A := ∑b : Bool,maskedNativeSector f P b v
       ((A*A.transpose)^2).trace ∂gaussianSample d m)-
      ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
       let z := (dimensionDeficit X.trees X.pattern).toNat
       if (∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)) ∧ 2≤ z ∧ z≤5 ∧
          ¬SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
       then collisionFourthTerm d m C X else 0| ≤ 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)+
       5*(3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))^2*((2:ℝ)^6000*(N:ℝ)^2/d) := by
  apply (masked_sparse_of_bin_bound hd hn hm hm' hR hC hvol hbig hγ hcal f hf hv P hP _
    (fun z hz => native_incidence_fourth (n:=n) hd hn (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2 hm hm' hR hC hvol hγ hcal f hf hv)).trans_eq
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
