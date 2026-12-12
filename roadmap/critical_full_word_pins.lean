import roadmap.critical_sparse_wick_remainder

/-! # Fourth-trace bounds at the original word frequency

Every full tail has an exceptional address. Its cost is bounded by the
word length times the average squared-coefficient cost of one tree.
Together with the four single-tree contacts this gives a quadratic
frequency bound on all native diagrams in the stated incidence window.
-/

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins HorizontalChainMoments

open private boundary_occurrence_neighbor group_at_last_next from roadmap.critical_source_contacts

/-- A full positive tail meets its source at one end and the adjacent
trace copy at the other. Its connected physical graph therefore also
contains an exceptional row or column. -/
theorem each_tail_has_exception {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (i : Fin 4) :
    ∃e : ChainGroupVertex (p:=p) flip (i,false),3≤(chainVertexGroups flip e.val).card := by
  let Z := horizontalSourceCircleClasses h i (horizontalSourceShape ts flip i).toShape.right
  have hs : (i,true)∈chainVertexGroups (p:=p) flip (.inr Z) :=
    (mem_vertexGroups ..).mpr ⟨_,rfl,horizontalCopyCircle_group ..⟩
  have ht : (i,false)∈chainVertexGroups (p:=p) flip (.inr Z) := by
    let τ := horizontalTailShapes ts flip i
    apply (mem_vertexGroups ..).mpr
    refine ⟨horizontalCopyCircleEquiv ts flip ⟨i,⟨(0:Fin (n+1)).succ,(τ 0).toShape.left⟩⟩,?_,?_⟩
    · exact (Quotient.sound (h i).1.2).symm
    · simpa only [Fin.succ_ne_zero,decide_false] using
        horizontalCopyCircle_group ts flip i ⟨(0 : Fin (n+1)).succ,(τ 0).toShape.left⟩
  let atPos (v : Fin 4) (j : Fin (n+2)) := finProdFinEquiv (v,j)
  let g := horizontalChainGroup (n:=n) flip
  let last := Fin.last (n+1)
  have grp (v : Fin 4) (j : Fin (n+2)) :
      g (atPos v j)=(v,decide (j=(if flip v then (0:Fin (n+2)).rev else 0))) := by
    unfold g atPos horizontalChainGroup
    simp only [Equiv.symm_apply_apply]
    cases flip v <;> simp [Fin.rev_eq_iff]
  let q (k : Fin (4*(n+2))) : ChainVertex p := .inr (Quotient.mk p.circle ⟨k,(Shapes ts k).right⟩)
  cases hf : flip i
  · have prev : g (atPos i last)=(i,false) := by simp [grp,hf,last,Fin.ext_iff]
    have he (b : Bool) : (i,b)≠g (atPos (nextIndex i) 0) := by
      rw [grp]
      intro hx
      have eq := congrArg Fin.val (congrArg Prod.fst hx)
      change i.val=(i.val+1)%4 at eq
      omega
    have ⟨h₁,h₂⟩ := boundary_occurrence_neighbor p flip (atPos i last)
    change g (atPos i last)∈chainVertexGroups flip (q (atPos i last)) at h₁
    change g (nextIndex (atPos i last))∈chainVertexGroups flip (q (atPos i last)) at h₂
    rw [prev] at h₁
    rw [show nextIndex (atPos i last)=atPos (nextIndex i) 0 from group_at_last_next n i] at h₂
    exact chain_group_has_exception_of_two_neighbors h W (i,false) (i,true) _ (by simp) (he _) (he _)
      ⟨_,ht⟩ ⟨_,h₁⟩ hs h₂
  · let pred : Fin 4 := ⟨(i.val+3)%4,Nat.mod_lt _ (by decide)⟩
    have hp : nextIndex pred=i := by
      apply Fin.ext
      change ((i.val+3)%4+1)%4=i.val
      omega
    have he (b : Bool) : (i,b)≠g (atPos pred last) := by
      rw [grp]
      intro hx
      have eq := congrArg Fin.val (congrArg Prod.fst hx)
      change i.val=(i.val+3)%4 at eq
      omega
    have first : g (atPos i 0)=(i,false) := by simp [grp,hf,Fin.ext_iff]
    have ⟨h₁,h₂⟩ := boundary_occurrence_neighbor p flip (atPos pred last)
    change g (atPos pred last)∈chainVertexGroups flip (q (atPos pred last)) at h₁
    change g (nextIndex (atPos pred last))∈chainVertexGroups flip (q (atPos pred last)) at h₂
    rw [show nextIndex (atPos pred last)=atPos (nextIndex pred) 0 from group_at_last_next n pred,hp,first] at h₂
    exact chain_group_has_exception_of_two_neighbors h W (i,false) (i,true) _ (by simp) (he _) (he _)
      ⟨_,ht⟩ ⟨_,h₂⟩ hs h₁

theorem native_tail_pin_positive {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (i : Fin 4) :
    let M := nativePinMembership (p:=p) flip
    1≤ rowCount M (i,false)+colCount M (i,false) := by
  intro M
  obtain ⟨⟨q,hu⟩,he⟩ := each_tail_has_exception h W i
  cases q with
  | inl r =>
    obtain ⟨t,ht⟩ := (numberedClasses_range (nativeRowGroups (p:=p) flip) r).mpr he
    have mem : (i,false)∈M.rows t := by change (i,false)∈nativeRowGroups flip (numberedClasses _ t);rw [ht];exact hu
    have pos : 0< rowCount M (i,false) := Fintype.card_pos_iff.mpr ⟨⟨t,mem⟩⟩
    omega
  | inr c =>
    obtain ⟨t,ht⟩ := (numberedClasses_range (nativeColGroups (p:=p) flip) c).mpr he
    have mem : (i,false)∈M.cols t := by change (i,false)∈nativeColGroups flip (numberedClasses _ t);rw [ht];exact hu
    have pos : 0< colCount M (i,false) := Fintype.card_pos_iff.mpr ⟨⟨t,mem⟩⟩
    omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
open private selected_word_price_bound from roadmap.critical_observed_profile
open private lowSourceBound from roadmap.critical_sparse_wick_remainder
open private jointBound from roadmap.critical_native_high_deficit

/-- A different number of prescribed addresses can be paid in each of
the four actual sources. The address counts are added before taking
the square root in the diagram bound. -/
theorem variable_source_sqrt_saving {N K : ℝ} (hN : 1≤ N) (hK : 0≤ K)
    (q : Fin 4 → ℕ) {k : ℕ} (hq : 2*k≤∑i,q i) (A B : ProfileGroup → ℝ)
    (hA : ∀u,0≤ A u) (hB : ∀u,0≤ B u) (tail : ∀i,A (i,false)≤ B (i,false))
    (src : ∀i,N^(q i)*A (i,true)≤ K*B (i,true)) :
    N^k*Real.sqrt (∏u,A u)≤ K^2*Real.sqrt (∏u,B u) := by
  have hn : 0≤ N := zero_le_one.trans hN
  have h (i : Fin 4) : N^(q i)*∏b : Bool,A (i,b) ≤ K*∏b : Bool,B (i,b) := by
    rw [Fintype.prod_bool,Fintype.prod_bool]
    calc _ = (N^(q i)*A (i,true))*A (i,false) := by ring
         _ ≤ (K*B (i,true))*B (i,false) := mul_le_mul (src i) (tail i) (hA _) (mul_nonneg hK (hB _))
         _ = _ := by ring
  have H := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => mul_nonneg (pow_nonneg hn _) (Finset.prod_nonneg fun _ _ => hA _)) (fun i _ => h i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,←Fintype.prod_prod_type,←Fintype.prod_prod_type] at H
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hn _) (Real.sqrt_nonneg _))
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
  simp only [mul_pow,Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hA _),
    Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hB _),←pow_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by simpa only [Nat.mul_comm k 2] using hq))
    (Finset.prod_nonneg fun _ _ => hA _)).trans H

set_option maxHeartbeats 1200000 in
/-- Eight native source/tail kernels on the *observed* volume window.
This uses no hypothesis on the product of worst-case word length and
largest retained tree. -/
theorem fixed_profile_variable_source_saving {r c d m n N : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f≤1)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M)
    (q : Fin 4 → ℕ) {k : ℕ} (hc : 2*k≤∑i,q i) (hN : 1≤ N) (K : ℝ) (hK : 0≤ K)
    (hsource : ∀i,q i≤ rowCount M (i,true)+colCount M (i,true))
    (hmom : ∀i,(3:ℝ)^(q i)*(∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^(q i))≤ K) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    let κ (u : ProfileGroup) (F : FourierIndex d m) := if 2*rowVolume F+1≤ N then eightKernel f n u F else 0
    (N:ℝ)^k*profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u) κ ≤
      K^2*
        Real.sqrt (∏u,recoveredGroupSquare d m N (R u) (C u)) := by
  intro R C κ
  let v (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) :=
    if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
  have eq (u : ProfileGroup) (F : FourierIndex d m) : |groupKernel wordShape
      (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F|=κ u F := by
    have eq := word_cost_filter_commutes (groupLength_pos n u) (fun w : Fin (groupLength n u) → f.support => ∏l,|f (w l).val|)
      (fun q => 2*q+1≤ N) F
    let P (q : ℕ) : Prop := 2*q+1≤ N
    have hv' : v u=(fun w : Fin (groupLength n u) → f.support =>
        @ite ℝ (P (∑l,(w l).val.cost)) (Classical.propDecidable _) (∏l,|f (w l).val|) 0) := by
      funext w
      by_cases h : 2*(∑l,(w l).val.cost)+1≤ N <;> simp [v,P,h]
    have he : groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F=κ u F := by
      rw [hv']
      apply eq.trans
      dsimp only [κ]
      split_ifs <;> first | rfl | omega
    rw [he,abs_of_nonneg]
    dsimp only [κ]
    split_ifs
    · exact eightKernel_nonneg f n _ _
    · exact le_rfl
  have hb := fixed_profile_signed_word_prices (n:=n) hd hγ hcal f hf v M rs cs T
  simp only [eq] at hb
  let A (u : ProfileGroup) := signedWordPrice d m (R u) (C u) (groupLength n u) γ f (v u)
  let B (u : ProfileGroup) := recoveredGroupSquare d m N (R u) (C u)
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg (Nat.cast_nonneg N) k)).trans
  apply variable_source_sqrt_saving (by exact_mod_cast hN) hK q hc A B
  · intro u
    dsimp only [A,signedWordPrice]
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ _)) (sq_nonneg _)))) (by positivity)
  · intro u
    dsimp only [B,recoveredGroupSquare];positivity
  · exact fun i => selected_word_price_bound hγ (groupLength_pos n (i,false)) f hv
  · intro i
    apply (source_address_moment (d:=d) (m:=m) (N:=N) (hsource i) hγ f).trans
    exact mul_le_mul_of_nonneg_right (hmom i) (by dsimp only [B,recoveredGroupSquare];positivity)

private theorem ordered_word_first_cost {α : Type*} [Fintype α] (j : ℕ) (p c : α → ℝ)
    (hp : ∀a,0≤ p a) (hc : ∀a,0≤ c a) (hm : ∑a,p a≤1) :
    (∑w : Fin j → α,(∏l,p (w l))*(∑l,c (w l)))≤(j:ℝ)*∑a,p a*c a := by
  have hM : 0≤∑a,p a*c a := Finset.sum_nonneg (fun a _ => mul_nonneg (hp a) (hc a))
  have slot (i : Fin j) : (∑w : Fin j → α,(∏l,p (w l))*c (w i))≤∑a,p a*c a := by
    let F := fun (l : Fin j) x => p x*(if l=i then c x else 1)
    have he (w : Fin j → α) : ∏l,F l (w l)=(∏l,p (w l))*c (w i) := by
      simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    simp_rw [←he]
    rw [←Fintype.prod_sum,←Finset.mul_prod_erase Finset.univ (fun l => ∑x,F l x) (Finset.mem_univ i)]
    simp only [F,ite_true]
    apply mul_le_of_le_one_right hM
    apply Finset.prod_le_one₀
    · exact fun l _ => Finset.sum_nonneg fun t _ => mul_nonneg (hp _) (by split <;> first | exact hc _ | norm_num)
    · intro l hl
      simpa only [ite_eq_right (Finset.ne_of_mem_erase hl),mul_one] using hm
  calc
    _ = ∑i : Fin j,∑w : Fin j → α,(∏l,p (w l))*c (w i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑_i : Fin j,∑a,p a*c a := Finset.sum_le_sum (fun i _ => slot i)
    _ = _ := by simp

/-- A pin anywhere in the full tail costs an actual word location times
the first tree-cost moment; the radius of the truncation is independent
of this average. -/
theorem tail_pin_cost_saving {d m a b N j : ℕ} (hj : 0< j) (hab : 1≤ a+b) {γ : ℝ} (hγ : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hv : VerticalTailVariance.orderedMass γ f≤1) :
    let v (w : Fin j → f.support) := if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
    (N:ℝ)*signedWordPrice d m a b j γ f v ≤
      ((3:ℝ)*j*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))*recoveredGroupSquare d m N a b := by
  intro v
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  let c (t : f.support) := (t.val.cost:ℝ)
  have hp t : 0≤ p t := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hm : ∑t,p t≤1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hv
  have word := ordered_word_first_cost j p c hp (fun t => Nat.cast_nonneg _) hm
  let L (w : Fin j → f.support) := ∑l,(w l).val.cost
  have term (w : Fin j → f.support) :
      (N:ℝ)*((((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*γ^(L w)*(v w)^2) ≤
        (3*(N:ℝ)^(a+b))*((∏l,p (w l))*(∑l,c (w l))) := by
    have geo := (TerminalChain.word_fourier_geometry hj w).2.2.2
    have hpos : 0< L w := (w ⟨0,hj⟩).val.cost_pos.trans_le (Finset.single_le_sum
      (f:=fun l => (w l).val.cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    by_cases he : 2*L w+1≤ N
    · have num : (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b≤
          3*L w*N^(a+b-1) := by
        calc _ ≤ (2*L w+1)^a*(2*L w+1)^b := Nat.mul_le_mul
                 ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (geo.1.le.trans (by dsimp [L];omega)) _))
                 ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left geo.2.le _))
             _ = (2*L w+1)*(2*L w+1)^(a+b-1) := by rw [←pow_add,←pow_succ'];congr 1;omega
             _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left he _)
      have hreal : (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)≤
          3*(L w:ℝ)*(N:ℝ)^(a+b-1) := by exact_mod_cast num
      have vv : v w=∏l,|f (w l).val| := ite_eq_left he
      rw [vv,←Finset.prod_pow]
      simp only [sq_abs]
      have hq : γ^(L w)*(∏l,(f (w l).val)^2)=∏l,p (w l) := by
        simp only [p,L,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      rw [mul_assoc _ (γ^_),hq]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreal (Finset.prod_nonneg fun i _ => hp _)) (Nat.cast_nonneg _)).trans_eq
      have cost : (L w:ℝ)=∑l,c (w l) := by simp [L,c]
      have exp : (N:ℝ)^(a+b)=N*(N:ℝ)^(a+b-1) := by nth_rw 1 [show a+b=(a+b-1)+1 by omega];rw [pow_succ']
      rw [exp,cost];ring
    · have vv : v w=0 := ite_eq_right he
      rw [vv,zero_pow (by decide : 2≠0),mul_zero,mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Finset.prod_nonneg fun i _ => hp _) (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _))
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => term w)
  rw [←Finset.mul_sum,←Finset.mul_sum] at bound
  have hb := bound.trans (mul_le_mul_of_nonneg_left word (by positivity : 0≤3*(N:ℝ)^(a+b)))
  unfold signedWordPrice recoveredGroupSquare
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ = (8^(1+4*a+2*b)*(4*(d:ℝ)))*((N:ℝ)*∑w : Fin j → f.support,
        (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*γ^(L w)*(v w)^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
       _ = _ := by dsimp only [p,c];ring

/-- A different number of prescribed addresses can be paid in each of
the four actual sources. The address counts are added before taking
the square root in the diagram bound. -/
theorem full_word_sqrt_saving {N K D : ℝ} (hN : 1≤ N) (hK : 0≤ K) (hD : 0≤ D)
    (q : Fin 4 → ℕ) {k : ℕ} (hq : 2*k≤∑i,q i) (A B : ProfileGroup → ℝ)
    (hA : ∀u,0≤ A u) (hB : ∀u,0≤ B u) (tail : ∀i,N*A (i,false)≤ D*B (i,false))
    (src : ∀i,N^(q i)*A (i,true)≤ K*B (i,true)) :
    N^(k+2)*Real.sqrt (∏u,A u)≤(K*D)^2*Real.sqrt (∏u,B u) := by
  have hn : 0≤ N := zero_le_one.trans hN
  have h (i : Fin 4) : N^(q i+1)*∏b : Bool,A (i,b) ≤ K*D*∏b : Bool,B (i,b) := by
    rw [Fintype.prod_bool,Fintype.prod_bool]
    calc _ = (N^(q i)*A (i,true))*(N*A (i,false)) := by rw [pow_succ];ring
         _ ≤ (K*B (i,true))*(D*B (i,false)) := mul_le_mul (src i) (tail i) (mul_nonneg hn (hA _)) (mul_nonneg hK (hB _))
         _ = _ := by ring
  have H := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => mul_nonneg (pow_nonneg hn _) (Finset.prod_nonneg fun _ _ => hA _)) (fun i _ => h i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,←Fintype.prod_prod_type,←Fintype.prod_prod_type] at H
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hn _) (Real.sqrt_nonneg _))
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
  simp only [mul_pow,Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hA _),
    Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hB _),←pow_mul]
  have total : (k+2)*2≤∑i : Fin 4,(q i+1) := by
    rw [Finset.sum_add_distrib];simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one];omega
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN total)
    (Finset.prod_nonneg fun _ _ => hA _)).trans (by simpa only [mul_pow] using H)

set_option maxHeartbeats 1200000 in
/-- Eight native source/tail kernels on the *observed* volume window.
This uses no hypothesis on the product of worst-case word length and
largest retained tree. -/
theorem fixed_profile_full_word_saving {r c d m n N : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f≤1)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M)
    (q : Fin 4 → ℕ) {k : ℕ} (hc : 2*k≤∑i,q i) (hN : 1≤ N) (K : ℝ) (hK : 0≤ K)
    (hsource : ∀i,q i≤ rowCount M (i,true)+colCount M (i,true))
    (htail : ∀i,1≤ rowCount M (i,false)+colCount M (i,false))
    (hmom : ∀i,(3:ℝ)^(q i)*(∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^(q i))≤ K) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    let κ (u : ProfileGroup) (F : FourierIndex d m) := if 2*rowVolume F+1≤ N then eightKernel f n u F else 0
    (N:ℝ)^(k+2)*profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u) κ ≤
      (K*((3:ℝ)*(n+1:ℕ)*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)))^2*
        Real.sqrt (∏u,recoveredGroupSquare d m N (R u) (C u)) := by
  intro R C κ
  let v (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) :=
    if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
  have eq (u : ProfileGroup) (F : FourierIndex d m) : |groupKernel wordShape
      (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F|=κ u F := by
    have eq := word_cost_filter_commutes (groupLength_pos n u) (fun w : Fin (groupLength n u) → f.support => ∏l,|f (w l).val|)
      (fun q => 2*q+1≤ N) F
    let P (q : ℕ) : Prop := 2*q+1≤ N
    have hv' : v u=(fun w : Fin (groupLength n u) → f.support =>
        @ite ℝ (P (∑l,(w l).val.cost)) (Classical.propDecidable _) (∏l,|f (w l).val|) 0) := by
      funext w
      by_cases h : 2*(∑l,(w l).val.cost)+1≤ N <;> simp [v,P,h]
    have he : groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F=κ u F := by
      rw [hv']
      apply eq.trans
      dsimp only [κ]
      split_ifs <;> first | rfl | omega
    rw [he,abs_of_nonneg]
    dsimp only [κ]
    split_ifs
    · exact eightKernel_nonneg f n _ _
    · exact le_rfl
  have hb := fixed_profile_signed_word_prices (n:=n) hd hγ hcal f hf v M rs cs T
  simp only [eq] at hb
  let A (u : ProfileGroup) := signedWordPrice d m (R u) (C u) (groupLength n u) γ f (v u)
  let B (u : ProfileGroup) := recoveredGroupSquare d m N (R u) (C u)
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg (Nat.cast_nonneg N) (k+2))).trans
  apply full_word_sqrt_saving (by exact_mod_cast hN) hK (by positivity) q hc A B
  · intro u
    dsimp only [A,signedWordPrice]
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ _)) (sq_nonneg _)))) (by positivity)
  · intro u
    dsimp only [B,recoveredGroupSquare];positivity
  · exact fun i => tail_pin_cost_saving (N:=N) (d:=d) (m:=m) (Nat.zero_lt_succ n) (htail i) hγ f hv
  · intro i
    apply (source_address_moment (d:=d) (m:=m) (N:=N) (hsource i) hγ f).trans
    exact mul_le_mul_of_nonneg_right (hmom i) (by dsimp only [B,recoveredGroupSquare];positivity)

/-- Native labeled mass with the actual row and column incidence constraint. -/
theorem incidence_word_profile_stratum {d m n N z : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hz : 2≤ z) (hz' : z≤6) (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (C : Fin 4 → Bool) :
    16*((N:ℝ)^4*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ SourceIncidenceWindow z (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2)) then
      nativeSectorMass l else 0)) ≤ ((3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))*((3:ℝ)*(n+1:ℕ)*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)))^2*((2:ℝ)^6000*(N:ℝ)^4/d) := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let V (F : ProfileGroup → FourierIndex d m) := ∀u,2*rowVolume (F u)+1≤ N
  let K : ℝ := 3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  let D : ℝ := (3:ℝ)*(n+1:ℕ)*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  let Wn (l : L) := SourceIncidenceWindow z (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2))
  let Q {a b : ℕ} (M : PinMembership a b) := SourceIncidenceWindow z M ∧ (∀i,1≤ rowCount M (i,true)+colCount M (i,true)) ∧ ∀i,1≤ rowCount M (i,false)+colCount M (i,false)
  let good (l : L) := V (recoveredSectorTables l) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l ∧ Wn l
  let cover (P : JointProfileSpace z m d) (l : L) := ProfileFits N (jointProfileForget P) (recoveredSectorTables l) ∧
    V (recoveredSectorTables l) ∧ P.1.val≤8*N ∧ P.2.1.val≤8*N ∧ Q P.2.2.1
  have hc (l : L) (hl : good l) : ∃P,cover P l := by
    obtain ⟨hw,he,hLive,hwn⟩ := hl
    obtain ⟨W,hW⟩ := hLive.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hW
    change 2≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    obtain ⟨⟨r,c,M,pl,T⟩,hfits,hT,hr,hc,hM⟩ := native_sector_joint_profile_cover_for l W z
      (by unfold nativeSectorDeficit at he;omega) hw (@Q) ⟨hwn,fun i => native_source_pin_positive l.2.property W i,fun i => native_tail_pin_positive l.2.property W i⟩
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
  change 16*((N:ℝ)^4*_ )≤(K*D)^2*_
  rw [factor]
  have weights : (N:ℝ)^4*(∑l : L,@ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0)≤
      (K*D)^2*(∑P : JointProfileSpace z m d,lowSourceBound N P) := by
    apply (mul_le_mul_of_nonneg_left (sum_le_cover good cover sectorWeight sectorWeight_nonneg hc) (pow_nonneg (Nat.cast_nonneg N) 4)).trans
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    rintro ⟨r,c,M,⟨rs,cs⟩,T⟩ _
    let P : ProfileSpace z m d := ⟨r,c,M,⟨rs,cs⟩,T.val⟩
    apply (mul_le_mul_of_nonneg_left (sector_mass_by_tables f C (alternatingFlip 2)
      (fun F => ProfileFits N P F ∧ V F ∧ r.val≤8*N ∧ c.val≤8*N ∧ Q M)) (pow_nonneg (Nat.cast_nonneg N) 4)).trans
    by_cases hok : Valid M N z ∧ r.val≤8*N ∧ c.val≤8*N ∧ Q M
    · unfold lowSourceBound
      rw [ite_eq_left hok.2.2.2.1]
      unfold jointBound
      rw [ite_eq_left ⟨hok.1,hok.2.1,hok.2.2.1⟩]
      apply le_trans _ (fixed_profile_full_word_saving (n:=n) (N:=N) hd hγ hcal f hf hv M rs cs T.val (fun _ => 1) (k:=2) (by norm_num) hn K (by dsimp only [K];positivity) hok.2.2.2.2.1 hok.2.2.2.2.2 (fun _ => by simp only [pow_one];exact le_rfl))
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg N) 4)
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
    _ = (16*16^(12*z+36))*((N:ℝ)^4*(∑l : L,@ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0)) := by ring
    _ ≤ (16*16^(12*z+36))*((K*D)^2*(∑P : JointProfileSpace z m d,lowSourceBound N P)) :=
      mul_le_mul_of_nonneg_left weights (by positivity)
    _ = (K*D)^2*(16*16^(12*z+36)*(∑P : JointProfileSpace z m d,lowSourceBound N P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (low_source_profile_sum hd hn hz hz' hm hm' hR hC hvol) (sq_nonneg _)

open private number_sum from graph.polynomial.horizontal.profile_asymptotics

/-- Extra group incidences after removing the first three members of
each exceptional class. A repeated row costs two coordinate dimensions. -/
def excessOverThree {r c : ℕ} (M : PinMembership r c) :=
  2*(∑i,((M.rows i).card-3))+(∑j,((M.cols j).card-3))

/-- Every occurrence above three in a native exceptional class saves
two units of the crude inventory bound. -/
theorem incidence_exact_with_multiplicity {r c z : ℕ} {M : PinMembership r c}
    (h : 2*(∑u,rowCount M u)+(∑u,colCount M u)=4*r+2*c+2*z+6) (rows : ∀i,3≤(M.rows i).card) (cols : ∀j,3≤(M.cols j).card) :
    2*(∑u,rowCount M u)+(∑u,colCount M u)+2*excessOverThree M=6*z+18 := by
  have sum {s : ℕ} (G : Fin s → Finset ProfileGroup) (hs : ∀j,3≤(G j).card) :
      (∑j,((G j).card-3))+3*s=∑u,Fintype.card {i // u∈G i} := by
    rw [number_sum]
    calc
      _ = (∑j,((G j).card-3))+∑_ : Fin s,3 := by simp [Nat.mul_comm]
      _ = _ := by rw [←Finset.sum_add_distrib];exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hs j)
  have hr : (∑i,((M.rows i).card-3))+3*r=(∑u,rowCount M u) := sum _ rows
  have hc : (∑i,((M.cols i).card-3))+3*c=(∑u,colCount M u) := sum _ cols
  unfold excessOverThree
  omega

/-- The finite low-incidence estimate applies to every diagram meeting
the combined row and multiplicity threshold. -/
theorem incidence_window_of_multiplicity {r c N z : ℕ} {M : PinMembership r c}
    (h : Valid M N z) (hz : 2≤ z) (rows : ∀i,3≤(M.rows i).card) (cols : ∀j,3≤(M.cols j).card)
    (budget : 34≤6*z+(∑u,rowCount M u)+2*excessOverThree M) : SourceIncidenceWindow z M := by
  have H := incidence_exact_with_multiplicity h.surplus rows cols
  unfold SourceIncidenceWindow
  omega

/-- High multiplicity of one physical column saves two exceptional
incidences in each unit of the native profile even when there are no
exceptional rows. -/
theorem nonzero_column_surplus {r c : ℕ} (M : PinMembership r c) (j : Fin c)
    (hj : 4≤(M.cols j).card) : 1≤ excessOverThree M := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (M.cols j).card-3)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold excessOverThree
  omega

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision HorizontalChainMoments EllipsoidFitting.Graph.HorizontalJoin HorizontalPins Matrix MeasureTheory
open private collision_fourth_pattern_bins masked_sparse_of_bin_bound from roadmap.critical_sparse_wick_remainder
noncomputable local instance fullWordPinsWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) : Fintype (OverlapWickWitness p) := Fintype.ofFinite _

set_option maxHeartbeats 1800000 in
/-- The absolute native fourth-trace mass of a fixed low deficit in the
source-paid incidence window. The finite threshold depends only on the
original dimension deficit and the eight groups' exceptional addresses. -/
theorem native_incidence_word_fourth {d m n N z : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hz : 2≤ z) (hz' : z≤6) (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1) :
    (∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
      if (∀u,2*nativeGroupCost (alternatingFlip 2) X.1 u+1≤ N) ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
        SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) then
        |collisionFourthTerm d m C X| else 0) ≤
      ((3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))*((3:ℝ)*(n+1:ℕ)*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)))^2*((2:ℝ)^6000/d) := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let V (w : Fin (4*(n+2)) → f.support) := ∀u,2*nativeGroupCost (alternatingFlip 2) w u+1≤ N
  let Win (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
      SourceIncidenceWindow z (nativePinMembership (p:=p) (alternatingFlip 2))
  let K : ℝ := 3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  let D : ℝ := (3:ℝ)*(n+1:ℕ)*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  let A (C : Fin 4 → Bool) := ∑X : I, if V X.1 ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧ Win X.1 X.pattern
    then |collisionFourthTerm d m C X| else 0
  let B := (K*D)^2*((2:ℝ)^6000/d)
  have hn0 : (0:ℝ)< N := by exact_mod_cast hn
  have per (C : Fin 4 → Bool) : 16*A C≤ B := by
    have H := incidence_word_profile_stratum (n:=n) hd hn hz hz' hm hm' hR hC hvol hγ hcal f hf hv C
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
    apply (mul_le_mul_iff_right₀ (pow_pos hn0 4)).mp
    calc (N:ℝ)^4*(16*A C) = 16*((N:ℝ)^4*A C) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left raw' (pow_nonneg (Nat.cast_nonneg N) 4)) (by norm_num : (0:ℝ)≤16)
         _ ≤ _ := H
         _ = (N:ℝ)^4*B := by dsimp only [B,K,D];ring
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => per C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card (Fin 4 → Bool)=16 by simp] at all
  change (∑C,A C)≤ B
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp (by simpa only [Nat.cast_ofNat] using all)

/-- A contributing fourth-trace term with the stated multiplicity and row
counts is already in the incidence window of the original labeled estimate. -/
theorem native_incidence_of_multiplicity {n d m z : ℕ} {f : DerivationTree →₀ ℝ}
    (hd : 0< d) (hz : 2≤ z) (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hl : collisionFourthTerm d m C X≠0) (hdim : (dimensionDeficit X.trees X.pattern).toNat=z)
    (paid : let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
      34≤6*z+(∑u,rowCount M u)+2*excessOverThree M) :
    SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) := by
  let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
  have hmin := collisionFourthTerm_deficit hd C X hl
  have hs : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    simp only [collisionFourthTerm] at hl
    split at hl
    next H => exact H.1
    next => exact False.elim (hl rfl)
  have hD : dimensionDeficit X.trees X.pattern=z := by omega
  have he := incidence_exact_with_multiplicity (M:=M) (native_inventory_bounds hs X.witness z hD).1
    (fun i => (numberedClasses_range (nativeRowGroups (p:=X.pattern) (alternatingFlip 2)) _).mp ⟨i,rfl⟩)
    (fun i => (numberedClasses_range (nativeColGroups (p:=X.pattern) (alternatingFlip 2)) _).mp ⟨i,rfl⟩)
  change 34≤6*z+(∑u,rowCount M u)+2*excessOverThree M at paid
  change (∑u,rowCount M u)+(∑u,colCount M u)≤12*(z-2)+8
  omega

/-- At the original positive frequency the controlled diagrams use the square of the frequency and the fourth power of the first tree-cost moment. -/
theorem masked_native_fourth_sub_sparse_frequency {d m n N : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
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
       5*(3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))^4*((n+1:ℕ):ℝ)^2*((2:ℝ)^6000/d) := by
  apply (masked_sparse_of_bin_bound hd hn hm hm' hR hC hvol hbig hγ hcal f hf hv P hP _
    (fun z hz => native_incidence_word_fourth (n:=n) hd hn (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2 hm hm' hR hC hvol hγ hcal f hf hv)).trans_eq
  push_cast
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
