import graph.vertical.root.pair.exact_cut_mark_ledger
import graph.vertical.root.pair.free.pruning_all_row_support
import graph.vertical.root.pair.normalized.marker_pair_bounds
import graph.multi.walk.clean.marked_gap
import graph.multi.walk.clean.marked_skeleton_run_bound

/-!
# Geometric code bound

This module collects the following parts, each in its own section:

- `ghost_charge`: The sharp ghost-row charge on genuine normalized mixed words
- `weighted_response`: The canonical Gaussian Code half-base funds the genuinely weighted whole response. All hit orientations cancel exactly; no length-dependent unweighting factor is introduced. The numerical finite-base 
- `geometric_code_bound`: The canonical Code cap is applied AFTER the complete actual signed gap response. Its row half-base pays geometric summation, retaining the same terminal continuation cost, both collision ranks and hit
-/

/-! ## `ghost_charge` -/

section

/-! # The sharp ghost-row charge on genuine normalized mixed words

Proper original sources supply their real four-slot row degree. Canonical
all-singleton pruning supplies the all-row support lower bound, including
protected classes. The exact cut-mark ledger therefore applies directly to
the actual SAME-source normalized word, with no singleton or charge premise.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer ProtectedFreeEar
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem properSourceRows_positive (τ : B→ FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c := by
  intro b q
  have h4:=degreeFourRows_of_horizontalShape (hshape b) q q.isLt
  change (∑c : Fin ((τ b).interior+2),(τ b).edge q c)=4 at h4
  omega

 theorem reducedWord_ghost_charge {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (X : Word τ k next d m l) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) :
    (Finset.univ.filter (fun b : B=>k b≠0)).card≤
      (cutGhostMarkedCopies τ l k X.1).card+(normalUncutGhostCopies τ l k X.1).card+
        2*generatedRowContinuationCost τ k l X.1+uncutCircleContinuationCost τ l k X.1 := by
  exact ghostCopies_card_le_exact_mark_row_uncut_charge τ k l X.2.sourceRows X.2.sourceCircles
    X.2.walkRows X.2.gramCircles X.2.outerLeft X.2.outerRight X.2.pairing hshape X.2.anchor
    (ProtectedFreePruning.reduced_rowSupport_card_ge_two τ k next X (properSourceRows_positive τ hshape) hred)

 theorem normalizedWord_ghost_charge {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (X : Configuration τ k next d m) (hshape : ∀b,ProperHorizontalShape (τ b)) :
    let Y:=ProtectedFreePruning.normalize τ k next X
    (Finset.univ.filter (fun b : B=>k b≠0)).card≤
      (cutGhostMarkedCopies τ Y.1 k Y.2.1).card+(normalUncutGhostCopies τ Y.1 k Y.2.1).card+
        2*generatedRowContinuationCost τ k Y.1 Y.2.1+uncutCircleContinuationCost τ Y.1 k Y.2.1 := by
  exact reducedWord_ghost_charge τ k next (ProtectedFreePruning.normalize τ k next X).2 hshape
    (ProtectedFreePruning.normalize_reduced τ k next X)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `weighted_response` -/

section

/-! The canonical Gaussian Code half-base funds the genuinely weighted
whole response. All hit orientations cancel exactly; no length-dependent
unweighting factor is introduced. The numerical finite-base condition is
kept explicit for application to the proved original profile domain. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {K n : ℕ}
noncomputable local instance canonicalWeightedResponseQuotientFintype
    {A : Type} [Finite A] (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
  (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) n)
  (h : Fin n→ℕ)

private theorem canonical_half_scalar (γ : ℝ) (b H : ℕ) :
    ((2 : ℝ)^H)^2*(γ/2)^(b+2*H)=(1/2 : ℝ)^b*γ^(b+2*H) := by
  have ht : ((2 : ℝ)^H)^2=(2 : ℝ)^(2*H) := by
    rw [←pow_mul,Nat.mul_comm H 2]
  rw [ht]
  simp only [pow_add,div_pow,one_pow]
  field_simp

/-- Exact canonical row funding after the whole gap response has been
formed. The signed integer reserve is the same terminal's actual reserve. -/
theorem normalizedRetained_weighted_response_square
    (c : NormalizedRetainedRowCode σ κ T h)
    {γ : ℝ} (hγ : 0 < γ) (d : ℕ) (response : ℝ) :
    (gramFiniteFeatureScale d)^(normalizedRetainedPairedBase σ κ T h)*
      ((2 : ℝ)^(∑i : Fin n,h i)*(γ/2)^Nat.card (Quotient (terminal c))*response)^2=
    (1/2 : ℝ)^(∑j : Fin K⊕Fin K,T.length j)*
      (γ/2)^(normalizedRetainedRowReserve σ κ T h c)*
        ((gramFiniteFeatureScale d*γ)^(normalizedRetainedPairedBase σ κ T h)*response^2) := by
  have hβ : γ/2≠0:=ne_of_gt (by positivity : 0 < γ/2)
  rw [mul_pow,mul_pow,normalizedRetained_squared_aspect_split σ κ T h c (γ/2) hβ]
  have hs:=canonical_half_scalar γ (∑j : Fin K⊕Fin K,T.length j) (∑i : Fin n,h i)
  change ((2 : ℝ)^(∑i : Fin n,h i))^2*(γ/2)^(normalizedRetainedPairedBase σ κ T h)=
    (1/2 : ℝ)^(∑j : Fin K⊕Fin K,T.length j)*γ^(normalizedRetainedPairedBase σ κ T h) at hs
  rw [mul_pow]
  calc
    _=(gramFiniteFeatureScale d)^(normalizedRetainedPairedBase σ κ T h)*
        ((((2 : ℝ)^(∑i : Fin n,h i))^2*(γ/2)^(normalizedRetainedPairedBase σ κ T h))*
          (γ/2)^(normalizedRetainedRowReserve σ κ T h c))*response^2:=by ring
    _=_:=by rw [hs];ring

/-- A weighted response bound transfers with only the constant finite-
feature reserve. Its actual numeric base domain is proved separately. -/
theorem normalizedRetained_weighted_response_square_le
    (c : NormalizedRetainedRowCode σ κ T h)
    {γ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : 2 ≤ d)
    (hbase : 2*normalizedRetainedPairedBase σ κ T h ≤ d)
    (response C : ℝ)
    (hresponse : (gramFiniteFeatureScale d*γ)^(normalizedRetainedPairedBase σ κ T h)*response^2 ≤ C) :
    ((2 : ℝ)^(∑i : Fin n,h i)*(γ/2)^Nat.card (Quotient (terminal c))*response)^2 ≤
      2*(1/2 : ℝ)^(∑j : Fin K⊕Fin K,T.length j)*
        (γ/2)^(normalizedRetainedRowReserve σ κ T h c)*C := by
  have hf:=finiteFeatureScale_pow_ge_half hd hbase
  have he:=normalizedRetained_weighted_response_square σ κ T h c hγ d response
  have hp : 0 ≤ (1/2 : ℝ)^(∑j : Fin K⊕Fin K,T.length j)*
      (γ/2)^(normalizedRetainedRowReserve σ κ T h c):=by positivity
  have hu:=mul_le_mul_of_nonneg_left hresponse hp
  rw [←he] at hu
  have hl:=mul_le_mul_of_nonneg_right hf
    (sq_nonneg ((2 : ℝ)^(∑i : Fin n,h i)*(γ/2)^Nat.card (Quotient (terminal c))*response))
  nlinarith only [hu,hl]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `geometric_code_bound` -/

section

/-! The canonical Code cap is applied AFTER the complete actual signed
gap response. Its row half-base pays geometric summation, retaining the
same terminal continuation cost, both collision ranks and hit support. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState

private theorem geometric_reserve_le_eight (S K k r : ℕ) {β : ℝ}
    (hβ : 1/8 ≤ β) (hβ1 : β ≤ 1) :
    β^((S : ℤ)+2*(K : ℤ)-(k : ℤ)-2*(r : ℤ)) ≤ (8 : ℝ)^(k+2*r) := by
  have hβ0 : 0 < β:=by linarith
  have hi:=inv_anti₀ (by norm_num : (0 : ℝ) < 1/8) hβ
  norm_num at hi
  have he : (S : ℤ)+2*(K : ℤ)-(k : ℤ)-2*(r : ℤ)=
      ((S+2*K : ℕ) : ℤ)-((k+2*r : ℕ) : ℤ) := by omega
  rw [he,zpow_sub₀ hβ0.ne',zpow_natCast,zpow_natCast,div_eq_mul_inv,←inv_pow]
  calc
    _ ≤ 1*(8 : ℝ)^(k+2*r) := mul_le_mul
      (pow_le_one₀ hβ0.le hβ1) (pow_le_pow_left₀ (inv_nonneg.mpr hβ0.le) hi _)
      (pow_nonneg (inv_nonneg.mpr hβ0.le) _) (by norm_num)
    _=_:=one_mul _

private theorem geometric_half_base_le (B n : ℕ) (hB : 2*n ≤ B) :
    (1/2 : ℝ)^B*49^n ≤ (49/4 : ℝ)^n := by
  have he : B=2*n+(B-2*n):=by omega
  have hh : (1/2 : ℝ)^(B-2*n) ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (1/2 : ℝ)^(2*n)*49^n=(49/4 : ℝ)^n := by
    rw [pow_mul,←mul_pow]
    norm_num
  calc
    _=((1/2 : ℝ)^(2*n)*49^n)*(1/2 : ℝ)^(B-2*n) := by
      conv_lhs => rw [he,pow_add]
      ring
    _ ≤ ((1/2 : ℝ)^(2*n)*49^n)*1:=mul_le_mul_of_nonneg_left hh (by positivity)
    _=_:=by rw [mul_one,hp]

private theorem geometric_row_abs_le (B n H k r K : ℕ) (A z : ℝ)
    (hA : 0 ≤ A) (hB : 2*n ≤ B)
    (hz : z^2 ≤ 2*(1/2 : ℝ)^B*8^(k+2*r)*A^(2*K)*49^(n+H)) :
    |z| ≤ 2*A^K*(7/2 : ℝ)^n*7^H*8^(k+r) := by
  have hd:=geometric_half_base_le B n hB
  have h8 : (8 : ℝ)^(k+2*r) ≤ ((8 : ℝ)^(k+r))^2 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hm:=mul_le_mul hd h8 (by positivity : (0 : ℝ) ≤ 8^(k+2*r))
    (by positivity : (0 : ℝ) ≤ (49/4 : ℝ)^n)
  have hh:=mul_le_mul_of_nonneg_left hm
    (show (0 : ℝ) ≤ 2*A^(2*K)*49^H by positivity)
  have hp (x : ℝ) (j : ℕ) : (x^j)^2=(x^2)^j := by
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul]
  have hAK : (A^K)^2=A^(2*K) := by rw [←pow_mul,Nat.mul_comm K 2]
  have htarget : (2*A^K*(7/2 : ℝ)^n*7^H*8^(k+r))^2=
      4*(49/4 : ℝ)^n*((8 : ℝ)^(k+r))^2*A^(2*K)*49^H := by
    simp only [mul_pow]
    rw [hAK,hp (7/2) n,hp 7 H]
    norm_num
    ring
  have hsmall : 2*A^(2*K)*49^H*((49/4 : ℝ)^n*((8 : ℝ)^(k+r))^2) ≤
      4*(49/4 : ℝ)^n*((8 : ℝ)^(k+r))^2*A^(2*K)*49^H := by
    have hnon : (0 : ℝ) ≤ (49/4 : ℝ)^n*((8 : ℝ)^(k+r))^2*A^(2*K)*49^H:=by positivity
    nlinarith only [hnon]
  have hsq : z^2 ≤ (2*A^K*(7/2 : ℝ)^n*7^H*8^(k+r))^2 := by
    rw [htarget]
    apply hz.trans
    calc
      _=2*A^(2*K)*49^H*((1/2 : ℝ)^B*49^n*8^(k+2*r)) := by rw [pow_add];ring
      _ ≤ 2*A^(2*K)*49^H*((49/4 : ℝ)^n*((8 : ℝ)^(k+r))^2):=hh
      _ ≤ _:=hsmall
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity :
    (0 : ℝ) ≤ 2*A^K*(7/2 : ℝ)^n*7^H*8^(k+r))).mp
  simpa only [sq_abs] using hsq

variable {K n : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
variable (T : MarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n) (h : Fin n→ℕ)
noncomputable local instance geometricCodeQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
noncomputable local instance geometricCodeFiberFintype (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M):=Fintype.ofFinite _

/-- The full actual signed response, with original source inr and
response inl, on the exact independent coordinate box. -/
noncomputable def canonicalTerminalGapResponse (d m : ℕ) (γ : ℝ) (M : ℕ) : ℝ :=
  ∑u : MarkedGapCoordinate h→ Fin (M+1),
    (gramFiniteFeatureScale d*γ)^(∑z : MarkedGapCoordinate h,(u z).val)*
      actualGapTupleResponseProduct T h d m γ M (fun z=>(u z).val)

private theorem geometric_terminal_twice_index_le : 2*n ≤ ∑j : Fin K⊕Fin K,T.val.length j := by
  let z : MarkedGapSkeleton (retainedDegree σ κ) (retainedAttachment σ) n:=
    (T,fun _=>(0,[]))
  have hn:=markedSkeleton_twice_index_le_profile z
  simpa only [z,markedGapSkeletonProfile,MarkedWordGaps.orientationLetterCount_eq,
    List.length_nil,List.sum_nil,zero_add,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero] using hn

/-- Canonical half-base funding of the complete actual response gives
an honest UNSQUARED geometric cap. Feasibility is the real bounded fiber. -/
theorem normalizedRetained_whole_response_geometric_abs_le
    (c : NormalizedRetainedRowCode σ κ T.val h)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) (s : BoundedTerminalHitSkeleton T h M) (hroom : 4*K*M ≤ d) :
    |(2 : ℝ)^(∑i : Fin n,h i)*(γ/2)^Nat.card (Quotient (terminal c))*
      canonicalTerminalGapResponse σ κ T h d m γ M| ≤
    2*coupledRawPrimitiveGeometricRadius^K*(7/2 : ℝ)^n*7^(∑i : Fin n,h i)*
      8^(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        T.val.length T.val.raw)+rank c) := by
  have hb:=terminal_length_add_twice_hits_le_cap_of_boundedTerminalHit T h M s
  simp only [Fintype.card_sum,Fintype.card_fin,←two_mul] at hb
  have hbase : 2*normalizedRetainedPairedBase σ κ T.val h ≤ d := by
    calc
      _ ≤ 2*(2*K*M):=Nat.mul_le_mul_left 2 hb
      _=4*K*M:=by ring
      _ ≤ d:=hroom
  have hg:=sum_boundedTerminalHitSkeleton_response_geometric_base_sq_le T h hd hm hcal hγ hγ1 M
  rw [sum_boundedTerminalHitSkeleton_response_eq_fullBox T h d m γ
    (gramFiniteFeatureScale d*γ) M] at hg
  have hρ : (6/7 : ℝ)^(normalizedRetainedPairedBase σ κ T.val h) ≤ 1:=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hresp : (gramFiniteFeatureScale d*γ)^(normalizedRetainedPairedBase σ κ T.val h)*
      (canonicalTerminalGapResponse σ κ T h d m γ M)^2 ≤
      coupledRawPrimitiveGeometricRadius^(2*K)*49^(n+∑i : Fin n,h i) := by
    have hh : coupledRawPrimitiveGeometricRadius^(2*K)*
        (6/7 : ℝ)^(normalizedRetainedPairedBase σ κ T.val h)*49^(n+∑i : Fin n,h i) ≤
        coupledRawPrimitiveGeometricRadius^(2*K)*49^(n+∑i : Fin n,h i) := by
      have hA : (0 : ℝ) ≤ coupledRawPrimitiveGeometricRadius^(2*K):=
        pow_nonneg (by norm_num [coupledRawPrimitiveGeometricRadius]) _
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ hA)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 49) (n+∑i : Fin n,h i))
    apply le_trans _ hh
    simpa only [Fintype.card_fin,normalizedRetainedPairedBase,canonicalTerminalGapResponse] using hg
  have hs:=normalizedRetained_weighted_response_square_le σ κ T.val h c
    (by linarith : 0 < γ) (by omega : 2 ≤ d) hbase _ _ hresp
  have hr:=geometric_reserve_le_eight (∑b : Fin K,(σ b).squares) K
    (quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.val.length T.val.raw)) (rank c) (by linarith : 1/8 ≤ γ/2) (by linarith : γ/2 ≤ 1)
  change (γ/2)^(normalizedRetainedRowReserve σ κ T.val h c) ≤ _ at hr
  have hu:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (show (0 : ℝ) ≤ 2*(1/2 : ℝ)^(∑j : Fin K⊕Fin K,T.val.length j) by positivity))
    (show (0 : ℝ) ≤ coupledRawPrimitiveGeometricRadius^(2*K)*49^(n+∑i : Fin n,h i) by
      unfold coupledRawPrimitiveGeometricRadius;positivity)
  apply geometric_row_abs_le (∑j : Fin K⊕Fin K,T.val.length j) n (∑i : Fin n,h i)
    (quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.val.length T.val.raw)) (rank c) K coupledRawPrimitiveGeometricRadius _
    (by norm_num [coupledRawPrimitiveGeometricRadius]) (geometric_terminal_twice_index_le σ κ T)
  exact hs.trans (by simpa only [mul_assoc] using hu)

/-- An empty ACTUAL profile fiber has zero whole signed gap response.
This justifies later zero extension of numeric base bounds. -/
theorem canonicalTerminalGapResponse_eq_zero_of_isEmpty
    (d m : ℕ) (γ : ℝ) (M : ℕ) [IsEmpty (BoundedTerminalHitSkeleton T h M)] :
    canonicalTerminalGapResponse σ κ T h d m γ M=0 := by
  unfold canonicalTerminalGapResponse
  rw [←sum_boundedTerminalHitSkeleton_response_eq_fullBox T h d m γ
    (gramFiniteFeatureScale d*γ) M]
  simp

/-- The same actual row cap holds on ALL hit profiles: empty genuine
fibers contribute exactly zero, and nonempty fibers supply the base cap. -/
theorem normalizedRetained_whole_response_geometric_abs_le_all
    (c : NormalizedRetainedRowCode σ κ T.val h)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) (hroom : 4*K*M ≤ d) :
    |(2 : ℝ)^(∑i : Fin n,h i)*(γ/2)^Nat.card (Quotient (terminal c))*
      canonicalTerminalGapResponse σ κ T h d m γ M| ≤
    2*coupledRawPrimitiveGeometricRadius^K*(7/2 : ℝ)^n*7^(∑i : Fin n,h i)*
      8^(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        T.val.length T.val.raw)+rank c) := by
  by_cases hn : Nonempty (BoundedTerminalHitSkeleton T h M)
  · exact normalizedRetained_whole_response_geometric_abs_le σ κ T h c
      hd hm hcal hγ hγ1 M (Classical.choice hn) hroom
  · let : IsEmpty (BoundedTerminalHitSkeleton T h M):=⟨fun s=>hn ⟨s⟩⟩
    rw [canonicalTerminalGapResponse_eq_zero_of_isEmpty σ κ T h d m γ M,mul_zero,abs_zero]
    unfold coupledRawPrimitiveGeometricRadius
    positivity

/-- Honest proper-Code dimension cap AFTER the actual complete signed
response. The hit/rank support is genuine; infeasible profile boxes have
zero response. No absolute value is taken inside that response sum. -/
theorem normalizedGaussianCodeTerm_whole_response_geometric_abs_le
    (next : Fin K→ Fin K) (c : NormalizedRetainedRowCode σ κ T.val h)
    (e : NormalizedRetainedCircleCode σ κ next T.val h)
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) (hroom : 4*K*M ≤ d) :
    |(2 : ℝ)^(∑i : Fin n,h i)*
      normalizedGaussianCodeTerm σ κ next T.val h d m (fun _ _=>1) c e*
        canonicalTerminalGapResponse σ κ T h d m γ M| ≤
    if (∑i : Fin n,h i) ≤ 2*rank c+2*rank e then
      (d : ℝ)^(1-classDeficitAt σ κ T.val.length next T.val.raw-
        2*(rank c : ℤ)-(rank e : ℤ))*
          (2*coupledRawPrimitiveGeometricRadius^K*(7/2 : ℝ)^n*7^(∑i : Fin n,h i)*
            8^(quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
              T.val.length T.val.raw)+rank c))
    else 0 := by
  have hd0 : 0 < d:=by omega
  by_cases hh : (∑i : Fin n,h i) ≤ 2*rank c+2*rank e
  · rw [ite_eq_left hh]
    have hc:=normalizedGaussianCodeTerm_abs_le_aspect σ κ next T.val h d m hd0 hcal
      (fun _ _=>1) c e
    simp only [abs_one,one_mul] at hc
    have hβ : 0 ≤ γ/2:=by linarith
    have hrow:=normalizedRetained_whole_response_geometric_abs_le_all σ κ T h c
      hd hm hcal hγ hγ1 M hroom
    have hprod : |(2 : ℝ)^(∑i : Fin n,h i)*
        normalizedGaussianCodeTerm σ κ next T.val h d m (fun _ _=>1) c e*
          canonicalTerminalGapResponse σ κ T h d m γ M| ≤
      (d : ℝ)^(1-classDeficitAt σ κ T.val.length next T.val.raw-
        2*(rank c : ℤ)-(rank e : ℤ))*
        |(2 : ℝ)^(∑i : Fin n,h i)*(γ/2)^Nat.card (Quotient (terminal c))*
          canonicalTerminalGapResponse σ κ T h d m γ M| := by
      rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ (2 : ℝ)^(∑i : Fin n,h i)*
            ((γ/2)^Nat.card (Quotient (terminal c))*
              (d : ℝ)^(1-classDeficitAt σ κ T.val.length next T.val.raw-
                2*(rank c : ℤ)-(rank e : ℤ)))*
              |canonicalTerminalGapResponse σ κ T h d m γ M| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (by positivity)) (abs_nonneg _)
        _=_:=by
          rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (pow_nonneg hβ _)]
          ring
    exact hprod.trans (mul_le_mul_of_nonneg_left hrow (by positivity))
  · have hfalse:=normalizedRetainedAllHits_false_of_rank_lt σ κ next T.val h c e (by omega)
    simp only [ite_eq_right hh,normalizedGaussianCodeTerm,ite_eq_right hfalse,mul_zero,zero_mul,abs_zero,le_refl]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
