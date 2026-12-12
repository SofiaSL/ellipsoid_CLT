import proof.common
import graph.horizontal.scaling
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import graph.very_long_seed_tail
import graph.sharpened_truncation
import graph.original.rates

/-!
# Frobenius energy of the actual raw seed

Arity two of the original semicircle estimate has a traceless horizontal
term. Its trace therefore controls the actual seed's energy. The finite
seed coefficient vector has exact geometric leading variance; a whole
matrix approximation then transfers the lower bound to calR. All
probabilistic inputs remain the original estimate and rate records.
-/

open Matrix Polynomial MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation









theorem scaffold_derivation_leafCount_pos (t : DerivationTree) : 0< t.leafCount := by
  match t with
  | .node _ []=>simp [DerivationTree.leafCount]
  | .node l (u::us)=>
    have hu:=scaffold_derivation_leafCount_pos u
    simp only [DerivationTree.leafCount,List.isEmpty_cons,Bool.false_eq_true,ite_false,
      List.map_cons,List.sum_cons]
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ (by simp)

theorem scaffold_derivation_children_le_leafCount (ts : List DerivationTree) :
    ts.length≤(ts.map DerivationTree.leafCount).sum := by
  induction ts with
  | nil=>simp
  | cons t ts ih=>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have hp:=scaffold_derivation_leafCount_pos t
    omega

theorem scaffold_leafCount_congr_iso {t u : DerivationTree}
    (e : BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) :
    t.leafCount=u.leafCount := by
  rw [←Cactus.encode_indexTwoCount t,←Cactus.encode_indexTwoCount u]
  exact Fintype.sum_equiv e.square _ _ fun a=>
    Fintype.sum_equiv e.circle _ _ fun c=>by rw [e.edge]

theorem scaffold_seedTree_iso_unique (l : ℕ) (u : DerivationTree) (hu : Cactus.Proper u)
    (e : BipartiteShape.Iso (Cactus.encode (.node l [])).toShape (Cactus.encode u).toShape) :
    u=.node l [] := by
  have hc : (DerivationTree.node l []).cost=u.cost := by
    simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using
      Fintype.card_congr e.square
  have hh:=scaffold_leafCount_congr_iso e
  have hleaf : u.leafCount=1 := by simpa only [DerivationTree.leafCount,List.isEmpty_nil,ite_true] using hh.symm
  cases u with
  | node k ts=>
    have hts : ts=[] := by
      by_contra hn
      have hs : (ts.map DerivationTree.leafCount).sum=1 := by
        simpa only [DerivationTree.leafCount,List.isEmpty_eq_false_iff.mpr hn,Bool.false_eq_true,ite_false] using hleaf
      have hlen:=scaffold_derivation_children_le_leafCount ts
      have hne:=hu.arity_ne_one
      have hp : 0< ts.length := List.length_pos_iff.mpr hn
      omega
    subst ts
    have hk : k=l := by
      simp only [DerivationTree.cost_node,List.map_nil,List.sum_nil] at hc
      omega
    subst k
    rfl






open Quantitative ProperRecursion

/-- Arity two of the actual normalized semicircle discrepancy controls
exactly the Frobenius energy of the original, unnormalized graph matrix.
The variance is allowed to exceed one. -/
theorem scaffold_energy_of_normalized_semicircle {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {σ r : ℝ} (hσ : 0<σ)
    (v : Fin m → Fin d → ℝ)
    (hSC : QFBound
      (aeval (evaluate v ((Real.sqrt σ)⁻¹ • f)) (varianceChebyshev 1 2)-
        evaluateFramed v (properHorizontalChain ((Real.sqrt σ)⁻¹ • f) 2)) (4*r)) :
    |frobInner (evaluate v f) (evaluate v f)-(d : ℝ)*σ| ≤
      (d : ℝ)*(4*σ*r) := by
  have hscaled : QFBound
      (aeval (evaluate v f) (varianceChebyshev σ 2)-
        evaluateFramed v (properHorizontalChain f 2)) (4*σ*r) := by
    rw [variance_horizontal_discrepancy v f σ hσ 2]
    convert hSC.smul ((Real.sqrt σ)^2) using 1
    rw [abs_of_nonneg (sq_nonneg _),Real.sq_sqrt hσ.le]
    ring
  have hpoly : aeval (evaluate v f) (varianceChebyshev σ 2)=
      (evaluate v f)^2-σ • (1 : Mat d) := by
    simp [varianceChebyshev,pow_two,Algebra.algebraMap_eq_smul_one]
  have hfrob : frobInner (evaluate v f) (evaluate v f)=((evaluate v f)^2).trace := by
    rw [frobInner,(evaluate_isSymm f v).eq,pow_two]
  have htrace :
      (aeval (evaluate v f) (varianceChebyshev σ 2)-
        evaluateFramed v (properHorizontalChain f 2)).trace=
          frobInner (evaluate v f) (evaluate v f)-(d : ℝ)*σ := by
    rw [hpoly,Matrix.trace_sub,Matrix.trace_sub,
      VerticalMPCollision.evaluateFramed_trace_eq_zero,sub_zero,
      Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,←hfrob]
    ring
  simpa only [htrace] using MiddleTailSourceVariance.abs_trace_le_of_qfBound hscaled

/-- The original arity-two semicircle input supplies a scalar energy
concentration estimate at every leading variance at least one half.
No upper bound on that variance is required for normalization. -/
theorem scaffold_graph_energy_failure_le {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (f : DerivationTree →₀ ℝ)
    (Dv : ℕ) (A : ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t)
    (hsize : ∀t∈f.support,(Cactus.encode t).toShape.vertexCount≤ Dv)
    (hA : finiteCoefficientL1 f≤ A) (hσ : 1/2≤ leadingVariance γ f) :
    gaussianSample d m {v | ¬
      |frobInner (evaluate v f) (evaluate v f)-(d : ℝ)*leadingVariance γ f| ≤
        (d : ℝ)*(4*leadingVariance γ f*I.nonideal Dv (2*A))} ≤
      I.semicircleFailure 2 := by
  let σ:=leadingVariance γ f
  have hσpos : 0<σ := by dsimp only [σ]; linarith only [hσ]
  let f':=(Real.sqrt σ)⁻¹ • f
  have hp : ∀t∈f'.support,Cactus.Proper t := proper_support_smul _ f hf
  have hs : ∀t∈f'.support,(Cactus.encode t).toShape.vertexCount≤ Dv := by
    intro t ht
    exact hsize t (Finsupp.support_smul ht)
  have hc : finiteCoefficientL1 f'≤2*A := normalized_finiteCoefficientL1_le f hσ hA
  have hv : leadingVariance γ f'=1 := leadingVariance_normalize γ f hσpos
  apply (measure_mono ?_).trans (I.semicircle f' Dv (2*A) hp hs hc hv 2 (by norm_num))
  intro v hbad hgood
  apply hbad
  exact scaffold_energy_of_normalized_semicircle f hσpos v (by
    simpa only [show (2 : ℝ)^2=4 by norm_num] using hgood)

private theorem energy_norm_le_of_QFBound {d : ℕ} {H : Mat d} {r : ℝ}
    (hH : QFBound H r) (hr : 0≤ r) : ‖H‖≤ r := by
  have hs : IsSelfAdjoint H :=
    (Matrix.isHermitian_iff_isSymm.mpr hH.1).isSelfAdjoint
  rw [←cfc_id ℝ H hs]
  exact norm_cfc_le hr (fun x hx=>by
    simpa only [id_eq,Real.norm_eq_abs] using
      abs_le.mpr (spectrum_subset_Icc_of_QFBound hH hx))

/-- A whole-matrix approximation transfers the normalized energy lower
bound with a linear error. Frobenius Cauchy--Schwarz pays the dimension
exactly; no operator bound on S and no inverse moment is assumed. -/
theorem scaffold_frobenius_energy_lower_of_approx {d : ℕ}
    (S T : Mat d) {σ e t B : ℝ} (hB : 0≤ B) (hσ : σ≤ B)
    (he : e≤1) (ht : 0≤ t)
    (henergy : |frobInner S S-(d : ℝ)*σ|≤(d : ℝ)*e)
    (happrox : QFBound (S-T) t) :
    (d : ℝ)*(σ-e-2*(B+2)*t)≤ frobInner T T := by
  let R:=S-T
  have hdR : (0 : ℝ)≤ d := Nat.cast_nonneg d
  have hSS : frobInner S S≤(d : ℝ)*(B+1) := by
    have hh:=(abs_le.mp henergy).2
    have hcoeff:=mul_le_mul_of_nonneg_left (add_le_add hσ he) hdR
    linarith only [hh,hcoeff]
  have hRR : frobInner R R≤(d : ℝ)*t^2 := by
    apply (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq R).trans
    apply mul_le_mul_of_nonneg_left _ hdR
    exact pow_le_pow_left₀ (norm_nonneg R) (energy_norm_le_of_QFBound happrox ht) 2
  have hBB : B+1≤(B+2)^2 := by nlinarith only [hB,sq_nonneg B]
  have hPairSq : (frobInner S R)^2≤((d : ℝ)*(B+2)*t)^2 := by
    calc
      _ ≤ frobInner S S*frobInner R R := CompressedLiftGram.frobInner_sq_le_self_mul_self S R
      _ ≤ ((d : ℝ)*(B+1))*((d : ℝ)*t^2) :=
        mul_le_mul hSS hRR (frobInner_self_nonneg R) (by positivity)
      _ = (B+1)*((d : ℝ)*t)^2 := by ring
      _ ≤ (B+2)^2*((d : ℝ)*t)^2 :=
        mul_le_mul_of_nonneg_right hBB (sq_nonneg _)
      _ = _ := by ring
  have hPair : |frobInner S R|≤(d : ℝ)*(B+2)*t := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    simpa only [sq_abs] using hPairSq
  have hsubleft (X Y Z : Mat d) :
      frobInner (X-Y) Z=frobInner X Z-frobInner Y Z := by
    rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]
  have hexpand_general (X Y : Mat d) :
      frobInner (X-Y) (X-Y)=frobInner X X-2*frobInner X Y+frobInner Y Y := by
    rw [hsubleft,frobInner_sub_right,frobInner_sub_right,frobInner_comm Y X]
    ring
  have hexpand : frobInner T T=frobInner S S-2*frobInner S R+frobInner R R := by
    have hT : T=S-R := by dsimp only [R]; abel
    calc
      _ = frobInner (S-R) (S-R) := by rw [←hT]
      _ = _ := hexpand_general S R
  have hLower:=(abs_le.mp henergy).1
  have hp:=(abs_le.mp hPair).2
  have hR0:=frobInner_self_nonneg R
  rw [hexpand]
  nlinarith only [hLower,hp,hR0]

open Quantitative ProperRecursion

/-- The actual finite geometric seed mass misses its limiting energy by
at most three times the first omitted power in the calibrated window. -/
theorem scaffold_seed_partial_mass_lower {γ : ℝ} (hγ0 : 0≤γ) (hγ1 : γ≤3/4) (K : ℕ) :
    γ/(1-γ)-3*γ^(K+1) ≤ ∑l∈Finset.range (K+1),γ^(l+1) := by
  have hden : 0<1-γ := by linarith
  have hS : (∑l∈Finset.range (K+1),γ^l)=(1-γ^(K+1))/(1-γ) :=
    (eq_div_iff hden.ne').mpr (geom_sum_mul_neg γ (K+1))
  have hsum : (∑l∈Finset.range (K+1),γ^(l+1))=
      γ*(∑l∈Finset.range (K+1),γ^l) := by
    simp only [pow_succ,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  have hr : γ/(1-γ)≤3 := (div_le_iff₀ hden).mpr (by linarith)
  have hp:=mul_le_mul_of_nonneg_right hr (pow_nonneg hγ0 (K+1))
  rw [hsum,hS]
  have heq : γ*(1-γ^(K+1))/(1-γ)=γ/(1-γ)-γ/(1-γ)*γ^(K+1) := by ring
  rw [←mul_div_assoc,heq]
  linarith only [hp]


/-- An absolute energy loss of delta/10000 suffices for the relative
objective loss because the dual energy normalization is at least one. -/
theorem scaffold_dual_energy_target_le_absolute {d : ℕ} {γ δ : ℝ}
    (hγ : 1/2≤γ) (hγ1 : γ≤3/4) (hδ : 0≤δ) :
    (1-δ/10000)*(d : ℝ)/dualRatio γ ≤ (d : ℝ)*(γ/(1-γ)-δ/10000) := by
  have hγpos : 0<γ := by linarith
  have hden : 0<1-γ := by linarith
  have hr : 1≤γ/(1-γ) := (le_div_iff₀ hden).mpr (by linarith)
  have hprod:=mul_le_mul_of_nonneg_left hr (div_nonneg hδ (by norm_num : (0 : ℝ)≤10000))
  have hd0 : (0 : ℝ)≤ d := Nat.cast_nonneg d
  have hh:=mul_le_mul_of_nonneg_left hprod hd0
  have heq : (1-δ/10000)*(d : ℝ)/dualRatio γ =
      (d : ℝ)*(γ/(1-γ))-(d : ℝ)*(δ/10000*(γ/(1-γ))) := by
    unfold dualRatio
    field_simp
  rw [heq]
  nlinarith only [hh]

open Quantitative ProperRecursion
variable {ε : ℝ}

open Quantitative ProperRecursion
variable {ε : ℝ}

end EllipsoidFitting.Graph.RemainingScaffold
