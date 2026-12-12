import graph.finite.paired
import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.endpoint.pt_count
import graph.offdiag.schur.h2
import graph.two.slot_row_mate_recovery

/-!
# H2 angular receiver

This module collects the following parts, each in its own section:

- `geometric_contraction`: Unary protected-root response contraction from genuine geometric mode decay. This deterministic descendant includes loops in the exact incidence identity and incurs no coordinate-cutoff multiplicity l
- `h2_angular_receiver`: A genuine output H₂ entering mate outside large PT lands in a true H₂ original factor. Free Gram pairs and boundary H₁ pairs have distinct numerical columns, so their row addresses never enter this al
-/

/-! ## `geometric_contraction` -/

section

/-! Unary protected-root response contraction from genuine geometric
mode decay. This deterministic descendant includes loops in the exact
incidence identity and incurs no coordinate-cutoff multiplicity loss. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteUniformAverage

theorem root_geometric_contraction
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (W t : ℝ)
    (hW : 0≤ W) (ht : 0≤ t) (ht1 : t^2<1)
    (B : V→ℝ) (hB : ∀v,0≤ B v) (f : V→ℕ→ℝ)
    (hf : ∀v k,|(Real.sqrt W)^k*f v k|≤ B v*t^k) (L : ℕ) :
    |(Real.sqrt W)^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val)))| ≤
      (∏v : V,B v)*t^(∑v : V,base v)*((1-t^2)⁻¹)^Fintype.card E := by
  let k : V→(E→ Fin (L+1))→ℝ :=fun v x=>
    (Real.sqrt W)^(incidentMode src tgt base v (fun a=>(x a).val))*
      f v (incidentMode src tgt base v (fun a=>(x a).val))
  have hweight (a : ℝ) (x : E→ Fin (L+1)) :
      (∏v : V,a^(incidentMode src tgt base v (fun e=>(x e).val)))=
        a^(∑v : V,base v)*(a^2)^(∑e : E,(x e).val) :=by
    rw [Finset.prod_pow_eq_pow_sum,
      sum_incident_modes src tgt base (fun e : E=>(x e).val),pow_add,pow_mul]
  have heq : (Real.sqrt W)^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val)))=
      ∑x : E→ Fin (L+1),∏v : V,k v x :=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [k]
    rw [Finset.prod_mul_distrib,hweight,Real.sq_sqrt hW]
    ring
  have hprod (x : E→ Fin (L+1)) :
      |∏v : V,k v x|≤(∏v : V,B v)*t^(∑v : V,base v)*(t^2)^(∑a : E,(x a).val) :=by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏v : V,B v*t^(incidentMode src tgt base v (fun a=>(x a).val)) :=by
        apply Finset.prod_le_prod₀
        · intro v _; exact abs_nonneg _
        · intro v _; exact hf v _
      _ = _ :=by rw [Finset.prod_mul_distrib,hweight];ring
  rw [heq]
  calc
    _ ≤ ∑x : E→ Fin (L+1),|∏v : V,k v x| :=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑x : E→ Fin (L+1),
        (∏v : V,B v)*t^(∑v : V,base v)*(t^2)^(∑a : E,(x a).val) :=
      Finset.sum_le_sum (fun x _=>hprod x)
    _ = (∏v : V,B v)*t^(∑v : V,base v)*
        (∑x : E→ Fin (L+1),(t^2)^(∑a : E,(x a).val)) :=by rw [Finset.mul_sum]
    _ ≤ _ :=mul_le_mul_of_nonneg_left (independent_geometric_box_le (E:=E) t ht1 L)
      (mul_nonneg (Finset.prod_nonneg (fun v _=>hB v)) (pow_nonneg ht _))

theorem root_geometric_contraction_thirty_one_thirty_two
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (W : ℝ) (hW : 0≤ W)
    (f : V→ℕ→ℝ)
    (hf : ∀v k,|(Real.sqrt W)^k*f v k|≤961*(31/32 : ℝ)^k) (L : ℕ) :
    |(Real.sqrt W)^(∑v : V,base v)*
      (∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
        ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val)))| ≤
      (961 : ℝ)^Fintype.card V*17^Fintype.card E :=by
  have h :=root_geometric_contraction src tgt base W (31/32) hW
    (by norm_num) (by norm_num) (fun _=>961) (fun _=>by norm_num) f hf L
  simp only [Finset.prod_const,Finset.card_univ] at h
  have ht : (31/32 : ℝ)^(∑v : V,base v)≤1 :=pow_le_one₀ (by norm_num) (by norm_num)
  have hg : (((1-(31/32 : ℝ)^2)⁻¹))^Fintype.card E≤(17 : ℝ)^Fintype.card E :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (961 : ℝ)^Fintype.card V*(31/32 : ℝ)^(∑v : V,base v)*
        ((1-(31/32 : ℝ)^2)⁻¹)^Fintype.card E :=h
    _ ≤ (961 : ℝ)^Fintype.card V*1*17^Fintype.card E :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hg (by positivity) (by positivity)
    _ = _ :=by ring

/-- The exact base prefactor is charged to the SAME finite terminal
size. No auxiliary coordinate cutoff appears in this unweighted bound. -/
theorem root_geometric_contraction_unweighted_terminal_bound
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (W : ℝ) (hWlo : 1/8≤ W)
    (f : V→ℕ→ℝ)
    (hf : ∀v k,|(Real.sqrt W)^k*f v k|≤961*(31/32 : ℝ)^k) (L B : ℕ)
    (hbase : (∑v : V,base v)≤ B) (hV : Fintype.card V≤ B) (hE : Fintype.card E≤ B) :
    |∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
      ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val))|≤(2 : ℝ)^(17*B) :=by
  let z : ℝ :=∑x : E→ Fin (L+1),W^(∑a : E,(x a).val)*
    ∏v : V,f v (incidentMode src tgt base v (fun a=>(x a).val))
  let b :=∑v : V,base v
  have hb : b≤ B :=hbase
  have hW : 0≤ W :=by linarith
  have hh :=root_geometric_contraction_thirty_one_thirty_two src tgt base W hW f hf L
  change |(Real.sqrt W)^b*z|≤(961 : ℝ)^Fintype.card V*17^Fintype.card E at hh
  have hflat : (Real.sqrt W)^b*|z|≤(961 : ℝ)^Fintype.card V*17^Fintype.card E :=by
    simpa only [abs_mul,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg W) b)] using hh
  have hs : (1/4 : ℝ)≤ Real.sqrt W :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hWlo])
  have hprod : 1≤(4 : ℝ)^b*(Real.sqrt W)^b :=by
    rw [←mul_pow]
    exact one_le_pow₀ (by linarith : (1 : ℝ)≤4*Real.sqrt W)
  have hu : |z|≤(4 : ℝ)^b*((961 : ℝ)^Fintype.card V*17^Fintype.card E) :=by
    calc
      _ = 1*|z| :=by ring
      _ ≤ ((4 : ℝ)^b*(Real.sqrt W)^b)*|z| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg z)
      _ = (4 : ℝ)^b*((Real.sqrt W)^b*|z|) :=by ring
      _ ≤ _ :=mul_le_mul_of_nonneg_left hflat (by positivity)
  have h4 : (4 : ℝ)^b≤(2 : ℝ)^(2*B) :=by
    rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h961 : (961 : ℝ)^Fintype.card V≤(2 : ℝ)^(10*B) :=by
    calc
      _ ≤ ((2 : ℝ)^10)^Fintype.card V :=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ)^(10*Fintype.card V) :=(pow_mul _ _ _).symm
      _ ≤ _ :=pow_le_pow_right₀ (by norm_num) (by omega)
  have h17 : (17 : ℝ)^Fintype.card E≤(2 : ℝ)^(5*B) :=by
    calc
      _ ≤ ((2 : ℝ)^5)^Fintype.card E :=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ)^(5*Fintype.card E) :=(pow_mul _ _ _).symm
      _ ≤ _ :=pow_le_pow_right₀ (by norm_num) (by omega)
  change |z|≤_
  calc
    _ ≤ (4 : ℝ)^b*((961 : ℝ)^Fintype.card V*17^Fintype.card E) :=hu
    _ ≤ (2 : ℝ)^(2*B)*((2 : ℝ)^(10*B)*(2 : ℝ)^(5*B)) :=
      mul_le_mul h4 (mul_le_mul h961 h17 (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ :=by rw [←pow_add,←pow_add];congr 1;omega

end EllipsoidFitting.Graph.FiniteUniformAverage

end

/-! ## `h2_angular_receiver` -/

section

/-! A genuine output H₂ entering mate outside large PT lands in a true
H₂ original factor. Free Gram pairs and boundary H₁ pairs have distinct
numerical columns, so their row addresses never enter this alphabet. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I] {d m : ℕ}

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (hshape : ∀b,ProperHorizontalShape (τ b))
  (hD : ∀b e,(D b e).1≠(D b e).2)

include S A hD in
 theorem equal_angular_columns_forces_degree_two
    (y : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hc : circleLabel τ l C D (fun b=>(0,X b))
        (factorCircle τ l ((sourceAngularMatching τ l hshape).val y).1)=
      circleLabel τ l C D (fun b=>(0,X b)) (factorCircle τ l y.1)) :
    sectorDegree τ l (fun _=>0) y.1=2:=by
  have hcoord :
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) ((sourceAngularMatching τ l hshape).val y).1).2=
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) y.1).2:=
    (congrArg Prod.snd (labels_factor τ l S C A D (fun b=>(0,X b)) _)).symm.trans
      (hc.trans (congrArg Prod.snd (labels_factor τ l S C A D (fun b=>(0,X b)) _)))
  cases hr : factorRow τ l y.1 with
  | inl r=>
    rcases r with ⟨b,q⟩
    obtain ⟨a,ha⟩:=sourceRawSlot_covers τ l (fun _=>0) b q ⟨y,hr⟩
    have hrT : factorRow τ l ((sourceAngularMatching τ l hshape).val y).1=.inl ⟨b,q⟩:=
      (sourceAngularMatching_row τ l hshape y).trans hr
    obtain ⟨v,hv⟩:=sourceRawSlot_covers τ l (fun _=>0) b q
      ⟨(sourceAngularMatching τ l hshape).val y,hrT⟩
    change sourceRawSlot τ l (fun _=>0) b q a=y at ha
    change sourceRawSlot τ l (fun _=>0) b q v=(sourceAngularMatching τ l hshape).val y at hv
    let F : GlobalSlots (sectorDegree τ l (fun _=>0))→ Fin d:=fun z=>
      circleLabel τ l C D (fun b=>(0,X b)) (factorCircle τ l z.1)
    have hca : C b v.1=C b a.1:=
      (congrArg F hv).trans (hc.trans (congrArg F ha).symm)
    have hcol : v.1=a.1:=(C b).injective hca
    have hfv : (sourceRawSlot τ l (fun _=>0) b q v).1=
        (sourceRawSlot τ l (fun _=>0) b q a).1:=
      congrArg (fun c : Fin ((τ b).interior+2)=>
        (Sum.inl ⟨b,Sum.inl (Sum.inl (q,c))⟩ : Factor τ l)) hcol
    have hf : ((sourceAngularMatching τ l hshape).val y).1=y.1:=
      (congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>z.1) hv).symm.trans
        (hfv.trans (congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>z.1) ha))
    have hne : ((sourceAngularMatching τ l hshape).val y).2.val≠y.2.val:=by
      intro he
      exact (sourceAngularMatching τ l hshape).property.2 y
        (rowEndpointSlot_ext _ _ hf he)
    have hp:=y.2.isLt
    have hpT : ((sourceAngularMatching τ l hshape).val y).2.val<
        sectorDegree τ l (fun _=>0) y.1:=
      ((sourceAngularMatching τ l hshape).val y).2.isLt.trans_eq
        (congrArg (sectorDegree τ l (fun _=>0)) hf)
    have hle:=sectorDegree_le_two_of_proper_source τ l hshape y.1
    omega
  | inr r=>
    rcases r with ⟨b,q⟩
    obtain ⟨⟨e,j⟩,hy⟩:=rowEndpointSlot_covers τ l hshape y
    rw [hr] at hy
    rw [←hy,sourceAngularMatching_walk_rev] at hcoord
    induction q using Fin.cases with
    | zero=>
      change (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) (outputRowEndpointSlot τ l b e j.rev).1).2=
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) (outputRowEndpointSlot τ l b e j).1).2 at hcoord
      fin_cases e
      · rw [←hy]
        rfl
      · have he : j.rev=j:=outputNeighborFactor_coordinate_injective τ l S C A D
          (fun b=>(0,X b)) hD b hcoord
        fin_cases j <;> contradiction
    | succ q=>
      change (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) (freeRowFactor τ l b q (finProdFinEquiv (e,j.rev)))).2=
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) (freeRowFactor τ l b q (finProdFinEquiv (e,j)))).2 at hcoord
      have he : j.rev=j:=freeRowEndpointFactor_coordinate_injective τ l S C A D X hD b q e hcoord
      fin_cases j <;> contradiction

include S C A D X hshape hD
 theorem outputRoot_mate_degree_two_of_not_large
    (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b))) (b : I)
    (hn : outputRowEndpointSlot τ l b 0 0∉largePairSlots
      (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape)) :
    sectorDegree τ l (fun _=>0) (W.val.val (outputRowEndpointSlot τ l b 0 0)).1=2:=by
  let z:=outputRowEndpointSlot τ l b 0 0
  have hPT:=schurEndpoint_no_common_mate τ l S C A D X W hshape hD
    (sourceAngularMatching τ l hshape) (sourceAngularMatching_row τ l hshape)
    (sourceAngularMatching_walk_rev τ l hshape)
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape) hPT z hn
  change W.val.val ((sourceAngularMatching τ l hshape).val z)=
    (sourceAngularMatching τ l hshape).val (W.val.val z) at hcomm
  have hTz : ((sourceAngularMatching τ l hshape).val z).1=z.1:=by
    change ((sourceAngularMatching τ l hshape).val
      (rowEndpointSlot τ l hshape (.inr ⟨b,0⟩) 0 0)).1=_
    rw [sourceAngularMatching_walk_rev]
    rfl
  have hcoord :
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b))
        ((sourceAngularMatching τ l hshape).val (W.val.val z)).1).2=
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) (W.val.val z).1).2:=by
    rw [←hcomm]
    exact (congrArg Prod.snd (W.property ((sourceAngularMatching τ l hshape).val z))).trans
      ((congrArg (fun f : Factor τ l=>
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) (fun b=>(0,X b)) f).2) hTz).trans
        (congrArg Prod.snd (W.property z)).symm)
  apply equal_angular_columns_forces_degree_two τ l S C A D X hshape hD (W.val.val z)
  exact (congrArg Prod.snd (labels_factor τ l S C A D (fun b=>(0,X b)) _)).trans
    (hcoord.trans (congrArg Prod.snd (labels_factor τ l S C A D (fun b=>(0,X b)) _)).symm)

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
