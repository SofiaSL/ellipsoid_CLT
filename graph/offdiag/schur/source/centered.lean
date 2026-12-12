import graph.offdiag.schur.source.paired_root_component_cancellation
import graph.centered.hermite_copy_moments
import graph.multi.walk.source_model
import graph.offdiag.schur.free.row_slots

/-!
# Centered

This module collects the following parts, each in its own section:

- `centered_energy_block_wick`
- `centered_paired_palette_regroup`
-/

/-! ## `centered_energy_block_wick` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy
open GramRankOne InitialWrapHermite SchurSourcePhysical Wick
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance energyBlock80FinTwoDecidableEq :
    DecidableEq (Fin 2) := Classical.decEq _

/-- Fixed original paths: summing their COMMON output query gives one
signed projector between their two real second-Hermite root labels. -/
theorem pathPair_query_sum_eq_paired_monomials (hd : d  ≠  0)
    (τ : Fin 2  →  FramedShape) (l : Fin 2  →  ℕ)
    (X : SchurSourcePathLabels τ l d m) (v : Fin m  →  Fin d  →  ℝ) :
    (∑a : Fin d,schurSourcePathProduct X.val (fun _=>some a) v)=
      ∑c : Fin 2  →  Fin d,traceFreeDiagonalWeight (c 0) (c 1)*
        VerticalDiagonalMixedRootWick.monomial (schurSourceProductDegree τ l)
          (schurSourceProductCoordinate τ l X.val.2.2.1 X.val.2.2.2 X.val.1 X.val.2.1)
          (fun u=>X.val.1 u 0) (fun u=>(0,c u)) v := by
  have he (a : Fin d) : schurSourcePathProduct X.val (fun _=>some a) v=
      ∑c : Fin 2  →  Fin d,(∏u : Fin 2,traceFreeDiagonalWeight a (c u))*
        VerticalDiagonalMixedRootWick.monomial (schurSourceProductDegree τ l)
          (schurSourceProductCoordinate τ l X.val.2.2.1 X.val.2.2.2 X.val.1 X.val.2.1)
          (fun u=>X.val.1 u 0) (fun u=>(0,c u)) v := by
    rw [schurSourcePathProduct,diagonalSchurSourcePathProduct_eq_mixedProduct,
      VerticalDiagonalMixedRootWick.actualProduct_eq_sector_sum hd]
    change (∑x : VerticalDiagonalMixedRootWick.Assignment (Fin 2) d,
      schurSourceProjectedCoefficient (fun _ : Fin 2=>some a) x*
        VerticalDiagonalMixedRootWick.monomial (schurSourceProductDegree τ l)
          (schurSourceProductCoordinate τ l X.val.2.2.1 X.val.2.2.2 X.val.1 X.val.2.1)
          (fun u=>X.val.1 u 0) x v)=_
    exact sum_schurSourceProjectedCoefficient_traceFree a _
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←Finset.sum_mul]
  congr 1
  simpa only [Fin.prod_univ_two] using sum_output_query_pair hd (c 0) (c 1)

abbrev BlockLengths (p : Copy J  →  Polynomial ℝ) (b : J) :=
  (u : Fin 2)  →  Fin ((p (b,u)).natDegree+1)

/-- This is an actual finite family of original local label arrays.
No original source color or numerical inequality is discarded. -/
abbrev EnergyBlockConfig (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (d m : ℕ) :=
  ΣL : BlockLengths p b,
    SchurSourcePathLabels (fun u=>τ (b,u)) (fun u=>(L u).val) d m × (Fin 2  →  Fin d)

noncomputable local instance energyBlock80ConfigFintype
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) (b : J) :
    Fintype (EnergyBlockConfig τ p b d m) := by
  unfold EnergyBlockConfig
  infer_instance

noncomputable def blockCoefficient (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) : ℝ :=
  (∏u : Fin 2,(p (b,u)).coeff (z.1 u).val)*
    traceFreeDiagonalWeight (z.2.2 0) (z.2.2 1)

abbrev BlockBaseFactor (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) :=
  SchurSourceProductFactor (fun u=>τ (b,u)) (fun u=>(z.1 u).val)
abbrev BlockFactor (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) := BlockBaseFactor τ p b z ⊕ Fin 2

def blockDegree (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) : BlockFactor τ p b z  →  ℕ :=
  VerticalDiagonalMixedRootWick.degree
    (schurSourceProductDegree (fun u=>τ (b,u)) (fun u=>(z.1 u).val)) (fun u=>(0,z.2.2 u))

def blockCoordinate (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) : BlockFactor τ p b z  →  Fin m×Fin d :=
  VerticalDiagonalMixedRootWick.coordinate
    (schurSourceProductCoordinate (fun u=>τ (b,u)) (fun u=>(z.1 u).val)
      z.2.1.val.2.2.1 z.2.1.val.2.2.2 z.2.1.val.1 z.2.1.val.2.1)
    (fun u=>z.2.1.val.1 u 0) (fun u=>(0,z.2.2 u))

noncomputable def blockMonomial (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) (v : Fin m  →  Fin d  →  ℝ) : ℝ :=
  ∏f : BlockFactor τ p b z,(sampleHermite d (blockDegree τ p b z f)).eval
    (v (blockCoordinate τ p b z f).1 (blockCoordinate τ p b z f).2)

omit [Fintype J] in
theorem blockMonomial_isPolyFn (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (b : J) (z : EnergyBlockConfig τ p b d m) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>blockMonomial τ p b z v) := by
  exact VerticalDiagonalMixedRootWick.monomial_isPolyFn _ _ _ _

omit [Fintype J] in
/-- COMPLETE actual local block expansion, before expectations or abs. -/
theorem sourceEnergyBlock_eq_configs (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) (b : J) :
    sourceEnergyBlock v τ p b=
      ∑z : EnergyBlockConfig τ p b d m,blockCoefficient τ p b z*blockMonomial τ p b z v := by
  let t : Fin 2  →  FramedShape := fun u=>τ (b,u)
  let f : Fin 2  →  Polynomial ℝ := fun u=>p (b,u)
  calc
    _=∑a : Fin d,∏u : Fin 2,diagonalSchurSourcePolynomial v (f u) (some a) (t u) := by
      simp only [sourceEnergyBlock_eq_query_sum,Fin.prod_univ_two,t,f]
    _=∑a : Fin d,∑L : BlockLengths p b,(∏u : Fin 2,(f u).coeff (L u).val)*
        ∏u : Fin 2,diagonalSchurSourcePower v (L u).val (some a) (t u) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact diagonalSchurSourcePolynomialProduct_eq_sum_powers v t f (fun _=>some a)
    _=∑L : BlockLengths p b,(∏u : Fin 2,(f u).coeff (L u).val)*
        ∑a : Fin d,∏u : Fin 2,diagonalSchurSourcePower v (L u).val (some a) (t u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L hL
      rw [Finset.mul_sum]
    _=∑L : BlockLengths p b,(∏u : Fin 2,(f u).coeff (L u).val)*
        ∑X : SchurSourcePathLabels t (fun u=>(L u).val) d m,
          ∑a : Fin d,schurSourcePathProduct X.val (fun _=>some a) v := by
      apply Finset.sum_congr rfl
      intro L hL
      congr 1
      simp_rw [diagonalSchurSourcePowerProduct_eq_paths]
      rw [Finset.sum_comm]
    _=_ := by
      simp_rw [pathPair_query_sum_eq_paired_monomials hd]
      simp only [EnergyBlockConfig,Fintype.sum_sigma,Fintype.sum_prod_type,
        blockCoefficient,blockMonomial,blockDegree,blockCoordinate,VerticalDiagonalMixedRootWick.monomial,
        Finset.mul_sum,t,f]
      apply Finset.sum_congr rfl
      intro L hL
      apply Finset.sum_congr rfl
      intro X hX
      apply Finset.sum_congr rfl
      intro c hc
      ring

omit [Fintype J] in
/-- Centering is at the TRUE expectation of the whole energy block.
Linearity creates centered monomials without any independence assertion. -/
theorem centered_sourceEnergyBlock_eq_configs (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) (b : J) :
    sourceEnergyBlock v τ p b-
      (∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)=
      ∑z : EnergyBlockConfig τ p b d m,blockCoefficient τ p b z*
        (blockMonomial τ p b z v-
          ∫w : Fin m  →  Fin d  →  ℝ,blockMonomial τ p b z w ∂gaussianSample d m) := by
  have hmean : (∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)=
      ∑z : EnergyBlockConfig τ p b d m,blockCoefficient τ p b z*
        (∫w : Fin m  →  Fin d  →  ℝ,blockMonomial τ p b z w ∂gaussianSample d m) := by
    simp_rw [sourceEnergyBlock_eq_configs hd]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro z hz
      exact (blockMonomial_isPolyFn τ p b z).integrable.const_mul _
  rw [sourceEnergyBlock_eq_configs hd,hmean,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  ring

abbrev EnergyFamilyConfig (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) (d m : ℕ) :=
  ∀b : J,EnergyBlockConfig τ p b d m
abbrev EnergyGlobalFactor (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) := Σb : J,BlockFactor τ p b (z b)
def energyGlobalDegree (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) (f : EnergyGlobalFactor τ p z) : ℕ :=
  blockDegree τ p f.1 (z f.1) f.2
abbrev EnergyGlobalSlot (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) := GlobalSlots (energyGlobalDegree τ p z)
def energyGlobalCoordinate (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) (f : EnergyGlobalFactor τ p z) : Fin m×Fin d :=
  blockCoordinate τ p f.1 (z f.1) f.2
def energyFactorBlock (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) : EnergyGlobalFactor τ p z  →  J := Sigma.fst
abbrev EnergyRawPairing (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) := Wick.Pairing (fun a : EnergyGlobalSlot τ p z=>a.1)

noncomputable local instance energyBlock80RawFintype (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) :
    Fintype (EnergyRawPairing τ p z) := Fintype.ofFinite _

private theorem energyBlock80_fiberCount {F : Type*} [Fintype F] (r : F  →  ℕ) (f : F) :
    Wick.fiberCount (fun a : GlobalSlots r=>a.1) f=r f := by
  let E : {a : GlobalSlots r //a.1=f} ≃ Fin (r f) := {
    toFun := by rintro ⟨⟨g,a⟩,h⟩;change g=f at h;subst g;exact a
    invFun := fun a=>⟨⟨f,a⟩,rfl⟩
    left_inv := by rintro ⟨⟨g,a⟩,h⟩;change g=f at h;subst g;rfl
    right_inv := fun a=>rfl }
  exact (Fintype.card_congr E).trans (Fintype.card_fin _)

/-- The generic copy grouping is the original ENERGY BLOCK index b.
Both source copies in that block remain together in this identity. -/
private theorem energy_hermiteCopy_eq_block (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) (b : J) :
    Wick.hermiteCopyProduct (fun a : EnergyGlobalSlot τ p z=>a.1)
      (energyGlobalCoordinate τ p z) (energyFactorBlock τ p z) b=
        fun v : Fin m  →  Fin d  →  ℝ=>blockMonomial τ p b (z b) v := by
  funext v
  unfold Wick.hermiteCopyProduct
  simp_rw [energyBlock80_fiberCount]
  rw [Fintype.prod_sigma]
  change (∏c : J,∏f : BlockFactor τ p c (z c),
    if c=b then (sampleHermite d (blockDegree τ p c (z c) f)).eval
      (v (blockCoordinate τ p c (z c) f).1 (blockCoordinate τ p c (z c) f).2) else 1)=_
  have he (c : J) : (∏f : BlockFactor τ p c (z c),
      if c=b then (sampleHermite d (blockDegree τ p c (z c) f)).eval
        (v (blockCoordinate τ p c (z c) f).1 (blockCoordinate τ p c (z c) f).2) else 1)=
        if c=b then blockMonomial τ p c (z c) v else 1 := by
    by_cases hc : c=b
    · subst c
      simp only [ite_true,blockMonomial]
    · simp only [ite_eq_right hc,Finset.prod_const_one]
  simp_rw [he]
  rw [Finset.prod_ite_eq']
  simp only [Finset.mem_univ,ite_true]

noncomputable def energyBlockSurvivorMass (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) : ℝ :=
  ∑P : EnergyRawPairing τ p z,
    if Wick.PreservesPartition (fun a : EnergyGlobalSlot τ p z=>energyGlobalCoordinate τ p z a.1) P ∧
        Wick.isolatedCopies (fun a : EnergyGlobalSlot τ p z=>a.1.1) P=∅
      then (d : ℝ)⁻¹^(Fintype.card (EnergyGlobalSlot τ p z)/2) else 0

private theorem energyBlock_sum_instance_eq {X : Type*} {FX GX : Fintype X}
    (f : X → ℝ) :
    (∑ x ∈ @Finset.univ X FX, f x)=(∑ x ∈ @Finset.univ X GX, f x) := by
  have hx : FX=GX := Subsingleton.elim _ _
  cases hx
  rfl

theorem integral_centered_blockMonomials_eq_survivor (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (blockMonomial τ p b (z b) v-
        ∫w : Fin m  →  Fin d  →  ℝ,blockMonomial τ p b (z b) w ∂gaussianSample d m)
      ∂gaussianSample d m)=energyBlockSurvivorMass τ p z := by
  have h := Wick.integral_centered_hermiteCopyProduct_eq_surviving
    (fun a : EnergyGlobalSlot τ p z=>a.1)
    (energyGlobalCoordinate τ p z) (energyFactorBlock τ p z)
  simp_rw [energy_hermiteCopy_eq_block τ p z] at h
  simp only [energyFactorBlock] at h
  unfold energyBlockSurvivorMass
  exact h.trans (energyBlock_sum_instance_eq _)

/-- The survivor forces a mate OUTSIDE the entire energy block. It does
not require each of its two constituent original sources to escape. -/
theorem energyBlockSurvivor_has_actual_crossing (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (P : EnergyRawPairing τ p z)
    (hP : Wick.isolatedCopies (fun a : EnergyGlobalSlot τ p z=>a.1.1) P=∅) (b : J) :
    ∃a : EnergyGlobalSlot τ p z,a.1.1=b ∧ (P.val a).1.1  ≠  b := by
  exact Wick.centered_hermite_survivor_crosses (energyFactorBlock τ p z) P hP b

/-- Exact centering on the actual original source-vector energy blocks.
Every degree and projector coefficient remains in this ONE mixed Wick sum.
No source/vector/count or dimension-gain bound is assumed or concluded. -/
theorem integral_centered_sourceEnergyBlocks_eq_surviving (hd : d  ≠  0)
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑z : EnergyFamilyConfig τ p d m,(∏b : J,blockCoefficient τ p b (z b))*
        energyBlockSurvivorMass τ p z := by
  have hpoint (v : Fin m  →  Fin d  →  ℝ) :
      (∏b : J,(sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m))=
      ∑z : EnergyFamilyConfig τ p d m,(∏b : J,blockCoefficient τ p b (z b))*
        ∏b : J,(blockMonomial τ p b (z b) v-
          ∫w : Fin m  →  Fin d  →  ℝ,blockMonomial τ p b (z b) w ∂gaussianSample d m) := by
    simp_rw [centered_sourceEnergyBlock_eq_configs hd]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro z hz
    exact Finset.prod_mul_distrib
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_centered_blockMonomials_eq_survivor]
  · intro z hz
    apply IsPolyFn.integrable
    apply IsPolyFn.smul
    apply IsPolyFn.prod
    intro b hb
    simpa only [sub_eq_add_neg] using
      (blockMonomial_isPolyFn τ p b (z b)).add (IsPolyFn.const
        (-(∫w : Fin m → Fin d → ℝ,blockMonomial τ p b (z b) w ∂gaussianSample d m)))

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy

end

/-! ## `centered_paired_palette_regroup` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy
open GramRankOne InitialWrapHermite SchurSourcePhysical Wick
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance energyRegroup80FinTwoDecidableEq :
    DecidableEq (Fin 2) := Classical.decEq _
noncomputable local instance energyRegroup80CopyDecidableEq (J : Type) :
    DecidableEq (Copy J) := Classical.decEq _

noncomputable local instance energyRegroup80GlobalRawFintype
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) : Fintype (EnergyRawPairing τ p z) :=
  Fintype.ofFinite _

abbrev SourceEnergyLengths (p : Copy J  →  Polynomial ℝ) :=
  ∀i : Copy J,Fin ((p i).natDegree+1)

def familyLengths (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) : SourceEnergyLengths p := fun i=>(z i.1).1 i.2

def familyPaths (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) :
    SchurSourcePathLabels τ (fun i=>(familyLengths τ p z i).val) d m :=
  ⟨(fun i=>(z i.1).2.1.val.1 i.2,fun i=>(z i.1).2.1.val.2.1 i.2,
    fun i=>(z i.1).2.1.val.2.2.1 i.2,fun i=>(z i.1).2.1.val.2.2.2 i.2),
    fun i e=>(z i.1).2.1.property i.2 e⟩

def familyRoots (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (z : EnergyFamilyConfig τ p d m) : Copy J  →  Fin d := fun i=>(z i.1).2.2 i.2

/-- Only the actual two-copy arrays are reassociated. Properness is the
same literal per-edge inequality, not an independent-label premise. -/
noncomputable def energyFamilyConfigEquiv (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) : EnergyFamilyConfig τ p d m ≃
      ΣL : SourceEnergyLengths p,
        SchurSourcePathLabels τ (fun i=>(L i).val) d m × (Copy J  →  Fin d) where
  toFun z := ⟨familyLengths τ p z,familyPaths τ p z,familyRoots τ p z⟩
  invFun Y b := ⟨fun u=>Y.1 (b,u),
    ⟨⟨(fun u=>Y.2.1.val.1 (b,u),fun u=>Y.2.1.val.2.1 (b,u),
      fun u=>Y.2.1.val.2.2.1 (b,u),fun u=>Y.2.1.val.2.2.2 (b,u)),
        fun u e=>Y.2.1.property (b,u) e⟩,fun u=>Y.2.2 (b,u)⟩⟩
  left_inv z := by funext b;rfl
  right_inv Y := by rcases Y with ⟨L,X,c⟩;rfl

noncomputable def energyOriginalFactorEquiv (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) :
    EnergyGlobalFactor τ p z ≃ Factor τ (fun i=>(familyLengths τ p z i).val) where
  toFun
    | ⟨b,.inl ⟨u,f⟩⟩=>.inl ⟨(b,u),f⟩
    | ⟨b,.inr u⟩=>.inr (b,u)
  invFun
    | .inl ⟨(b,u),f⟩=>⟨b,.inl ⟨u,f⟩⟩
    | .inr (b,u)=>⟨b,.inr u⟩
  left_inv f := by rcases f with ⟨b,f⟩;cases f <;> rfl
  right_inv f := by
    cases f with
    | inl f=>rcases f with ⟨⟨b,u⟩,f⟩;rfl
    | inr f=>rcases f with ⟨b,u⟩;rfl

omit [Fintype J] in
theorem energyOriginalFactorEquiv_degree (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (f : EnergyGlobalFactor τ p z) :
    sectorDegree τ (fun i=>(familyLengths τ p z i).val) (fun _=>0)
      (energyOriginalFactorEquiv τ p z f)=energyGlobalDegree τ p z f := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f=>rcases f with ⟨u,f⟩;rfl
  | inr u=>rfl

omit [Fintype J] in
theorem energyOriginalFactorEquiv_coordinate (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (f : EnergyGlobalFactor τ p z) :
    VerticalDiagonalMixedRootWick.coordinate
      (schurSourceProductCoordinate τ (fun i=>(familyLengths τ p z i).val)
        (familyPaths τ p z).val.2.2.1 (familyPaths τ p z).val.2.2.2
        (familyPaths τ p z).val.1 (familyPaths τ p z).val.2.1)
      (fun i=>(familyPaths τ p z).val.1 i 0) (fun i=>(0,familyRoots τ p z i))
      (energyOriginalFactorEquiv τ p z f)=energyGlobalCoordinate τ p z f := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f=>rcases f with ⟨u,f⟩;rfl
  | inr u=>rfl

omit [Fintype J] in
theorem energyOriginalFactorEquiv_block (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (f : EnergyGlobalFactor τ p z) :
    (factorCopy τ (fun i=>(familyLengths τ p z i).val)
      (energyOriginalFactorEquiv τ p z f)).1=f.1 := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f=>rcases f with ⟨u,f⟩;rfl
  | inr u=>rfl

noncomputable def energyOriginalSlotEquiv (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) :
    EnergyGlobalSlot τ p z ≃ GlobalSlots
      (sectorDegree τ (fun i=>(familyLengths τ p z i).val) (fun _=>0)) :=
  OriginalColorChart.slotEquiv _ _ (energyOriginalFactorEquiv τ p z)
    (energyOriginalFactorEquiv_degree τ p z)

omit [Fintype J] in
@[simp] theorem energyOriginalSlotEquiv_factor (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (a : EnergyGlobalSlot τ p z) :
    (energyOriginalSlotEquiv τ p z a).1=energyOriginalFactorEquiv τ p z a.1 := rfl

noncomputable def energyOriginalRawEquiv (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m) :
    EnergyRawPairing τ p z ≃
      RawPairing τ (fun i=>(familyLengths τ p z i).val) (fun _=>0) :=
  OriginalColorChart.rawPairingEquiv _ _ (energyOriginalFactorEquiv τ p z)
    (energyOriginalFactorEquiv_degree τ p z)

omit [Fintype J] in
theorem energyOriginalRawEquiv_mate (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (P : EnergyRawPairing τ p z) (a : EnergyGlobalSlot τ p z) :
    (energyOriginalRawEquiv τ p z P).val (energyOriginalSlotEquiv τ p z a)=
      energyOriginalSlotEquiv τ p z (P.val a) :=
  OriginalColorChart.rawPairingEquiv_mate _ _ (energyOriginalFactorEquiv τ p z)
    (energyOriginalFactorEquiv_degree τ p z) P a

/-- This is the same block=b as in the original Gaussian centering. -/
def sourceEnergyBlockSlot (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (a : GlobalSlots (sectorDegree τ l (fun _=>0))) : J := (factorCopy τ l a.1).1

omit [Fintype J] in
theorem energyOriginalSlotEquiv_block (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (a : EnergyGlobalSlot τ p z) :
    sourceEnergyBlockSlot τ (fun i=>(familyLengths τ p z i).val)
      (energyOriginalSlotEquiv τ p z a)=a.1.1 := energyOriginalFactorEquiv_block τ p z a.1

omit [Fintype J] in
theorem energyOriginalRawEquiv_preserving_iff (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (P : EnergyRawPairing τ p z) :
    Wick.PreservesPartition (fun a : EnergyGlobalSlot τ p z=>energyGlobalCoordinate τ p z a.1) P  ↔ 
      Wick.PreservesPartition
        (fun a=>VerticalDiagonalMixedRootWick.coordinate
          (schurSourceProductCoordinate τ (fun i=>(familyLengths τ p z i).val)
            (familyPaths τ p z).val.2.2.1 (familyPaths τ p z).val.2.2.2
            (familyPaths τ p z).val.1 (familyPaths τ p z).val.2.1)
          (fun i=>(familyPaths τ p z).val.1 i 0) (fun i=>(0,familyRoots τ p z i)) a.1)
        (energyOriginalRawEquiv τ p z P) := by
  constructor
  · intro h a
    obtain ⟨a,rfl⟩ := (energyOriginalSlotEquiv τ p z).surjective a
    simpa only [energyOriginalRawEquiv_mate,energyOriginalSlotEquiv_factor,
      energyOriginalFactorEquiv_coordinate] using h a
  · intro h a
    have hh := h (energyOriginalSlotEquiv τ p z a)
    simpa only [energyOriginalRawEquiv_mate,energyOriginalSlotEquiv_factor,
      energyOriginalFactorEquiv_coordinate] using hh

theorem energyOriginalRawEquiv_isolatedCopies (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ) (z : EnergyFamilyConfig τ p d m)
    (P : EnergyRawPairing τ p z) :
    Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(familyLengths τ p z i).val))
      (energyOriginalRawEquiv τ p z P)=
        Wick.isolatedCopies (fun a : EnergyGlobalSlot τ p z=>a.1.1) P := by
  have hi (b : J) : Wick.CopyIsolated
      (sourceEnergyBlockSlot τ (fun i=>(familyLengths τ p z i).val))
      (energyOriginalRawEquiv τ p z P) b  ↔ 
        Wick.CopyIsolated (fun a : EnergyGlobalSlot τ p z=>a.1.1) P b := by
    constructor
    · intro h a ha
      have hh := h (energyOriginalSlotEquiv τ p z a)
      simpa only [energyOriginalRawEquiv_mate,energyOriginalSlotEquiv_block] using
        hh ((energyOriginalSlotEquiv_block τ p z a).trans ha)
    · intro h a ha
      obtain ⟨a,rfl⟩ := (energyOriginalSlotEquiv τ p z).surjective a
      have hh := h a ((energyOriginalSlotEquiv_block τ p z a).symm.trans ha)
      simpa only [energyOriginalRawEquiv_mate,energyOriginalSlotEquiv_block] using hh
  ext b
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,hi]

noncomputable local instance energyRegroup80RawFintype
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) :
    Fintype (RawPairing τ l (fun _=>0)) := Fintype.ofFinite _
noncomputable local instance energyRegroup80PathFintype
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (X : SchurSourcePathLabels τ l d m) (c : Copy J  →  Fin d) :
    Fintype (SchurSourcePathPairing X (fun i=>(0,c i))) := Fintype.ofFinite _

abbrev ActiveSourceWickWitness (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (d m : ℕ) :=
  ΣX : SchurSourcePathLabels τ l d m,Σc : Copy J  →  Fin d,
    SchurSourcePathPairing X (fun i=>(0,c i))

private def activeWickEmbed (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (Y : ActiveSourceWickWitness τ l d m) : SchurSourceWickWitness τ l d m :=
  ⟨Y.1,(fun i=>(0,Y.2.1 i)),Y.2.2⟩

omit [Fintype J] in
private theorem activeWickEmbed_injective (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) :
    Function.Injective (activeWickEmbed (d:=d) (m:=m) τ l) := by
  rintro ⟨X,c,P⟩ ⟨Y,e,Q⟩ h
  have hX : X=Y := congrArg (fun V : SchurSourceWickWitness τ l d m=>V.1) h
  subst Y
  have hc : c=e := funext (fun i=>
    congrArg (fun V : SchurSourceWickWitness τ l d m=>(V.2.1 i).2) h)
  subst e
  cases h
  rfl

private def activeGeneratedEmbed (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (Y : ΣP : RawPairing τ l (fun _=>0),GeneratedLabels τ l (fun _=>0) P d m) :
    Σs : Copy J  →  Fin 2,ΣP : RawPairing τ l s,GeneratedLabels τ l s P d m :=
  ⟨(fun _=>0),Y⟩

omit [Fintype J] in
private theorem activeGeneratedEmbed_injective (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) :
    Function.Injective (activeGeneratedEmbed (d:=d) (m:=m) τ l) := by
  intro Y Z h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Restriction of the CHECKED original Wick/generated-label equivalence
at literal all-active sector0; both directions retain the same raw mate. -/
noncomputable def activeSourceWickGeneratedEquiv (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) : ActiveSourceWickWitness τ l d m ≃
      ΣP : RawPairing τ l (fun _=>0),GeneratedLabels τ l (fun _=>0) P d m where
  toFun Y :=
    let V := schurSourceWickGeneratedEquiv τ l (activeWickEmbed τ l Y)
    ⟨V.2.1,V.2.2⟩
  invFun Y :=
    let V := (schurSourceWickGeneratedEquiv τ l).symm (activeGeneratedEmbed τ l Y)
    ⟨V.1,(fun i=>(V.2.1 i).2),V.2.2⟩
  left_inv Y := by
    apply activeWickEmbed_injective τ l
    change (schurSourceWickGeneratedEquiv τ l).symm
      (schurSourceWickGeneratedEquiv τ l (activeWickEmbed τ l Y))=activeWickEmbed τ l Y
    exact (schurSourceWickGeneratedEquiv τ l).symm_apply_apply _
  right_inv Y := by
    apply activeGeneratedEmbed_injective τ l
    change schurSourceWickGeneratedEquiv τ l
      ((schurSourceWickGeneratedEquiv τ l).symm (activeGeneratedEmbed τ l Y))=
        activeGeneratedEmbed τ l Y
    exact (schurSourceWickGeneratedEquiv τ l).apply_symm_apply _

omit [Fintype J] in
@[simp] theorem activeSourceWickGeneratedEquiv_raw (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (Y : ActiveSourceWickWitness τ l d m) :
    (activeSourceWickGeneratedEquiv τ l Y).1=Y.2.2.val := rfl

omit [Fintype J] in
@[simp] theorem activeSourceWickGeneratedEquiv_root (τ : Copy J  →  FramedShape)
    (l : Copy J  →  ℕ) (Y : ActiveSourceWickWitness τ l d m) (i : Copy J) :
    (activeSourceWickGeneratedEquiv τ l Y).2.circle (Quotient.mk _ (.inr (.inr i)))=Y.2.1 i := rfl

private theorem energyRegroup80_normalizer (τ : Copy J  →  FramedShape)
    (p : Copy J  →  Polynomial ℝ)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4)
    (z : EnergyFamilyConfig τ p d m) :
    Fintype.card (EnergyGlobalSlot τ p z)/2=
      2*Nat.card (Row τ (fun i=>(familyLengths τ p z i).val)) := by
  let L := fun i=>(familyLengths τ p z i).val
  have h := schurSourceProduct_degree_with_constants τ L hrows
    (fun i=>(0,familyRoots τ p z i))
  have hs : Nat.card (GlobalSlots (sectorDegree τ L (fun _=>0)))=
      ∑f : Factor τ L,sectorDegree τ L (fun _=>0) f := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
  have hr := schurSourcePhysicalRow_card τ L
  have hc : schurSourceConstantSectorCount (fun i=>(0,familyRoots τ p z i))=0 := by
    simp only [schurSourceConstantSectorCount,ite_true,Finset.sum_const_zero]
  change (∑f : Factor τ L,sectorDegree τ L (fun _=>0) f)+2*
    schurSourceConstantSectorCount (fun i=>(0,familyRoots τ p z i))=_ at h
  rw [hc,hs.symm] at h
  have he : Fintype.card (EnergyGlobalSlot τ p z)=
      Nat.card (GlobalSlots (sectorDegree τ L (fun _=>0))) := by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_congr (energyOriginalSlotEquiv τ p z)
  change Fintype.card (EnergyGlobalSlot τ p z)/2=2*Nat.card (Row τ L)
  omega

private theorem energyRegroup80_sum_eq_transport {X Y : Type*}
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X → ℝ) (g : Y → ℝ)
    (h : (∑ x ∈ @Finset.univ X FX, f x)=(∑ y ∈ @Finset.univ Y FY, g y)) :
    (∑ x ∈ @Finset.univ X GX, f x)=(∑ y ∈ @Finset.univ Y GY, g y) := by
  have hx : FX=GX := Subsingleton.elim _ _
  have hy : FY=GY := Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

private theorem energyRegroup80_sum3_sum2_eq_transport
    {A B : Type*} {C : A → Type*} {D : ∀ a, C a → Type*} {E : B → Type*}
    {FA GA : Fintype A} {FB GB : Fintype B}
    {FC GC : ∀ a, Fintype (C a)} {FD GD : ∀ a c, Fintype (D a c)}
    {FE GE : ∀ b, Fintype (E b)}
    (f : ∀ a c, D a c → ℝ) (g : ∀ b, E b → ℝ)
    (h : (∑ a ∈ @Finset.univ A FA, ∑ c ∈ @Finset.univ (C a) (FC a),
      ∑ w ∈ @Finset.univ (D a c) (FD a c), f a c w)=
      ∑ b ∈ @Finset.univ B FB, ∑ y ∈ @Finset.univ (E b) (FE b), g b y) :
    (∑ a ∈ @Finset.univ A GA, ∑ c ∈ @Finset.univ (C a) (GC a),
      ∑ w ∈ @Finset.univ (D a c) (GD a c), f a c w)=
      ∑ b ∈ @Finset.univ B GB, ∑ y ∈ @Finset.univ (E b) (GE b), g b y := by
  have ha : FA=GA := Subsingleton.elim _ _
  have hb : FB=GB := Subsingleton.elim _ _
  have hc : FC=GC := Subsingleton.elim _ _
  have hd : FD=GD := Subsingleton.elim _ _
  have he : FE=GE := Subsingleton.elim _ _
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  exact h

private theorem energyRegroup80_sum_subtype {A : Type*} [Fintype A]
    (p q : A  →  Prop) [DecidablePred p] [DecidablePred q] (v : ℝ) :
    (∑a : A,if p a ∧ q a then v else 0)=∑a : {a : A //p a},if q a.val then v else 0 := by
  calc
    _=∑a : A,if p a then (if q a then v else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hp : p a <;> by_cases hq : q a <;>
        simp only [hp,hq,ite_true,ite_false,and_true,and_false]
    _=_ := by
      rw [←Finset.sum_filter]
      rw [Finset.sum_subtype _ (p:=p) (F:=inferInstance) (by simp)]

/-- Exact fixed-configuration kernel, with full original mate support. -/
theorem energyBlockSurvivorMass_eq_original_path_pairings
    (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4)
    (z : EnergyFamilyConfig τ p d m) :
    energyBlockSurvivorMass τ p z=
      ∑W : SchurSourcePathPairing (familyPaths τ p z) (fun i=>(0,familyRoots τ p z i)),
        if Wick.isolatedCopies (sourceEnergyBlockSlot τ
          (fun i=>(familyLengths τ p z i).val)) W.val=∅
        then (d : ℝ)⁻¹^(2*Nat.card (Row τ (fun i=>(familyLengths τ p z i).val))) else 0 := by
  unfold energyBlockSurvivorMass
  rw [energyRegroup80_normalizer τ p hrows z]
  have he := (energyOriginalRawEquiv τ p z).sum_comp
    (fun P=>if Wick.PreservesPartition
      (fun a=>VerticalDiagonalMixedRootWick.coordinate
        (schurSourceProductCoordinate τ (fun i=>(familyLengths τ p z i).val)
          (familyPaths τ p z).val.2.2.1 (familyPaths τ p z).val.2.2.2
          (familyPaths τ p z).val.1 (familyPaths τ p z).val.2.1)
        (fun i=>(familyPaths τ p z).val.1 i 0) (fun i=>(0,familyRoots τ p z i)) a.1) P ∧
      Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(familyLengths τ p z i).val)) P=∅
      then (d : ℝ)⁻¹^(2*Nat.card (Row τ (fun i=>(familyLengths τ p z i).val))) else 0)
  calc
    _=∑P : RawPairing τ (fun i=>(familyLengths τ p z i).val) (fun _=>0),
        if Wick.PreservesPartition
          (fun a=>VerticalDiagonalMixedRootWick.coordinate
            (schurSourceProductCoordinate τ (fun i=>(familyLengths τ p z i).val)
              (familyPaths τ p z).val.2.2.1 (familyPaths τ p z).val.2.2.2
              (familyPaths τ p z).val.1 (familyPaths τ p z).val.2.1)
            (fun i=>(familyPaths τ p z).val.1 i 0) (fun i=>(0,familyRoots τ p z i)) a.1) P ∧
          Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(familyLengths τ p z i).val)) P=∅
        then (d : ℝ)⁻¹^(2*Nat.card (Row τ (fun i=>(familyLengths τ p z i).val))) else 0 := by
      rw [←he]
      simp_rw [←energyOriginalRawEquiv_preserving_iff,energyOriginalRawEquiv_isolatedCopies]
    _=_ := by
      apply energyRegroup80_sum_eq_transport
      exact energyRegroup80_sum_subtype _ _ _

/-- Exact regrouping of the full proper original path/active-root family.
The block-isolation condition is a predicate of the SAME physical raw P. -/
theorem sum_active_path_pairings_eq_block_pairedRootMass
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) :
    (∑X : SchurSourcePathLabels τ l d m,∑c : Copy J  →  Fin d,
      (∏b : J,traceFreeDiagonalWeight (c (b,0)) (c (b,1)))*
        ∑W : SchurSourcePathPairing X (fun i=>(0,c i)),
          if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) W.val=∅
          then (d : ℝ)⁻¹^(2*Nat.card (Row τ l)) else 0)=
      ∑P : RawPairing τ l (fun _=>0),
        if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) P=∅
        then pairedRootMass τ l P d m else 0 := by
  have he := (activeSourceWickGeneratedEquiv (d:=d) (m:=m) τ l).sum_comp
    (fun Y=>if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) Y.1=∅
      then pairedRootCoefficient τ l Y.1 Y.2*(d : ℝ)⁻¹^(2*Nat.card (Row τ l)) else 0)
  simp_rw [pairedRootCoefficient] at he
  simp_rw [activeSourceWickGeneratedEquiv_root τ l] at he
  simp only [Fintype.sum_sigma,activeSourceWickGeneratedEquiv_raw] at he
  calc
    _=∑X : SchurSourcePathLabels τ l d m,∑c : Copy J  →  Fin d,
        ∑W : SchurSourcePathPairing X (fun i=>(0,c i)),
          if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) W.val=∅
          then (∏b : J,traceFreeDiagonalWeight (c (b,0)) (c (b,1)))*
            (d : ℝ)⁻¹^(2*Nat.card (Row τ l)) else 0 := by
      apply Finset.sum_congr rfl
      intro X hX
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W hW
      split_ifs <;> simp only [mul_zero]
    _=∑P : RawPairing τ l (fun _=>0),∑Y : GeneratedLabels τ l (fun _=>0) P d m,
        if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) P=∅
        then pairedRootCoefficient τ l P Y*(d : ℝ)⁻¹^(2*Nat.card (Row τ l)) else 0 := by
      apply energyRegroup80_sum3_sum2_eq_transport
      dsimp only [pairedRootCoefficient]
      convert he using 1
      · apply Finset.sum_congr rfl
        intro X hX
        apply Finset.sum_congr rfl
        intro c hc
        apply Finset.sum_congr rfl
        intro W hW
        by_cases hi : Wick.isolatedCopies (sourceEnergyBlockSlot τ l) W.val=∅
        · simp only [hi,ite_true]
          exact (ite_eq_left hi).symm
        · simp only [hi,ite_false]
          exact (ite_eq_right hi).symm
    _=_ := by
      apply Finset.sum_congr rfl
      intro P hP
      by_cases hi : Wick.isolatedCopies (sourceEnergyBlockSlot τ l) P=∅
      · simp only [hi,ite_true,pairedRootMass,←Finset.sum_mul]
      · simp only [hi,ite_false,Finset.sum_const_zero]

/-- The ACTUAL centered mixed source-vector energy moment, now in the
same original physical raw palette used by the component/Euler bounds.
Both the original mate and WHOLE energy-block survival are retained. -/
theorem integral_centered_sourceEnergyBlocks_eq_block_paired_raw_family
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑L : SourceEnergyLengths p,(∏i : Copy J,(p i).coeff (L i).val)*
        ∑P : RawPairing τ (fun i=>(L i).val) (fun _=>0),
          if Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(L i).val)) P=∅
          then pairedRootMass τ (fun i=>(L i).val) P d m else 0 := by
  rw [integral_centered_sourceEnergyBlocks_eq_surviving hd τ p]
  have he := (energyFamilyConfigEquiv (d:=d) (m:=m) τ p).symm.sum_comp
    (fun z=>(∏b : J,blockCoefficient τ p b (z b))*energyBlockSurvivorMass τ p z)
  calc
    _=∑Y : (ΣL : SourceEnergyLengths p,
        SchurSourcePathLabels τ (fun i=>(L i).val) d m × (Copy J → Fin d)),
      (∏b : J,blockCoefficient τ p b ((energyFamilyConfigEquiv τ p).symm Y b))*
        energyBlockSurvivorMass τ p ((energyFamilyConfigEquiv τ p).symm Y) := by
      apply energyRegroup80_sum_eq_transport
      exact he.symm
    _=_ := by
      simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro L hL
      have hp (X : SchurSourcePathLabels τ (fun i=>(L i).val) d m) (c : Copy J  →  Fin d) :
          (∏b : J,blockCoefficient τ p b
            ((energyFamilyConfigEquiv τ p).symm ⟨L,X,c⟩ b))=
            (∏i : Copy J,(p i).coeff (L i).val)*
              ∏b : J,traceFreeDiagonalWeight (c (b,0)) (c (b,1)) := by
        change (∏b : J,(∏u : Fin 2,(p (b,u)).coeff (L (b,u)).val)*
          traceFreeDiagonalWeight (c (b,0)) (c (b,1)))=_
        simp only [Finset.prod_mul_distrib,Copy,Fintype.prod_prod_type,Fin.prod_univ_two]
      simp_rw [hp,energyBlockSurvivorMass_eq_original_path_pairings τ p hrows]
      change (∑X : SchurSourcePathLabels τ (fun i=>(L i).val) d m,∑c : Copy J  →  Fin d,
        ((∏i : Copy J,(p i).coeff (L i).val)*
          ∏b : J,traceFreeDiagonalWeight (c (b,0)) (c (b,1)))*
            ∑W : SchurSourcePathPairing X (fun i=>(0,c i)),
              if Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(L i).val)) W.val=∅
              then (d : ℝ)⁻¹^(2*Nat.card (Row τ (fun i=>(L i).val))) else 0)=_
      have hr := congrArg
        (fun r : ℝ=>(∏i : Copy J,(p i).coeff (L i).val)*r)
        (sum_active_path_pairings_eq_block_pairedRootMass
          (d:=d) (m:=m) τ (fun i=>(L i).val))
      simpa only [Finset.mul_sum,mul_assoc] using hr

/-- Complete one-root palettes can now be removed while the computed
block-Wick support remains literal on the SAME original P. -/
theorem integral_centered_sourceEnergyBlocks_eq_surviving_block_paired_raw_family
    (hd : d  ≠  0) (τ : Copy J  →  FramedShape) (p : Copy J  →  Polynomial ℝ)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑L : SourceEnergyLengths p,(∏i : Copy J,(p i).coeff (L i).val)*
        ∑P∈survivingRootRawPairings τ (fun i=>(L i).val) (fun _=>0),
          if Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(L i).val)) P=∅
          then pairedRootMass τ (fun i=>(L i).val) P d m else 0 := by
  rw [integral_centered_sourceEnergyBlocks_eq_block_paired_raw_family hd τ p hrows]
  apply Finset.sum_congr rfl
  intro L hL
  congr 1
  have he := sum_weighted_pairedRootMass_eq_surviving (d:=d) (m:=m) hd τ
    (fun i=>(L i).val)
    (fun P=>if Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(L i).val)) P=∅
      then (1 : ℝ) else 0)
  simpa only [ite_mul,one_mul,zero_mul] using he

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy

end
