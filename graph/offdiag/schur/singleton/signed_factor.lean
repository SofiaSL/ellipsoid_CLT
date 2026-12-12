import graph.stationary.source_terminal_singleton_labels
import graph.offdiag.schur.singleton.admissible
import graph.offdiag.schur.stationary.right_boundary

/-!
# Signed factor

This module collects the following parts, each in its own section:

- `primitive_equiv`: The full independent family of an actual internal singleton is an arbitrary proper shorter stationary word, one orientation and one sample label. The reader derives its orientation and restricted raw 
- `signed_factor`: Exact signed singleton factor in the actual Schur source family. Output weights, including zero sectors and tracefree signs, are retained before summation. The two true orientations and arbitrary samp
-/

/-! ## `primitive_equiv` -/

section

/-! The full independent family of an actual internal singleton is an
arbitrary proper shorter stationary word, one orientation and one sample
label. The reader derives its orientation and restricted raw matching
from the genuine generated singleton, rather than a reconstruction field. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}

abbrev ProperChartWord (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
    (n d m : ℕ):=
  ΣP : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
    {Y : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ n P d m //
      ChartAdmissible τ l s b n P Y}

section Primitive
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) (e : Fin n)

abbrev SingletonPrimitiveInput:=Equiv.Perm (Fin 2)×(ProperChartWord τ l s b n d m×Fin m)
abbrev SingletonPrimitiveOutput:={X : ProperChartWord τ l s b (n+1) d m //
  ∀v,(StationaryGramSource.rowSetoid (retainedDegree τ l s b) (retainedAttachment τ l b) (n+1) X.1).r
    v (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))→
    v=StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1))}

noncomputable def singletonPrimitiveWord (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    ProperChartWord τ l s b (n+1) d m:=
  ⟨StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e X.1 X.2.1.1,
    (singletonAdmissibleLabelsEquiv τ l s b e X.1 X.2.1.1).symm (X.2.1.2,X.2.2)⟩

noncomputable def singletonPrimitiveOutput (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    SingletonPrimitiveOutput τ l s b e (d:=d) (m:=m):=
  ⟨singletonPrimitiveWord τ l s b e X,
    StationaryGramSource.singletonRawInsert_generated_singleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) e X.1 X.2.1.1⟩

 omit [Fintype I] in
 theorem singletonPrimitiveOutput_injective :
    Function.Injective (singletonPrimitiveOutput τ l s b e (d:=d) (m:=m)):=by
  rintro ⟨π,⟨⟨P,Y⟩,v⟩⟩ ⟨ρ,⟨⟨Q,Z⟩,w⟩⟩ h
  have hw:=congrArg Subtype.val h
  have hr:=congrArg (fun X : ProperChartWord τ l s b (n+1) d m=>X.1) hw
  change StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P=
    StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e ρ Q at hr
  have hp : (π,P)=(ρ,Q):=StationaryGramSource.singletonRawInsert_joint_injective _ e hr
  have hπ:=congrArg Prod.fst hp
  have hP:=congrArg Prod.snd hp
  dsimp only at hπ hP
  subst ρ
  subst Q
  have hL:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change (singletonAdmissibleLabelsEquiv τ l s b e π P).symm (Y,v)=
    (singletonAdmissibleLabelsEquiv τ l s b e π P).symm (Z,w) at hL
  have hh:=(singletonAdmissibleLabelsEquiv τ l s b e π P).symm.injective hL
  cases hh
  rfl

omit [Fintype I] in
theorem properChartWord_cast_eq {P Q : StationaryGramSource.RawPairing (retainedDegree τ l s b) (n+1)}
    (h : P=Q) (Y : {Y : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (n+1) Q d m //
      ChartAdmissible τ l s b (n+1) Q Y}) :
    (⟨P,h.symm ▸ Y⟩ : ProperChartWord τ l s b (n+1) d m)=⟨Q,Y⟩:=by
  cases h
  rfl

 omit [Fintype I] in
 theorem singletonPrimitiveOutput_surjective :
    Function.Surjective (singletonPrimitiveOutput τ l s b e (d:=d) (m:=m)):=by
  rintro ⟨⟨Q,Y⟩,hs⟩
  let hd:=Y.property.selectedGram_distinct e.succ
  let E:=StationaryGramSource.singletonActualPortEquiv (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ e Q Y.val hs hd
  let P:=StationaryGramSource.singletonActualErasedRaw (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ e Q Y.val hs hd
  have hr : StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e E.symm P=Q:=
    StationaryGramSource.singletonActualErasedRaw_rebuild _ _ _ _ e Q Y.val hs hd
  let Y' : {Z : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (n+1)
      (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e E.symm P) d m //
      ChartAdmissible τ l s b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e E.symm P) Z}:=
    hr.symm ▸ Y
  let Z:=(singletonAdmissibleLabelsEquiv τ l s b e E.symm P) Y'
  refine ⟨(E.symm,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e E.symm P,
    (singletonAdmissibleLabelsEquiv τ l s b e E.symm P).symm Z⟩ :
      ProperChartWord τ l s b (n+1) d m)=⟨Q,Y⟩
  have hz:=(singletonAdmissibleLabelsEquiv τ l s b e E.symm P).symm_apply_apply Y'
  change (singletonAdmissibleLabelsEquiv τ l s b e E.symm P).symm Z=Y' at hz
  rw [hz]
  exact properChartWord_cast_eq τ l s b hr Y

noncomputable def singletonPrimitiveEquiv : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)≃
    SingletonPrimitiveOutput τ l s b e (d:=d) (m:=m):=
  Equiv.ofBijective (singletonPrimitiveOutput τ l s b e)
    ⟨singletonPrimitiveOutput_injective τ l s b e,singletonPrimitiveOutput_surjective τ l s b e⟩
end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `signed_factor` -/

section

/-! Exact signed singleton factor in the actual Schur source family.
Output weights, including zero sectors and tracefree signs, are retained
before summation. The two true orientations and arbitrary sample label
produce exactly 2m/d², with no absolute value or label-freshness loss. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}
section Signed
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) (e : Fin n)
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (kind : I→ VerticalDiagonalMixedRootWick.RootKind d)

 theorem singletonGraft_signed_root_label_sum (π : Equiv.Perm (Fin 2)) :
    (∑X : GeneratedLabels τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))=
    (m : ℝ)*(∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))):=by
  let E:=singletonGraftIndependentLabelsEquiv τ l s b e π P (d:=d) (m:=m)
  let f : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×Fin m→ℝ:=
    fun X=>∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.1.circle (Quotient.mk _ (.inr (.inr c))))
  have hE:=E.sum_comp f
  have hpoint (X : GeneratedLabels τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P) d m) :
      f (E X)=∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))):=by
    apply Finset.prod_congr rfl
    intro c _
    rw [singletonGraftIndependentLabels_output_circle]
  simp_rw [hpoint] at hE
  rw [hE,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

 theorem singletonGraft_physicalRows_card : Nat.card (Row τ (setLength l b (n+1)))=
    Nat.card (Row τ (setLength l b n))+1:=by
  have hu : Nat.card (Row τ (setLength l b (n+1)))=Nat.card (RetainedRow τ l b)+(n+2):=by
    rw [←Nat.card_congr (rowEquiv τ l b (n+1)),Nat.card_sum,Nat.card_fin]
  have ho : Nat.card (Row τ (setLength l b n))=Nat.card (RetainedRow τ l b)+(n+1):=by
    rw [←Nat.card_congr (rowEquiv τ l b n),Nat.card_sum,Nat.card_fin]
  omega

 theorem singletonGraft_normalized_signed_orientation_sum :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b (n+1)))))=
    (2*(m : ℝ)*(d : ℝ)⁻¹^2)*
      ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))):=by
  have hp : Fintype.card (Equiv.Perm (Fin 2))=2:=by
    rw [Fintype.card_perm,Fintype.card_fin]
    norm_num
  simp_rw [singletonGraft_signed_root_label_sum τ l s b e P kind]
  rw [singletonGraft_physicalRows_card τ l b]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hp,Nat.mul_add,pow_add]
  norm_num
  ring

 theorem singletonGraft_normalized_signed_orientation_sum_eq_gamma (γ : ℝ) (hd : 0< d)
    (hcal : 2*(m : ℝ)=γ*(d : ℝ)^2) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b (n+1)))))=
    γ*((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))):=by
  rw [singletonGraft_normalized_signed_orientation_sum τ l s b e P kind]
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hd)
  have hfac : 2*(m : ℝ)*(d : ℝ)⁻¹^2=γ:=by
    rw [hcal]
    field_simp [hd0]
  rw [hfac]
end Signed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
