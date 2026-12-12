import graph.offdiag.schur.stationary.source
import graph.vertical.root.pair.gram.generated_kernels
import graph.stationary.source_singleton
import graph.stationary.source_leading
import graph.vertical.root.pair.generated.label_equiv
import graph.stationary.source

/-!
# Full kernels

This module collects the following parts, each in its own section:

- `raw_chart`: One selected original Fin3 root-pair walk is a genuine stationary Hermite source. All other copies and every original marked factor remain in the retained factor type, with their actual degrees and co
- `circle_proper`: True outer trace gluing supplies the retained relation of the one-walk stationary chart. Its generated circle relation maps into the actual Fin3 relation, so properness is derived from the actual nume
- `full_kernels`: Full generated kernels for one actual Fin3 root-pair walk. The six marked factors attach to the literal start/terminal rows, and the circle relation retains every actual outer trace join.
-/

/-! ## `raw_chart` -/

section

/-! One selected original Fin3 root-pair walk is a genuine stationary
Hermite source. All other copies and every original marked factor remain
in the retained factor type, with their actual degrees and colors.
This is a literal raw chart, not a generated-kernel or decoder premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type}

abbrev RetainedFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) :=ProductFactor τ (setLength l b 0)
noncomputable def retainedDegree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    RetainedFactor τ l b→ℕ:=productDegree τ k (setLength l b 0)

noncomputable def factorForward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.Factor (RetainedFactor τ l b) n→ ProductFactor τ (setLength l b n)
  | .inl ⟨j,.inl f⟩=>⟨j,.inl f⟩
  | .inl ⟨j,.inr (e,u)⟩=>
      if hj : j=b then False.elim (by
        have he:=e.isLt
        simp only [setLength,hj,ite_true,Nat.not_lt_zero] at he)
      else ⟨j,.inr (⟨e.val,by simpa only [setLength,hj,ite_false] using e.isLt⟩,u)⟩
  | .inr (e,u)=>⟨b,.inr (⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u)⟩

noncomputable def factorBackward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    ProductFactor τ (setLength l b n)→ StationaryGramSource.Factor (RetainedFactor τ l b) n
  | ⟨j,.inl f⟩=>.inl ⟨j,.inl f⟩
  | ⟨j,.inr (e,u)⟩=>
      if hj : j=b then .inr (⟨e.val,by simpa only [setLength,hj,ite_true] using e.isLt⟩,u)
      else .inl ⟨j,.inr (⟨e.val,by simpa only [setLength,hj,ite_false] using e.isLt⟩,u)⟩

theorem factorBackward_forward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ)
    (f : StationaryGramSource.Factor (RetainedFactor τ l b) n) :
    factorBackward τ l b n (factorForward τ l b n f)=f := by
  cases f with
  | inr f=>rcases f with ⟨e,u⟩;simp [factorForward,factorBackward]
  | inl f=>
    rcases f with ⟨j,f⟩
    cases f with
    | inl f=>rfl
    | inr f=>
      rcases f with ⟨e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa only [setLength,hj,ite_true,Nat.not_lt_zero] using e.isLt
        exact he.elim
      · simp only [factorForward,factorBackward,dite_eq_right hj]

theorem factorForward_backward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ)
    (f : ProductFactor τ (setLength l b n)) : factorForward τ l b n (factorBackward τ l b n f)=f := by
  rcases f with ⟨j,f⟩
  cases f with
  | inl f=>rfl
  | inr f=>
    rcases f with ⟨e,u⟩
    by_cases hj : j=b
    · subst j;simp [factorForward,factorBackward]
    · simp only [factorForward,factorBackward,dite_eq_right hj]

noncomputable def factorEquiv (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.Factor (RetainedFactor τ l b) n≃ProductFactor τ (setLength l b n) where
  toFun:=factorForward τ l b n
  invFun:=factorBackward τ l b n
  left_inv:=factorBackward_forward τ l b n
  right_inv:=factorForward_backward τ l b n

theorem factorEquiv_degree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
    (f : StationaryGramSource.Factor (RetainedFactor τ l b) n) :
    productDegree τ k (setLength l b n) (factorEquiv τ l b n f)=
      StationaryGramSource.degree (retainedDegree τ k l b) n f := by
  cases f with
  | inr f=>rfl
  | inl f=>
    rcases f with ⟨j,f⟩
    cases f with
    | inl f=>rfl
    | inr f=>
      rcases f with ⟨e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa only [setLength,hj,ite_true,Nat.not_lt_zero] using e.isLt
        exact he.elim
      · change productDegree τ k _ (factorForward τ l b n (.inl ⟨j,.inr (e,u)⟩))=_
        rw [factorForward,dite_eq_right hj]
        rfl

noncomputable def slotEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)≃
      GlobalSlots (productDegree τ k (setLength l b n)) :=
  Equiv.sigmaCongr (factorEquiv τ l b n)
    (fun f=>finCongr (factorEquiv_degree τ k l b n f).symm)

theorem slotEquiv_factor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)) :
    (slotEquiv τ k l b n z).1=factorEquiv τ l b n z.1 := rfl

@[simp] theorem slotEquiv_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
    (j : B) (f : VerticalRootPairWick.Factor (τ j))
    (a : Fin (VerticalRootPairWick.degree (τ j) (k j) f)) :
    slotEquiv τ k l b n ⟨.inl ⟨j,.inl f⟩,a⟩=⟨⟨j,.inl f⟩,a⟩ := rfl

noncomputable def rawColorEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.RawPairing (retainedDegree τ k l b) n≃
      Wick.Pairing (fun z=>(slotEquiv τ k l b n z).1) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    apply (factorEquiv τ l b n).injective
    simpa only [slotEquiv_factor] using hz
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    simpa only [slotEquiv_factor] using congrArg (factorEquiv τ l b n) hz

noncomputable def rawPairingEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.RawPairing (retainedDegree τ k l b) n≃RawPairing τ k (setLength l b n) :=
  (rawColorEquiv τ k l b n).trans (Wick.slotPairingEquiv (slotEquiv τ k l b n) (fun z=>z.1))

theorem rawPairingEquiv_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)) :
    (rawPairingEquiv τ k l b n P).val (slotEquiv τ k l b n z)=slotEquiv τ k l b n (P.val z) :=
  Wick.slotPairingEquiv_apply (slotEquiv τ k l b n) (fun z=>z.1) (rawColorEquiv τ k l b n P) z

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `circle_proper` -/

section

/-! True outer trace gluing supplies the retained relation of the one-walk
stationary chart. Its generated circle relation maps into the actual
Fin3 relation, so properness is derived from the actual numeric labels.
No backward kernel, quotient count or independent source model is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

abbrev RetainedCircle (τ : B→ FramedShape) (l : B→ℕ) (b : B) :=PhysicalCircle τ (setLength l b 0)
noncomputable def retainedFactorCircle (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    RetainedFactor τ l b→ RetainedCircle τ l b:=factorCircle τ (setLength l b 0)

noncomputable def circleForward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle τ l b) n→ PhysicalCircle τ (setLength l b n)
  | .inl (.inl a)=>.inl a
  | .inl (.inr (.inl j))=>.inr (.inl j)
  | .inl (.inr (.inr ⟨j,(e,u)⟩))=>
      if hj : j=b then False.elim (by
        have he:=e.isLt
        simp only [setLength,hj,ite_true,Nat.not_lt_zero] at he)
      else .inr (.inr ⟨j,(⟨e.val,by simpa only [setLength,hj,ite_false] using e.isLt⟩,u)⟩)
  | .inr (e,u)=>.inr (.inr ⟨b,(⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u)⟩)

omit [Fintype B] in
theorem slotCircle_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)) :
    factorCircle τ (setLength l b n) (slotEquiv τ k l b n z).1=
      circleForward τ l b n (StationaryGramSource.factorCircle (retainedFactorCircle τ l b) n z.1) := by
  rw [slotEquiv_factor]
  rcases z with ⟨f,a⟩
  cases f with
  | inr f=>rcases f with ⟨e,u⟩;fin_cases u <;> rfl
  | inl f=>
    rcases f with ⟨j,f⟩
    cases f with
    | inl f=>
      cases f with
      | inl f=>rfl
      | inr u=>fin_cases u <;> rfl
    | inr f=>
      rcases f with ⟨e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa only [setLength,hj,ite_true,Nat.not_lt_zero] using e.isLt
        exact he.elim
      · change factorCircle τ _ (factorForward τ l b n (.inl ⟨j,.inr (e,u)⟩))=_
        simp [factorForward,StationaryGramSource.factorCircle,retainedFactorCircle,
          factorCircle,circleForward,hj]

inductive RetainedTraceStep (τ : B→ FramedShape) (l : B→ℕ) (b : B) (next : B→ B) :
    RetainedCircle τ l b→ RetainedCircle τ l b→ Prop
  | trace (j : B) : RetainedTraceStep τ l b next
      (.inr (.inl (j,1))) (.inr (.inl (next j,0)))

def retainedTraceSetoid (τ : B→ FramedShape) (l : B→ℕ) (b : B) (next : B→ B) :
    Setoid (RetainedCircle τ l b):=Relation.EqvGen.setoid (RetainedTraceStep τ l b next)

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
  (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)

omit [Fintype B] in
theorem retainedTrace_forward_le : retainedTraceSetoid τ l b next≤
    Setoid.comap (fun a=>circleForward τ l b n (.inl a))
      (generatedCircleSetoid τ k (setLength l b n) next (rawPairingEquiv τ k l b n P)) := by
  apply Setoid.eqvGen_le
  intro a c h
  cases h with
  | trace j=>exact generatedCircleSetoid_trace τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) j

omit [Fintype B] in
theorem circleSetoid_forward_le :
    StationaryGramSource.circleSetoid (retainedDegree τ k l b) (retainedFactorCircle τ l b) n
      (retainedTraceSetoid τ l b next) P≤ Setoid.comap (circleForward τ l b n)
        (generatedCircleSetoid τ k (setLength l b n) next (rawPairingEquiv τ k l b n P)) := by
  apply Setoid.eqvGen_le
  intro a c h
  cases h with
  | mate z=>
    have hh:=generatedCircleSetoid_mate τ k (setLength l b n) next
      (rawPairingEquiv τ k l b n P) (slotEquiv τ k l b n z)
    rw [rawPairingEquiv_mate,slotCircle_chart,slotCircle_chart] at hh
    exact hh
  | retained a c h=>exact retainedTrace_forward_le τ k l b n next P h

omit [Fintype B] in
theorem gramProper_of_actual_labels {d m : ℕ}
    (X : SameRawNumericLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m) :
    StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ k l b)
      (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) P := by
  intro e he
  have hh:=circleSetoid_forward_le τ k l b n next P he
  have hc:=congrArg X.toGenerated.circle (Quotient.sound hh)
  exact X.toGenerated.gram_distinct b
    ⟨e.val,by simpa only [setLength_same] using e.isLt⟩ hc
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `full_kernels` -/

section

/-! Full generated kernels for one actual Fin3 root-pair walk. The six
marked factors attach to the literal start/terminal rows, and the circle
relation retains every actual outer trace join. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

abbrev RetainedRow (τ : B→ FramedShape) (l : B→ℕ) (b : B) :=
  CompressedLiftGram.SchurSourcePhysical.Stationary.RetainedRow τ l b

noncomputable def rowEquiv (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.PhysicalRow (RetainedRow τ l b) n≃PhysicalRow τ (setLength l b n) :=
  CompressedLiftGram.SchurSourcePhysical.Stationary.rowEquiv τ l b n

noncomputable def retainedAttachment (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    RetainedFactor τ l b→ RetainedRow τ l b ⊕ Fin 2
  | ⟨j,.inl (.inl z)⟩=>.inl (.inl ⟨j,z.1⟩)
  | ⟨j,.inl (.inr u)⟩=>
      if hj : j=b then .inr (if u.val<2 then 0 else 1)
      else .inl (.inr ⟨⟨j,hj⟩,if u.val<2 then 0 else Fin.last (l j)⟩)
  | ⟨j,.inr (e,u)⟩=>
      if hj : j=b then False.elim (by
        have he:=e.isLt
        simp only [setLength,hj,ite_true,Nat.not_lt_zero] at he)
      else .inl (.inr ⟨⟨j,hj⟩,⟨if u.val<2 then e.val else e.val+1,by
        change (if u.val<2 then e.val else e.val+1)< l j+1
        have he : e.val< l j:=by simpa only [setLength,hj,ite_false] using e.isLt
        split_ifs <;> omega⟩⟩)

omit [Fintype B] in
private theorem stationary_walkRow_ext {τ : B→ FramedShape} {l : B→ℕ} {j : B}
    {u v : Fin (l j+1)} (h : u.val=v.val) :
    (Sum.inr ⟨j,u⟩ : PhysicalRow τ l)=Sum.inr ⟨j,v⟩ := by
  have he : u=v:=Fin.ext h
  cases he
  rfl

omit [Fintype B] in
theorem factorRow_chart (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ)
    (z : StationaryGramSource.Factor (RetainedFactor τ l b) n) :
    rowEquiv τ l b n (StationaryGramSource.factorRow (retainedAttachment τ l b) n z)=
      factorRow τ (setLength l b n) (factorEquiv τ l b n z) := by
  change CompressedLiftGram.SchurSourcePhysical.Stationary.rowForward τ l b n
    (StationaryGramSource.factorRow (retainedAttachment τ l b) n z)=
      factorRow τ (setLength l b n) (factorForward τ l b n z)
  cases z with
  | inr z=>
    rcases z with ⟨e,u⟩
    simp only [StationaryGramSource.factorRow,factorForward,
      CompressedLiftGram.SchurSourcePhysical.Stationary.rowForward,factorRow]
    split_ifs <;> rfl
  | inl z=>
    rcases z with ⟨j,z⟩
    cases z with
    | inl z=>
      cases z with
      | inl z=>rfl
      | inr u=>
        by_cases hj : j=b
        · subst j
          fin_cases u <;> simp [StationaryGramSource.factorRow,retainedAttachment,
            StationaryGramSource.endpoint,CompressedLiftGram.SchurSourcePhysical.Stationary.rowForward,
            factorForward,factorRow,setLength] <;>
              apply stationary_walkRow_ext (τ:=τ) (l:=setLength l b n) <;> simp_all
        · fin_cases u <;> simp [StationaryGramSource.factorRow,retainedAttachment,
            CompressedLiftGram.SchurSourcePhysical.Stationary.rowForward,
            factorForward,factorRow,setLength,hj] <;>
              apply stationary_walkRow_ext (τ:=τ) (l:=setLength l b n) <;> simp_all
    | inr z=>
      rcases z with ⟨e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa only [setLength,hj,ite_true,Nat.not_lt_zero] using e.isLt
        exact he.elim
      · simp only [StationaryGramSource.factorRow,retainedAttachment,dite_eq_right hj,Sum.map_inl,id_eq,
          factorForward,CompressedLiftGram.SchurSourcePhysical.Stationary.rowForward,factorRow]
        split_ifs <;> rfl

omit [Fintype B] in
theorem slotRow_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)) :
    rowEquiv τ l b n (StationaryGramSource.factorRow (retainedAttachment τ l b) n z.1)=
      factorRow τ (setLength l b n) (slotEquiv τ k l b n z).1 := by
  rw [slotEquiv_factor,factorRow_chart]

section RowKernel
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ)
  (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)

omit [Fintype B] in
theorem rowSetoid_forward_le :
    StationaryGramSource.rowSetoid (retainedDegree τ k l b) (retainedAttachment τ l b) n P≤
      Setoid.comap (rowEquiv τ l b n)
        (generatedRowSetoid τ k (setLength l b n) (rawPairingEquiv τ k l b n P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have he:=generatedRowSetoid_mate τ k (setLength l b n) (rawPairingEquiv τ k l b n P)
      (slotEquiv τ k l b n z)
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart] at he
    exact he

omit [Fintype B] in
theorem rowSetoid_backward_le :
    generatedRowSetoid τ k (setLength l b n) (rawPairingEquiv τ k l b n P)≤
      Setoid.comap (rowEquiv τ l b n).symm
        (StationaryGramSource.rowSetoid (retainedDegree τ k l b) (retainedAttachment τ l b) n P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv τ k l b n).surjective z
    change (StationaryGramSource.rowSetoid _ _ _ P).r
      ((rowEquiv τ l b n).symm (factorRow τ _
        ((rawPairingEquiv τ k l b n P).val (slotEquiv τ k l b n z)).1))
      ((rowEquiv τ l b n).symm (factorRow τ _ (slotEquiv τ k l b n z).1))
    rw [rawPairingEquiv_mate,←slotRow_chart,←slotRow_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.rowSetoid_mate _ _ _ P z

omit [Fintype B] in
theorem rowSetoid_chart_iff (x y : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :
    (StationaryGramSource.rowSetoid (retainedDegree τ k l b) (retainedAttachment τ l b) n P).r x y↔
      (generatedRowSetoid τ k (setLength l b n) (rawPairingEquiv τ k l b n P)).r
        (rowEquiv τ l b n x) (rowEquiv τ l b n y) := by
  constructor
  · intro h
    exact rowSetoid_forward_le τ k l b n P h
  · intro h
    have he:=rowSetoid_backward_le τ k l b n P h
    change (StationaryGramSource.rowSetoid _ _ _ P).r
      ((rowEquiv τ l b n).symm (rowEquiv τ l b n x))
      ((rowEquiv τ l b n).symm (rowEquiv τ l b n y)) at he
    simpa only [Equiv.symm_apply_apply] using he

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryGramSource.rowSetoid (retainedDegree τ k l b) (retainedAttachment τ l b) n P)≃
      Quotient (generatedRowSetoid τ k (setLength l b n) (rawPairingEquiv τ k l b n P)) :=
  Quotient.congr (rowEquiv τ l b n) (rowSetoid_chart_iff τ k l b n P)

omit [Fintype B] in
@[simp] theorem rowQuotientChartEquiv_mk (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :
    rowQuotientChartEquiv τ k l b n P (Quotient.mk _ v)=Quotient.mk _ (rowEquiv τ l b n v) := rfl
end RowKernel

noncomputable def circleBackward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    PhysicalCircle τ (setLength l b n)→ StationaryGramSource.PhysicalCircle (RetainedCircle τ l b) n
  | .inl a=>.inl (.inl a)
  | .inr (.inl j)=>.inl (.inr (.inl j))
  | .inr (.inr ⟨j,(e,u)⟩)=>
      if hj : j=b then .inr (⟨e.val,by simpa only [setLength,hj,ite_true] using e.isLt⟩,u)
      else .inl (.inr (.inr ⟨j,(⟨e.val,by simpa only [setLength,hj,ite_false] using e.isLt⟩,u)⟩))

omit [Fintype B] in
theorem circleBackward_forward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ)
    (a : StationaryGramSource.PhysicalCircle (RetainedCircle τ l b) n) :
    circleBackward τ l b n (circleForward τ l b n a)=a := by
  cases a with
  | inr a=>rcases a with ⟨e,u⟩;simp [circleForward,circleBackward]
  | inl a=>
    cases a with
    | inl a=>rfl
    | inr a=>
      cases a with
      | inl j=>rfl
      | inr a=>
        rcases a with ⟨j,e,u⟩
        by_cases hj : j=b
        · have he : False:=by simpa only [setLength,hj,ite_true,Nat.not_lt_zero] using e.isLt
          exact he.elim
        · simp only [circleForward,circleBackward,dite_eq_right hj]

omit [Fintype B] in
theorem circleForward_backward (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ)
    (a : PhysicalCircle τ (setLength l b n)) : circleForward τ l b n (circleBackward τ l b n a)=a := by
  cases a with
  | inl a=>rfl
  | inr a=>
    cases a with
    | inl j=>rfl
    | inr a=>
      rcases a with ⟨j,e,u⟩
      by_cases hj : j=b
      · subst j
        simp [circleBackward,circleForward]
      · simp only [circleBackward,circleForward,dite_eq_right hj]

noncomputable def circleEquiv (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle τ l b) n≃PhysicalCircle τ (setLength l b n) where
  toFun:=circleForward τ l b n
  invFun:=circleBackward τ l b n
  left_inv:=circleBackward_forward τ l b n
  right_inv:=circleForward_backward τ l b n

omit [Fintype B] in
@[simp] theorem circleEquiv_source (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) (a : SourceCircles τ) :
    circleEquiv τ l b n (.inl (.inl a))=.inl a := rfl
omit [Fintype B] in
@[simp] theorem circleEquiv_outer (τ : B→ FramedShape) (l : B→ℕ) (b : B) (n : ℕ) (j : B×Fin 2) :
    circleEquiv τ l b n (.inl (.inr (.inl j)))=.inr (.inl j) := rfl

section CircleKernel
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
  (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)

omit [Fintype B] in
theorem circleSetoid_backward_le :
    generatedCircleSetoid τ k (setLength l b n) next (rawPairingEquiv τ k l b n P)≤
      Setoid.comap (circleEquiv τ l b n).symm
        (StationaryGramSource.circleSetoid (retainedDegree τ k l b) (retainedFactorCircle τ l b) n
          (retainedTraceSetoid τ l b next) P) := by
  apply Setoid.eqvGen_le
  intro a c h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv τ k l b n).surjective z
    change (StationaryGramSource.circleSetoid _ _ _ _ P).r
      ((circleEquiv τ l b n).symm (factorCircle τ _
        ((rawPairingEquiv τ k l b n P).val (slotEquiv τ k l b n z)).1))
      ((circleEquiv τ l b n).symm (factorCircle τ _ (slotEquiv τ k l b n z).1))
    rw [rawPairingEquiv_mate,slotCircle_chart,slotCircle_chart]
    change (StationaryGramSource.circleSetoid (retainedDegree τ k l b)
      (retainedFactorCircle τ l b) n (retainedTraceSetoid τ l b next) P).r
      ((circleEquiv τ l b n).symm (circleEquiv τ l b n
        (StationaryGramSource.factorCircle (retainedFactorCircle τ l b) n (P.val z).1)))
      ((circleEquiv τ l b n).symm (circleEquiv τ l b n
        (StationaryGramSource.factorCircle (retainedFactorCircle τ l b) n z.1)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.circleSetoid_mate _ _ _ _ _ z
  | trace j=>
    change (StationaryGramSource.circleSetoid (retainedDegree τ k l b) (retainedFactorCircle τ l b) n
      (retainedTraceSetoid τ l b next) P).r
        (.inl (.inr (.inl (j,1)))) (.inl (.inr (.inl (next j,0))))
    exact StationaryGramSource.circleSetoid_retained _ _ _ _ P _ _
      (Relation.EqvGen.rel _ _ (RetainedTraceStep.trace j))

omit [Fintype B] in
theorem circleSetoid_chart_iff
    (a c : StationaryGramSource.PhysicalCircle (RetainedCircle τ l b) n) :
    (StationaryGramSource.circleSetoid (retainedDegree τ k l b) (retainedFactorCircle τ l b) n
      (retainedTraceSetoid τ l b next) P).r a c↔
      (generatedCircleSetoid τ k (setLength l b n) next (rawPairingEquiv τ k l b n P)).r
        (circleEquiv τ l b n a) (circleEquiv τ l b n c) := by
  constructor
  · intro h
    exact circleSetoid_forward_le τ k l b n next P h
  · intro h
    have he:=circleSetoid_backward_le τ k l b n next P h
    change (StationaryGramSource.circleSetoid _ _ _ _ P).r
      ((circleEquiv τ l b n).symm (circleEquiv τ l b n a))
      ((circleEquiv τ l b n).symm (circleEquiv τ l b n c)) at he
    simpa only [Equiv.symm_apply_apply] using he

noncomputable def circleQuotientChartEquiv :
    Quotient (StationaryGramSource.circleSetoid (retainedDegree τ k l b) (retainedFactorCircle τ l b) n
      (retainedTraceSetoid τ l b next) P)≃
      Quotient (generatedCircleSetoid τ k (setLength l b n) next (rawPairingEquiv τ k l b n P)) :=
  Quotient.congr (circleEquiv τ l b n) (circleSetoid_chart_iff τ k l b n next P)
omit [Fintype B] in
@[simp] theorem circleQuotientChartEquiv_mk
    (v : StationaryGramSource.PhysicalCircle (RetainedCircle τ l b) n) :
    circleQuotientChartEquiv τ k l b n next P (Quotient.mk _ v)=Quotient.mk _ (circleEquiv τ l b n v) := rfl
omit [Fintype B] in
@[simp] theorem circleQuotientChartEquiv_symm_mk (v : PhysicalCircle τ (setLength l b n)) :
    (circleQuotientChartEquiv τ k l b n next P).symm (Quotient.mk _ v)=
      Quotient.mk _ ((circleEquiv τ l b n).symm v) := rfl
end CircleKernel
end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end
