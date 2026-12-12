import graph.vertical.root.pair.free.interval
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.opened

/-!
# Source

This module collects the following parts, each in its own section:

- `source_gram_slots`: A stationary original Hermite source with one literal free Gram walk. Retained factors have their original degrees and physical incidences; no matching, generated kernel, decoder, or cardinal bound is
- `source_gram_circles`: The literal coordinate occurrences split into retained and fresh coordinates. Their generated mate relation, including any fixed original retained trace relation, has exactly the disjoint quotient spl
- `source_gram_restriction`: Exact restriction of a stationary-source matching at a literal mate-closed Gram interval. Both actual colored matchings are recovered, and inserting those restrictions rebuilds the original matching.
- `source_gram_rows`: Literal rows of one stationary-source interval graft. The generated opened local mate relation lifts along the actual slot injection. A zero-deficit local word therefore joins the two actual interval 
- `source_empty_gram_chart`: With no retained Hermite factors the stationary chart is precisely the original pure Gram word. Both generated kernels and all original mates are transported by literal erasure of the empty sum branch
-/

/-! ## `source_gram_slots` -/

section

/-! A stationary original Hermite source with one literal free Gram walk.
Retained factors have their original degrees and physical incidences; no
matching, generated kernel, decoder, or cardinal bound is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval

variable {F R C : Type} {n t : ℕ}

abbrev Factor (F : Type) (n : ℕ) := F ⊕ GramTraceFactor n
abbrev PhysicalRow (R : Type) (n : ℕ) := R ⊕ Fin (n+1)
abbrev PhysicalCircle (C : Type) (n : ℕ) := C ⊕ (Fin n × Fin 2)

def degree (r : F→ℕ) (n : ℕ) : Factor F n→ℕ := Sum.elim r (fun _=>1)

def endpoint (n : ℕ) (u : Fin 2) : Fin (n+1) :=
  if u=0 then 0 else Fin.last n

def factorRow (a : F→ R ⊕ Fin 2) (n : ℕ) : Factor F n→ PhysicalRow R n
  | .inl f => Sum.map id (endpoint n) (a f)
  | .inr (e,u) => .inr (if u.val<2 then e.castSucc else e.succ)

def factorCircle (c : F→ C) (n : ℕ) : Factor F n→ PhysicalCircle C n
  | .inl f => .inl (c f)
  | .inr (e,u) => .inr (e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩)

def coordinate {m d : ℕ} (a : F→ R ⊕ Fin 2) (c : F→ C) (n : ℕ)
    (S : R→ Fin m) (A : Fin (n+1)→ Fin m) (D : C→ Fin d)
    (G : Fin n→ Fin d × Fin d) (f : Factor F n) : Fin m × Fin d :=
  (Sum.elim S A (factorRow a n f),
    Sum.elim D (fun z=>if z.2=0 then (G z.1).1 else (G z.1).2) (factorCircle c n f))

abbrev RawPairing (r : F→ℕ) (n : ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (degree r n)=>z.1)

noncomputable def factorEquiv (p : Fin (n+1)) :
    Factor F n ⊕ GramTraceFactor t ≃ Factor F (n+t) :=
  (Equiv.sumAssoc F (GramTraceFactor n) (GramTraceFactor t)).trans
    (Equiv.sumCongr (Equiv.refl F) (gramFactorEquiv (t:=t) p))

 theorem factorEquiv_source (p : Fin (n+1)) (f : F) :
    factorEquiv (t:=t) p (.inl (.inl f))=.inl f := rfl

 theorem factorEquiv_old (p : Fin (n+1)) (e : Fin n) (u : Fin 4) :
    factorEquiv (F:=F) (t:=t) p (.inl (.inr (e,u)))=.inr (oldEdge (t:=t) p e,u) := rfl

 theorem factorEquiv_new (p : Fin (n+1)) (e : Fin t) (u : Fin 4) :
    factorEquiv (F:=F) (t:=t) p (.inr (e,u))=.inr (newEdge (t:=t) p e,u) := rfl

 theorem factorEquiv_degree (r : F→ℕ) (p : Fin (n+1)) (f : Factor F n ⊕ GramTraceFactor t) :
    degree r (n+t) (factorEquiv (t:=t) p f)=Sum.elim (degree r n) (fun _=>1) f := by
  cases f with
  | inl f=>cases f <;> rfl
  | inr f=>rfl

noncomputable def slotEquiv (r : F→ℕ) (p : Fin (n+1)) :
    GlobalSlots (degree r n) ⊕ GramWickSlot t ≃ GlobalSlots (degree r (n+t)) :=
  (Equiv.sumSigmaDistrib (fun f : Factor F n ⊕ GramTraceFactor t =>
    Fin (Sum.elim (degree r n) (fun _=>1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv (t:=t) p)
        (fun f=>finCongr (factorEquiv_degree (t:=t) r p f).symm))

 theorem slotEquiv_old_factor (r : F→ℕ) (p : Fin (n+1)) (z : GlobalSlots (degree r n)) :
    (slotEquiv (t:=t) r p (.inl z)).1=factorEquiv (t:=t) p (.inl z.1) := rfl

 theorem slotEquiv_new_factor (r : F→ℕ) (p : Fin (n+1)) (z : GramWickSlot t) :
    (slotEquiv (t:=t) r p (.inr z)).1=factorEquiv (t:=t) p (.inr z.1) := rfl

 theorem slotEquiv_source (r : F→ℕ) (p : Fin (n+1)) (f : F) (u : Fin (r f)) :
    slotEquiv (t:=t) r p (.inl ⟨.inl f,u⟩)=⟨.inl f,u⟩ := rfl

noncomputable def insertedPerm (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) : Equiv.Perm (GlobalSlots (degree r (n+t))) :=
  (slotEquiv (t:=t) r p).symm.trans
    ((Equiv.sumCongr P.val Q.val).trans (slotEquiv (t:=t) r p))

 theorem insertedPerm_old (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    insertedPerm r p Q P (slotEquiv (t:=t) r p (.inl z))=
      slotEquiv (t:=t) r p (.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

 theorem insertedPerm_new (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (z : GramWickSlot t) :
    insertedPerm r p Q P (slotEquiv (t:=t) r p (.inr z))=
      slotEquiv (t:=t) r p (.inr (Q.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def rawInsert (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) : RawPairing r (n+t) := by
  refine ⟨insertedPerm r p Q P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv (t:=t) r p).surjective z
    cases x with
    | inl z=>rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr z=>rw [insertedPerm_new,insertedPerm_new,Q.property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(slotEquiv (t:=t) r p).surjective z
    cases x with
    | inl z=>
      rw [insertedPerm_old] at h
      have he:=(slotEquiv_old_factor r p (P.val z)).symm.trans (h.trans (slotEquiv_old_factor r p z))
      exact P.property.2 z (Sum.inl.inj ((factorEquiv (F:=F) (t:=t) p).injective he))
    | inr z=>
      rw [insertedPerm_new] at h
      have he:=(slotEquiv_new_factor r p (Q.val z)).symm.trans (h.trans (slotEquiv_new_factor r p z))
      exact Q.property.2 z (Sum.inr.inj ((factorEquiv (F:=F) (t:=t) p).injective he))

 theorem rawInsert_old (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (z : GlobalSlots (degree r n)) :
    (rawInsert r p Q P).val (slotEquiv (t:=t) r p (.inl z))=
      slotEquiv (t:=t) r p (.inl (P.val z)) := insertedPerm_old r p Q P z

 theorem rawInsert_new (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (z : GramWickSlot t) :
    (rawInsert r p Q P).val (slotEquiv (t:=t) r p (.inr z))=
      slotEquiv (t:=t) r p (.inr (Q.val z)) := insertedPerm_new r p Q P z

 theorem rawInsert_joint_injective (r : F→ℕ) (p : Fin (n+1)) :
    Function.Injective (fun x : GramRawPairing t × RawPairing r n=>rawInsert r p x.1 x.2) := by
  intro x y h
  have hp : x.2=y.2 := by
    apply Wick.Pairing.ext
    intro z
    have hm:=congrArg (fun P : RawPairing r (n+t)=>P.val (slotEquiv (t:=t) r p (.inl z))) h
    rw [rawInsert_old,rawInsert_old] at hm
    exact Sum.inl.inj ((slotEquiv (t:=t) r p).injective hm)
  have hq : x.1=y.1 := by
    apply Wick.Pairing.ext
    intro z
    have hm:=congrArg (fun P : RawPairing r (n+t)=>P.val (slotEquiv (t:=t) r p (.inr z))) h
    rw [rawInsert_new,rawInsert_new] at hm
    exact Sum.inr.inj ((slotEquiv (t:=t) r p).injective hm)
  exact Prod.ext hq hp

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_circles` -/

section

/-! The literal coordinate occurrences split into retained and fresh
coordinates. Their generated mate relation, including any fixed original
retained trace relation, has exactly the disjoint quotient split. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n t : ℕ}

noncomputable def circleEquiv (p : Fin (n+1)) :
    PhysicalCircle C n ⊕ GramCoordinateOccurrence t ≃ PhysicalCircle C (n+t) :=
  (Equiv.sumAssoc C (Fin n × Fin 2) (Fin t × Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumProdDistrib (Fin n) (Fin t) (Fin 2)).symm.trans
      (Equiv.prodCongr (edgeEquiv (t:=t) p) (Equiv.refl _))))

 theorem circleEquiv_source (p : Fin (n+1)) (c : C) :
    circleEquiv (t:=t) p (.inl (.inl c))=.inl c:=rfl

 theorem circleEquiv_old (p : Fin (n+1)) (e : Fin n) (u : Fin 2) :
    circleEquiv (C:=C) (t:=t) p (.inl (.inr (e,u)))=.inr (oldEdge (t:=t) p e,u):=rfl

 theorem circleEquiv_new (p : Fin (n+1)) (e : Fin t) (u : Fin 2) :
    circleEquiv (C:=C) (t:=t) p (.inr (e,u))=.inr (newEdge (t:=t) p e,u):=rfl

 theorem factorCircle_old (c : F→ C) (p : Fin (n+1)) (f : Factor F n) :
    factorCircle c (n+t) (factorEquiv (t:=t) p (.inl f))=
      circleEquiv (t:=t) p (.inl (factorCircle c n f)):=by
  cases f with
  | inl f=>rfl
  | inr f=>rcases f with ⟨e,u⟩;fin_cases u <;> rfl

 theorem factorCircle_new (c : F→ C) (p : Fin (n+1)) (f : GramTraceFactor t) :
    factorCircle c (n+t) (factorEquiv (t:=t) p (.inr f))=
      circleEquiv (t:=t) p (.inr (gramFactorCoordinate f)):=by
  rcases f with ⟨e,u⟩
  fin_cases u <;> rfl

 theorem slotCircle_old (r : F→ℕ) (c : F→ C) (p : Fin (n+1)) (z : GlobalSlots (degree r n)) :
    factorCircle c (n+t) (slotEquiv (t:=t) r p (.inl z)).1=
      circleEquiv (t:=t) p (.inl (factorCircle c n z.1)):=by
  rw [slotEquiv_old_factor,factorCircle_old]

 theorem slotCircle_new (r : F→ℕ) (c : F→ C) (p : Fin (n+1)) (z : GramWickSlot t) :
    factorCircle c (n+t) (slotEquiv (t:=t) r p (.inr z)).1=
      circleEquiv (t:=t) p (.inr (gramFactorCoordinate z.1)):=by
  rw [slotEquiv_new_factor,factorCircle_new]

inductive CircleStep (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C)
    (P : RawPairing r n) : PhysicalCircle C n→ PhysicalCircle C n→ Prop
  | mate (z : GlobalSlots (degree r n)) : CircleStep r c n U P
      (factorCircle c n (P.val z).1) (factorCircle c n z.1)
  | retained (a b : C) (h : U a b) : CircleStep r c n U P (.inl a) (.inl b)

def circleSetoid (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C) (P : RawPairing r n) :
    Setoid (PhysicalCircle C n):=Relation.EqvGen.setoid (CircleStep r c n U P)

 theorem circleSetoid_mate (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    (circleSetoid r c n U P).r (factorCircle c n (P.val z).1) (factorCircle c n z.1):=
  Relation.EqvGen.rel _ _ (CircleStep.mate z)

 theorem circleSetoid_retained (r : F→ℕ) (c : F→ C) (n : ℕ) (U : Setoid C) (P : RawPairing r n)
    (a b : C) (h : U a b) : (circleSetoid r c n U P).r (.inl a) (.inl b):=
  Relation.EqvGen.rel _ _ (CircleStep.retained a b h)

section Kernel
variable (r : F→ℕ) (fc : F→ C) (U : Setoid C)
  (p : Fin (n+1)) (Q : GramRawPairing t) (P : RawPairing r n)
noncomputable def quotientCircleLabel (c : PhysicalCircle C (n+t)) :
    Quotient (circleSetoid r fc n U P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  match (circleEquiv (t:=t) p).symm c with
  | Sum.inl c => Sum.inl (Quotient.mk _ c)
  | Sum.inr c => Sum.inr (Quotient.mk _ c)

theorem quotientCircleLabel_old (c : PhysicalCircle C n) :
    quotientCircleLabel (t:=t) r fc U p Q P (circleEquiv (t:=t) p (Sum.inl c)) = Sum.inl (Quotient.mk _ c) := by
  simp only [quotientCircleLabel,Equiv.symm_apply_apply]

theorem quotientCircleLabel_new (c : GramCoordinateOccurrence t) :
    quotientCircleLabel (t:=t) r fc U p Q P (circleEquiv (t:=t) p (Sum.inr c)) = Sum.inr (Quotient.mk _ c) := by
  simp only [quotientCircleLabel,Equiv.symm_apply_apply]

theorem circleSetoid_le_label :
    circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P) ≤
      Setoid.ker (quotientCircleLabel (t:=t) r fc U p Q P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv (t:=t) r p).surjective z
    cases x with
    | inl z =>
      change quotientCircleLabel (t:=t) r fc U p Q P
        (factorCircle fc (n+t) ((rawInsert (t:=t) r p Q P).val (slotEquiv (t:=t) r p (Sum.inl z))).1) = _
      rw [rawInsert_old,slotCircle_old,slotCircle_old,quotientCircleLabel_old,quotientCircleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (circleSetoid_mate r fc n U P z))
    | inr z =>
      change quotientCircleLabel (t:=t) r fc U p Q P
        (factorCircle fc (n+t) ((rawInsert (t:=t) r p Q P).val (slotEquiv (t:=t) r p (Sum.inr z))).1) = _
      rw [rawInsert_new,slotCircle_new,slotCircle_new,quotientCircleLabel_new,quotientCircleLabel_new]
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))
  | retained a b h=>
    have h0:=quotientCircleLabel_old (t:=t) r fc U p Q P (Sum.inl a)
    have h1:=quotientCircleLabel_old (t:=t) r fc U p Q P (Sum.inl b)
    rw [circleEquiv_source] at h0 h1
    change quotientCircleLabel (t:=t) r fc U p Q P (.inl a)=quotientCircleLabel (t:=t) r fc U p Q P (.inl b)
    rw [h0,h1]
    exact congrArg Sum.inl (Quotient.sound (circleSetoid_retained r fc n U P a b h))

theorem circleSetoid_old_lift : circleSetoid r fc n U P ≤
    Setoid.comap (fun c => circleEquiv (t:=t) p (Sum.inl c))
      (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hg:=circleSetoid_mate r fc (n+t) U (rawInsert (t:=t) r p Q P)
      (slotEquiv (t:=t) r p (Sum.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hg
    exact hg
  | retained a b h=>
    change (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)).r
      (circleEquiv (t:=t) p (.inl (.inl a))) (circleEquiv (t:=t) p (.inl (.inl b)))
    rw [circleEquiv_source,circleEquiv_source]
    exact circleSetoid_retained r fc (n+t) U (rawInsert (t:=t) r p Q P) a b h

theorem circleSetoid_new_lift : gramCoordinateSetoid Q ≤
    Setoid.comap (fun c => circleEquiv (t:=t) p (Sum.inr c))
      (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hg:=circleSetoid_mate r fc (n+t) U (rawInsert (t:=t) r p Q P)
      (slotEquiv (t:=t) r p (Sum.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hg
    exact hg

theorem quotientCircleLabel_kernel_le : Setoid.ker (quotientCircleLabel (t:=t) r fc U p Q P) ≤
    circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (circleEquiv (t:=t) p).surjective x
  obtain ⟨y,rfl⟩ := (circleEquiv (t:=t) p).surjective y
  change quotientCircleLabel (t:=t) r fc U p Q P (circleEquiv (t:=t) p x) =
    quotientCircleLabel (t:=t) r fc U p Q P (circleEquiv (t:=t) p y) at h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [quotientCircleLabel_old,quotientCircleLabel_old] at h
      exact circleSetoid_old_lift (t:=t) r fc U p Q P (Quotient.exact (Sum.inl.inj h))
    | inr y => rw [quotientCircleLabel_old,quotientCircleLabel_new] at h;cases h
  | inr x =>
    cases y with
    | inl y => rw [quotientCircleLabel_new,quotientCircleLabel_old] at h;cases h
    | inr y =>
      rw [quotientCircleLabel_new,quotientCircleLabel_new] at h
      exact circleSetoid_new_lift (t:=t) r fc U p Q P (Quotient.exact (Sum.inr.inj h))

noncomputable def circleQuotientMap :
    Quotient (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) →
      Quotient (circleSetoid r fc n U P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  Quotient.lift (quotientCircleLabel (t:=t) r fc U p Q P) (fun _ _ h => circleSetoid_le_label (t:=t) r fc U p Q P h)

noncomputable def circleQuotientEquiv :
    Quotient (circleSetoid r fc (n+t) U (rawInsert (t:=t) r p Q P)) ≃
      Quotient (circleSetoid r fc n U P) ⊕ Quotient (gramCoordinateSetoid Q) := by
  apply Equiv.ofBijective (circleQuotientMap (t:=t) r fc U p Q P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (quotientCircleLabel_kernel_le (t:=t) r fc U p Q P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv (t:=t) p (Sum.inl c)),quotientCircleLabel_old r fc U p Q P c⟩
    | inr x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv (t:=t) p (Sum.inr c)),quotientCircleLabel_new r fc U p Q P c⟩
end Kernel

 theorem circleQuotient_card [Finite C] (r : F→ℕ) (c : F→ C) (U : Setoid C)
    (p : Fin (n+1)) (Q : GramRawPairing t) (P : RawPairing r n) :
    Nat.card (Quotient (circleSetoid r c (n+t) U (rawInsert r p Q P)))=
      Nat.card (Quotient (circleSetoid r c n U P))+Nat.card (Quotient (gramCoordinateSetoid Q)):=by
  rw [Nat.card_congr (circleQuotientEquiv r c U p Q P),Nat.card_sum]

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_restriction` -/

section

/-! Exact restriction of a stationary-source matching at a literal
mate-closed Gram interval. Both actual colored matchings are recovered,
and inserting those restrictions rebuilds the original matching. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F : Type} {n t : ℕ}
section Restrict
variable (r : F→ℕ) (p : Fin (n+1)) (Q : RawPairing r (n+t))

def IntervalMateClosed : Prop :=
  ∀z : GramWickSlot t,∃w : GramWickSlot t,
    slotEquiv (t:=t) r p (Sum.inr w)=Q.val (slotEquiv (t:=t) r p (Sum.inr z))

theorem interval_retained_mate_closed (h : IntervalMateClosed r p Q)
    (z : GlobalSlots (degree r n)) :
    ∃w : GlobalSlots (degree r n),
      slotEquiv (t:=t) r p (Sum.inl w)=Q.val (slotEquiv (t:=t) r p (Sum.inl z)) := by
  obtain ⟨w,hw⟩:=(slotEquiv (t:=t) r p).surjective
    (Q.val (slotEquiv (t:=t) r p (Sum.inl z)))
  cases w with
  | inl w =>exact ⟨w,hw⟩
  | inr w =>
    obtain ⟨v,hv⟩:=h w
    have he:=congrArg Q.val hw
    rw [Q.property.1] at he
    have hh:=hv.trans he
    have hc:=((slotEquiv (t:=t) r p).injective hh)
    cases hc

noncomputable def intervalRetainedMate (h : IntervalMateClosed r p Q)
    (z : GlobalSlots (degree r n)) : GlobalSlots (degree r n) :=
  Classical.choose (interval_retained_mate_closed r p Q h z)

noncomputable def intervalLocalMate (h : IntervalMateClosed r p Q) (z : GramWickSlot t) : GramWickSlot t :=
  Classical.choose (h z)

theorem intervalRetainedMate_spec (h : IntervalMateClosed r p Q)
    (z : GlobalSlots (degree r n)) :
    slotEquiv (t:=t) r p (Sum.inl (intervalRetainedMate r p Q h z))=
      Q.val (slotEquiv (t:=t) r p (Sum.inl z)) :=
  Classical.choose_spec (interval_retained_mate_closed r p Q h z)

theorem intervalLocalMate_spec (h : IntervalMateClosed r p Q) (z : GramWickSlot t) :
    slotEquiv (t:=t) r p (Sum.inr (intervalLocalMate r p Q h z))=
      Q.val (slotEquiv (t:=t) r p (Sum.inr z)) := Classical.choose_spec (h z)

theorem intervalRetainedMate_involutive (h : IntervalMateClosed r p Q) :
    Function.Involutive (intervalRetainedMate r p Q h) := by
  intro z
  apply Sum.inl.inj
  apply (slotEquiv (t:=t) r p).injective
  rw [intervalRetainedMate_spec,intervalRetainedMate_spec,Q.property.1]

theorem intervalLocalMate_involutive (h : IntervalMateClosed r p Q) :
    Function.Involutive (intervalLocalMate r p Q h) := by
  intro z
  apply Sum.inr.inj
  apply (slotEquiv (t:=t) r p).injective
  rw [intervalLocalMate_spec,intervalLocalMate_spec,Q.property.1]

noncomputable def intervalRetainedPerm (h : IntervalMateClosed r p Q) :
    Equiv.Perm (GlobalSlots (degree r n)) :=
  Equiv.ofBijective (intervalRetainedMate r p Q h) (intervalRetainedMate_involutive r p Q h).bijective

noncomputable def intervalLocalPerm (h : IntervalMateClosed r p Q) : Equiv.Perm (GramWickSlot t) :=
  Equiv.ofBijective (intervalLocalMate r p Q h) (intervalLocalMate_involutive r p Q h).bijective

noncomputable def intervalRetainedRaw (h : IntervalMateClosed r p Q) : RawPairing r n := by
  refine ⟨intervalRetainedPerm r p Q h,intervalRetainedMate_involutive r p Q h,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv (t:=t) r p (Sum.inl z))
  rw [←intervalRetainedMate_spec r p Q h z]
  dsimp only
  rw [slotEquiv_old_factor,slotEquiv_old_factor]
  exact congrArg (fun f=>factorEquiv (t:=t) p (Sum.inl f)) hz

noncomputable def intervalLocalRaw (h : IntervalMateClosed r p Q) : GramRawPairing t := by
  refine ⟨intervalLocalPerm r p Q h,intervalLocalMate_involutive r p Q h,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv (t:=t) r p (Sum.inr z))
  rw [←intervalLocalMate_spec r p Q h z]
  dsimp only
  rw [slotEquiv_new_factor,slotEquiv_new_factor]
  exact congrArg (fun f=>factorEquiv (t:=t) p (Sum.inr f)) hz

theorem intervalRaw_rebuild (h : IntervalMateClosed r p Q) :
    rawInsert r p (intervalLocalRaw r p Q h) (intervalRetainedRaw r p Q h)=Q := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨a,rfl⟩:=(slotEquiv (t:=t) r p).surjective z
  cases a with
  | inl z =>rw [rawInsert_old];exact intervalRetainedMate_spec r p Q h z
  | inr z =>rw [rawInsert_new];exact intervalLocalMate_spec r p Q h z

end Restrict
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_rows` -/

section

/-! Literal rows of one stationary-source interval graft. The generated
opened local mate relation lifts along the actual slot injection. A
zero-deficit local word therefore joins the two actual interval ends. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
open VerticalRootPairGramWick.FreeInterval
variable {F R : Type} {n t : ℕ}

def retainedPosition (p : Fin (n+1)) (q : Fin (n+1)) : Fin (n+t+1):=
  ⟨if p.val< q.val then q.val+t else q.val,by have hq:=q.isLt;split_ifs <;> omega⟩

def intervalPosition (p : Fin (n+1)) (q : Fin (t+1)) : Fin (n+t+1):=
  ⟨p.val+q.val,by have hp:=p.isLt;have hq:=q.isLt;omega⟩

noncomputable def walkRowEquiv (p : Fin (n+1)) : Fin (n+1) ⊕ Fin t ≃ Fin (n+t+1):=
  (edgeEquiv (t:=t) p.succ).trans (finCongr (by omega))

noncomputable def rowEquiv (p : Fin (n+1)) :
    PhysicalRow R n ⊕ Fin t ≃ PhysicalRow R (n+t):=
  (Equiv.sumAssoc R (Fin (n+1)) (Fin t)).trans
    (Equiv.sumCongr (Equiv.refl _) (walkRowEquiv (t:=t) p))

 theorem rowEquiv_source (p : Fin (n+1)) (q : R) :
    rowEquiv (t:=t) p (.inl (.inl q))=.inl q:=rfl

 theorem rowEquiv_walk (p : Fin (n+1)) (q : Fin (n+1)) :
    rowEquiv (R:=R) (t:=t) p (.inl (.inr q))=.inr (retainedPosition (t:=t) p q):=by
  apply congrArg Sum.inr
  apply Fin.ext
  change (if q.val< p.val+1 then q.val else q.val+t)=
    (if p.val< q.val then q.val+t else q.val)
  split_ifs <;> omega

 theorem rowEquiv_new (p : Fin (n+1)) (q : Fin t) :
    rowEquiv (R:=R) (t:=t) p (.inr q)=.inr (intervalPosition p q.succ):=by
  apply congrArg Sum.inr
  apply Fin.ext
  change p.val+1+q.val=p.val+(q.val+1)
  omega

 theorem rowEquiv_boundary_zero (p : Fin (n+1)) :
    rowEquiv (R:=R) (t:=t) p (.inl (.inr p))=.inr (intervalPosition p 0):=by
  rw [rowEquiv_walk]
  apply congrArg Sum.inr
  apply Fin.ext
  change (if p.val< p.val then p.val+t else p.val)=p.val+0
  simp

 theorem factorRow_new (a : F→ R ⊕ Fin 2) (p : Fin (n+1)) (f : GramTraceFactor t) :
    factorRow a (n+t) (factorEquiv (t:=t) p (.inr f))=
      .inr (intervalPosition p (gramFactorOpenedSample f)):=by
  rcases f with ⟨e,u⟩
  fin_cases u
  all_goals
    apply congrArg Sum.inr
    apply Fin.ext
  · rfl
  · rfl
  · change p.val+e.val+1=p.val+(e.val+1);omega
  · change p.val+e.val+1=p.val+(e.val+1);omega

 theorem slotRow_new (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1)) (z : GramWickSlot t) :
    factorRow a (n+t) (slotEquiv (t:=t) r p (.inr z)).1=
      .inr (intervalPosition p (gramFactorOpenedSample z.1)):=by
  rw [slotEquiv_new_factor,factorRow_new]

inductive RowStep (r : F→ℕ) (a : F→ R ⊕ Fin 2) (n : ℕ) (P : RawPairing r n) :
    PhysicalRow R n→ PhysicalRow R n→ Prop
  | mate (z : GlobalSlots (degree r n)) : RowStep r a n P
      (factorRow a n (P.val z).1) (factorRow a n z.1)

def rowSetoid (r : F→ℕ) (a : F→ R ⊕ Fin 2) (n : ℕ) (P : RawPairing r n) :
    Setoid (PhysicalRow R n):=Relation.EqvGen.setoid (RowStep r a n P)

 theorem rowSetoid_mate (r : F→ℕ) (a : F→ R ⊕ Fin 2) (n : ℕ) (P : RawPairing r n)
    (z : GlobalSlots (degree r n)) :
    (rowSetoid r a n P).r (factorRow a n (P.val z).1) (factorRow a n z.1):=
  Relation.EqvGen.rel _ _ (RowStep.mate z)

 theorem openedSampleSetoid_lift (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) :
    gramOpenedSampleSetoid Q≤ Setoid.comap (fun q=>Sum.inr (intervalPosition p q))
      (rowSetoid r a (n+t) (rawInsert r p Q P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hg:=rowSetoid_mate r a (n+t) (rawInsert r p Q P) (slotEquiv (t:=t) r p (.inr z))
    rw [rawInsert_new,slotRow_new,slotRow_new] at hg
    exact hg

 theorem leading_boundary_join (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0< t)
    (hδ : gramDimensionDeficit g=0) (P : RawPairing r n) :
    (rowSetoid r a (n+t) (rawInsert r p W.val P)).r
      (.inr (intervalPosition p (0 : Fin (t+1)))) (.inr (intervalPosition p (Fin.last t))):=
  openedSampleSetoid_lift r a p W.val P
    (gramOpenedSample_root_connected_of_zero_deficit g W ht hδ)

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_empty_gram_chart` -/

section

/-! With no retained Hermite factors the stationary chart is precisely
the original pure Gram word. Both generated kernels and all original mates
are transported by literal erasure of the empty sum branch. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.NoSource
open InitialWrapHermite CompressedLiftGram

def sourceDegree : Empty→ℕ:=Empty.elim
def sourceAttachment : Empty→ Empty⊕Fin 2:=Empty.elim
def sourceCircle : Empty→ Empty:=Empty.elim

noncomputable def slotEquiv (n : ℕ) : GlobalSlots (degree sourceDegree n)≃GramWickSlot n where
  toFun z:=match z with
    | ⟨.inl e,_⟩=>Empty.elim e
    | ⟨.inr f,u⟩=>⟨f,u⟩
  invFun z:=⟨.inr z.1,z.2⟩
  left_inv z:=by rcases z with ⟨f,u⟩;cases f with | inl e=>exact Empty.elim e | inr f=>rfl
  right_inv z:=rfl

noncomputable def rowEquiv (n : ℕ) : PhysicalRow Empty n≃Fin (n+1) where
  toFun:=Sum.elim Empty.elim id
  invFun:=Sum.inr
  left_inv z:=by cases z with | inl e=>exact Empty.elim e | inr z=>rfl
  right_inv z:=rfl

noncomputable def circleEquiv (n : ℕ) : PhysicalCircle Empty n≃GramCoordinateOccurrence n where
  toFun:=Sum.elim Empty.elim id
  invFun:=Sum.inr
  left_inv z:=by cases z with | inl e=>exact Empty.elim e | inr z=>rfl
  right_inv z:=rfl

noncomputable def rawColorEquiv (n : ℕ) : RawPairing sourceDegree n≃
    Wick.Pairing (fun z=>(slotEquiv n z).1) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    rcases z with ⟨f,u⟩
    cases f with
    | inl e=>exact Empty.elim e
    | inr f=>
      generalize hw : P ⟨.inr f,u⟩=w at hz ⊢
      rcases w with ⟨g,v⟩
      cases g with
      | inl e=>exact Empty.elim e
      | inr g=>exact congrArg Sum.inr hz
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    apply hn z
    rcases z with ⟨f,u⟩
    cases f with
    | inl e=>exact Empty.elim e
    | inr f=>
      generalize hw : P ⟨.inr f,u⟩=w at hz ⊢
      rcases w with ⟨g,v⟩
      cases g with
      | inl e=>exact Empty.elim e
      | inr g=>exact Sum.inr.inj hz

noncomputable def rawEquiv (n : ℕ) : RawPairing sourceDegree n≃GramRawPairing n :=
  (rawColorEquiv n).trans (Wick.slotPairingEquiv (slotEquiv n) (fun z=>z.1))

theorem rawEquiv_mate {n : ℕ} (P : RawPairing sourceDegree n)
    (z : GlobalSlots (degree sourceDegree n)) :
    (rawEquiv n P).val (slotEquiv n z)=slotEquiv n (P.val z) :=
  Wick.slotPairingEquiv_apply (slotEquiv n) (fun z=>z.1) (rawColorEquiv n P) z

theorem slotRow_chart {n : ℕ} (z : GlobalSlots (degree sourceDegree n)) :
    rowEquiv n (factorRow sourceAttachment n z.1)=gramFactorOpenedSample (slotEquiv n z).1 := by
  rcases z with ⟨f,u⟩
  cases f with
  | inl e=>exact Empty.elim e
  | inr f=>rfl

theorem slotCircle_chart {n : ℕ} (z : GlobalSlots (degree sourceDegree n)) :
    circleEquiv n (factorCircle sourceCircle n z.1)=gramFactorCoordinate (slotEquiv n z).1 := by
  rcases z with ⟨f,u⟩
  cases f with
  | inl e=>exact Empty.elim e
  | inr f=>
    rcases f with ⟨e,v⟩
    fin_cases v <;> rfl

theorem rowSetoid_forward_le {n : ℕ} (P : RawPairing sourceDegree n) :
    rowSetoid sourceDegree sourceAttachment n P≤
      Setoid.comap (rowEquiv n) (gramOpenedSampleSetoid (rawEquiv n P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=Relation.EqvGen.rel _ _ (GramOpenedSampleStep.mate (P:=rawEquiv n P) (slotEquiv n z))
    rw [rawEquiv_mate,←slotRow_chart,←slotRow_chart] at hh
    exact hh

theorem rowSetoid_backward_le {n : ℕ} (P : RawPairing sourceDegree n) :
    gramOpenedSampleSetoid (rawEquiv n P)≤
      Setoid.comap (rowEquiv n).symm (rowSetoid sourceDegree sourceAttachment n P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv n).surjective z
    change (rowSetoid sourceDegree sourceAttachment n P).r
      ((rowEquiv n).symm (gramFactorOpenedSample ((rawEquiv n P).val (slotEquiv n z)).1))
      ((rowEquiv n).symm (gramFactorOpenedSample (slotEquiv n z).1))
    rw [rawEquiv_mate,←slotRow_chart,←slotRow_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact rowSetoid_mate _ _ _ P z

theorem rowSetoid_iff {n : ℕ} (P : RawPairing sourceDegree n) (x y : PhysicalRow Empty n) :
    (rowSetoid sourceDegree sourceAttachment n P).r x y↔
      (gramOpenedSampleSetoid (rawEquiv n P)).r (rowEquiv n x) (rowEquiv n y) := by
  constructor
  · intro h
    exact rowSetoid_forward_le P h
  · intro h
    have hh:=rowSetoid_backward_le P h
    change (rowSetoid sourceDegree sourceAttachment n P).r
      ((rowEquiv n).symm (rowEquiv n x)) ((rowEquiv n).symm (rowEquiv n y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def rowQuotientEquiv {n : ℕ} (P : RawPairing sourceDegree n) :
    Quotient (rowSetoid sourceDegree sourceAttachment n P)≃
      Quotient (gramOpenedSampleSetoid (rawEquiv n P)) :=
  Quotient.congr (rowEquiv n) (rowSetoid_iff P)

theorem circleSetoid_forward_le {n : ℕ} (P : RawPairing sourceDegree n) :
    circleSetoid sourceDegree sourceCircle n ⊥ P≤
      Setoid.comap (circleEquiv n) (gramCoordinateSetoid (rawEquiv n P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=Relation.EqvGen.rel _ _ (GramCoordinateStep.mate (P:=rawEquiv n P) (slotEquiv n z))
    rw [rawEquiv_mate,←slotCircle_chart,←slotCircle_chart] at hh
    exact hh
  | retained x y h=>exact Empty.elim x

theorem circleSetoid_backward_le {n : ℕ} (P : RawPairing sourceDegree n) :
    gramCoordinateSetoid (rawEquiv n P)≤
      Setoid.comap (circleEquiv n).symm (circleSetoid sourceDegree sourceCircle n ⊥ P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv n).surjective z
    change (circleSetoid sourceDegree sourceCircle n ⊥ P).r
      ((circleEquiv n).symm (gramFactorCoordinate ((rawEquiv n P).val (slotEquiv n z)).1))
      ((circleEquiv n).symm (gramFactorCoordinate (slotEquiv n z).1))
    rw [rawEquiv_mate,←slotCircle_chart,←slotCircle_chart,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact circleSetoid_mate _ _ _ _ P z

theorem circleSetoid_iff {n : ℕ} (P : RawPairing sourceDegree n) (x y : PhysicalCircle Empty n) :
    (circleSetoid sourceDegree sourceCircle n ⊥ P).r x y↔
      (gramCoordinateSetoid (rawEquiv n P)).r (circleEquiv n x) (circleEquiv n y) := by
  constructor
  · intro h
    exact circleSetoid_forward_le P h
  · intro h
    have hh:=circleSetoid_backward_le P h
    change (circleSetoid sourceDegree sourceCircle n ⊥ P).r
      ((circleEquiv n).symm (circleEquiv n x)) ((circleEquiv n).symm (circleEquiv n y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientEquiv {n : ℕ} (P : RawPairing sourceDegree n) :
    Quotient (circleSetoid sourceDegree sourceCircle n ⊥ P)≃
      Quotient (gramCoordinateSetoid (rawEquiv n P)) :=
  Quotient.congr (circleEquiv n) (circleSetoid_iff P)

end EllipsoidFitting.Graph.StationaryGramSource.NoSource

end
