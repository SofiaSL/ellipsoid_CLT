import graph.vertical.root.pair.terminal.enumeration_resources
import graph.offdiag.gram.actual.strip_source_counts

/-!
# Gaussian fresh weight

This module collects the following parts, each in its own section:

- `exact_hit_collision_mass`: Exact-H factorization of the COMPLETE original source collision sum. Both original Code families, signs and rank weights remain inside the sum until the genuine untouched numerical coordinates have be
- `gaussian_fresh_weight`: Exact Gaussian normalization of the complete actual untouched Code mass. The per-State factor is the HALF strip weight; a separate full finite orientation sum supplies its factor2. No absolute value o
-/

/-! ## `exact_hit_collision_mass` -/

section

/-! Exact-H factorization of the COMPLETE original source collision sum.
Both original Code families, signs and rank weights remain inside the sum
until the genuine untouched numerical coordinates have been summed out. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
noncomputable local instance terminalExactMassQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

private theorem sum_subtype_of_zero_outside {A : Type} [Fintype A]
    (P : A → Prop) [DecidablePred P] (f : A → ℝ)
    (hf : ∀ a, ¬ P a → f a = 0) :
    (∑ a : A, f a) = ∑ a : {a : A // P a}, f a.val := by
  calc
    _ = ∑ a : A, if P a then f a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : P a
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha, hf a ha]
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun a => by simp) f

private theorem jointSignedTerm_proper_weight
    {AR AC : Type} [Finite AR] [Finite AC] {r : Setoid AR} {s : Setoid AC}
    {rs : List (AR × AR)} {cs : List (AC × AC)} {d m : ℕ}
    (P : (Quotient s → Fin d) → Prop) [DecidablePred P]
    (T : Prop) [Decidable T] (w a : ℝ) (c : Code AR r rs) (e : Code AC s cs) :
    (if T then w * jointSignedTerm
      (fun (_ : Quotient r → Fin m) g => if P g then a else 0) c e else 0) =
      jointSignedTerm (fun (_ : Quotient r → Fin m) g =>
        if P g then (if T then w * a else 0) else 0) c e := by
  by_cases ht : T
  · rw [ite_eq_left ht]
    have he : (fun (_ : Quotient r → Fin m) (g : Quotient s → Fin d) =>
        if P g then (if T then w * a else 0) else 0) =
        (fun (_ : Quotient r → Fin m) g => w * (if P g then a else 0)) := by
      funext f g
      by_cases hp : P g <;> simp only [ht, hp, ite_true, ite_false, mul_zero]
    rw [he]
    unfold jointSignedTerm
    simp_rw [← Finset.mul_sum]
    ring
  · simp only [ht, ite_false, ite_self, jointSignedTerm, Finset.sum_const_zero, mul_zero]

variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

/-- Every computed retained lower Code has an actual original inverse,
so its joint hit-mask cardinal is funded by its own two collision ranks. -/
theorem terminalRetainedHitMask_card_le_ranks
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    (e : TerminalRetainedSourceCircleCodes σ κ next X H) :
    (terminalRetainedHitMask σ κ next X H c e).card ≤ 4 * rank c + 4 * rank e := by
  let cr : TerminalUntouchedSourceRowCodes σ κ next X H :=
    (inheritedUntouchedCodeEquiv (terminalUntouchedSourceRowChart σ κ next X H)
      (sourceRowForbiddenAt σ X.length)
      (untouchedSourceRowChart_separation σ κ next (cleanStreamEquiv X).1.val X
        (terminalGlobalWitness σ κ next X) H hs)).symm c
  let ce : TerminalUntouchedSourceCircleCodes σ κ next X H :=
    (inheritedUntouchedCodeEquiv (terminalUntouchedSourceCircleChart σ κ next X H)
      (sourceCircleForbiddenAt σ X.length)
      (untouchedSourceCircleChart_separation σ κ next (cleanStreamEquiv X).1.val X
        (terminalGlobalWitness σ κ next X) H hs)).symm e
  have hc : terminalInheritedUntouchedSourceRowCode σ κ next X H hs cr = c :=
    Equiv.apply_symm_apply _ c
  have he : terminalInheritedUntouchedSourceCircleCode σ κ next X H hs ce = e :=
    Equiv.apply_symm_apply _ e
  have hh := terminalHitUnits_card_le_ranks σ κ next X cr.val ce.val
  rw [terminalInheritedSourceCode_hitMask σ κ next X H hs cr ce,
    ← terminalInheritedSourceRowCode_rank σ κ next X H hs cr,
    ← terminalInheritedSourceCircleCode_rank σ κ next X H hs ce, hc, he] at hh
  exact hh

noncomputable def terminalRetainedHitMass (d m : ℕ) (weight : ℕ → ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ c : TerminalRetainedSourceRowCodes σ κ next X H,
    ∑ e : TerminalRetainedSourceCircleCodes σ κ next X H,
      jointSignedTerm
        (fun (_ : Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ
              (cleanStreamEquiv X).1.val X H)) → Fin m)
          (g : RetainedUnitCircleClass σ κ next (cleanStreamEquiv X).1.val X H → Fin d) =>
          if retainedProper σ κ next (cleanStreamEquiv X).1.val X H g then
            (if terminalRetainedHitMask σ κ next X H c e = H then weight (rank c) (rank e) * a else 0)
          else 0) c e

/-- The exact original hit mask and both ranks pass to the true computed
retained pair lists. The fresh factor is evaluated after the full signed
family sum; no contracted source-injection premise is used. -/
theorem compactSourceHitValue_eq_terminalRetainedHitMass
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (d m : ℕ) (weight : ℕ → ℕ → ℝ) (a : ℝ) :
    compactSourceHitValue σ κ next X d m H weight (fun _ _ => a) =
      terminalRetainedHitMass σ κ next X H d m weight a *
        ((m : ℝ) * (d.descFactorial 2 : ℝ)) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H} := by
  let f (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
      (sourceRowForbiddenAt σ X.length))
      (e : Code _ (circleSetoidAt σ κ X.length next X.raw) (sourceCircleForbiddenAt σ X.length)) : ℝ :=
    if terminalHitUnits σ κ next X (terminal c) (terminal e) = H then
      weight (rank c) (rank e) * jointSignedTerm
        (fun (_ : WriterRowClass σ κ X → Fin m) (g : WriterCircleClass σ κ next X → Fin d) =>
          if CompactPortProperAt σ κ X.length next X.raw g then a else 0) c e else 0
  have hr (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
      (sourceRowForbiddenAt σ X.length))
      (e : Code _ (circleSetoidAt σ κ X.length next X.raw) (sourceCircleForbiddenAt σ X.length))
      (he : terminalHitUnits σ κ next X (terminal c) (terminal e) = H) :
      rowHitUnits X c ⊆ H ∧ circleHitUnits σ κ next X e ⊆ H := by
    rw [← collisionHitUnits_eq_terminal] at he
    constructor
    · intro z hz
      rw [← he]
      exact Finset.mem_union_left _ hz
    · intro z hz
      rw [← he]
      exact Finset.mem_union_right _ hz
  let aH (c : TerminalRetainedSourceRowCodes σ κ next X H)
      (e : TerminalRetainedSourceCircleCodes σ κ next X H) : ℝ :=
    if terminalRetainedHitMask σ κ next X H c e = H then weight (rank c) (rank e) * a else 0
  let ER : {c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
      (sourceRowForbiddenAt σ X.length) // rowHitUnits X c ⊆ H} ≃
      TerminalUntouchedSourceRowCodes σ κ next X H :=
    Equiv.subtypeEquivRight (fun c => (terminalSourceRowCode_untouched_iff σ κ next X H c).symm)
  let EC : {e : Code _ (circleSetoidAt σ κ X.length next X.raw)
      (sourceCircleForbiddenAt σ X.length) // circleHitUnits σ κ next X e ⊆ H} ≃
      TerminalUntouchedSourceCircleCodes σ κ next X H :=
    Equiv.subtypeEquivRight (fun e => (terminalSourceCircleCode_untouched_iff σ κ next X H e).symm)
  have hstart : compactSourceHitValue σ κ next X d m H weight (fun _ _ => a) =
      ∑ c, ∑ e, f c e := by
    unfold compactSourceHitValue jointFilteredSignedSum
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [f]
    by_cases hh : terminalHitUnits σ κ next X (terminal c) (terminal e) = H <;>
      simp only [hh, ite_true, ite_false]
  calc
    _ = ∑ c, ∑ e, f c e := hstart
    _ = ∑ c : {c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
        (sourceRowForbiddenAt σ X.length) // rowHitUnits X c ⊆ H}, ∑ e, f c.val e := by
      have hz (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
          (sourceRowForbiddenAt σ X.length)) (hc : ¬ rowHitUnits X c ⊆ H) : (∑ e, f c e) = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        apply ite_eq_right
        intro he
        exact hc (hr c e he).1
      have ht := sum_subtype_of_zero_outside
        (A := Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
          (sourceRowForbiddenAt σ X.length))
        (fun c => rowHitUnits X c ⊆ H) (fun c => ∑ e, f c e) hz
      exact ht
    _ = ∑ c : TerminalUntouchedSourceRowCodes σ κ next X H, ∑ e, f c.val e := by
      apply Fintype.sum_equiv ER
      intro c
      rfl
    _ = ∑ c : TerminalUntouchedSourceRowCodes σ κ next X H,
        ∑ e : {e : Code _ (circleSetoidAt σ κ X.length next X.raw)
          (sourceCircleForbiddenAt σ X.length) // circleHitUnits σ κ next X e ⊆ H}, f c.val e.val := by
      apply Finset.sum_congr rfl
      intro c _
      have hz (e : Code _ (circleSetoidAt σ κ X.length next X.raw)
          (sourceCircleForbiddenAt σ X.length)) (he : ¬ circleHitUnits σ κ next X e ⊆ H) : f c.val e = 0 := by
        apply ite_eq_right
        intro hh
        exact he (hr c.val e hh).2
      have ht := sum_subtype_of_zero_outside
        (A := Code _ (circleSetoidAt σ κ X.length next X.raw) (sourceCircleForbiddenAt σ X.length))
        (fun e => circleHitUnits σ κ next X e ⊆ H) (fun e => f c.val e) hz
      exact ht
    _ = ∑ c : TerminalUntouchedSourceRowCodes σ κ next X H,
        ∑ e : TerminalUntouchedSourceCircleCodes σ κ next X H, f c.val e.val := by
      apply Finset.sum_congr rfl
      intro c _
      apply Fintype.sum_equiv EC
      intro e
      rfl
    _ = ∑ c : TerminalUntouchedSourceRowCodes σ κ next X H,
        ∑ e : TerminalUntouchedSourceCircleCodes σ κ next X H,
          jointSignedTerm
            (fun (_ : WriterRowClass σ κ X → Fin m) (g : WriterCircleClass σ κ next X → Fin d) =>
              if CompactPortProperAt σ κ X.length next X.raw g then
                aH (terminalInheritedUntouchedSourceRowCode σ κ next X H hs c)
                  (terminalInheritedUntouchedSourceCircleCode σ κ next X H hs e) else 0) c.val e.val := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [f, aH]
      rw [terminalInheritedSourceCode_hitMask σ κ next X H hs c e,
        ← terminalInheritedSourceRowCode_rank σ κ next X H hs c,
        ← terminalInheritedSourceCircleCode_rank σ κ next X H hs e]
      exact jointSignedTerm_proper_weight _ _ _ _ c.val e.val
    _ = _ := sum_terminal_untouched_compact_collision_mass σ κ next X H hs d m aH

/-- The complete original row/circle signed sum is partitioned by its
actual joint hit mask, then evaluated on the computed retained families. -/
theorem complete_compact_collision_sum_eq_terminalRetainedHitMass
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) (d m : ℕ) (a : ℝ) :
    (∑ c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw)
        (sourceRowForbiddenAt σ X.length),
      signedTerm (fun (_ : WriterRowClass σ κ X → Fin m) =>
        ∑ e : Code _ (circleSetoidAt σ κ X.length next X.raw) (sourceCircleForbiddenAt σ X.length),
          signedTerm (fun (g : WriterCircleClass σ κ next X → Fin d) =>
            if CompactPortProperAt σ κ X.length next X.raw g then a else 0) e) c) =
      ∑ H : Finset (IntrinsicUnit X),
        terminalRetainedHitMass σ κ next X H d m (fun _ _ => 1) a *
          ((m : ℝ) * (d.descFactorial 2 : ℝ)) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H} := by
  rw [complete_compact_collision_sum_eq_hit_partition σ κ next X d m (fun _ _ => a)]
  apply Finset.sum_congr rfl
  intro H _
  exact compactSourceHitValue_eq_terminalRetainedHitMass σ κ next X H hs d m (fun _ _ => 1) a
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `gaussian_fresh_weight` -/

section

/-! Exact Gaussian normalization of the complete actual untouched Code
mass. The per-State factor is the HALF strip weight; a separate full finite
orientation sum supplies its factor2. No absolute value or fixed-source
profile bound is introduced. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
noncomputable local instance gaussianFreshQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

noncomputable def terminalUntouchedCompactMass
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) (d m : ℕ)
    (a : TerminalRetainedSourceRowCodes σ κ next X H→ TerminalRetainedSourceCircleCodes σ κ next X H→ℝ) : ℝ:=
  ∑c : TerminalUntouchedSourceRowCodes σ κ next X H,
    ∑e : TerminalUntouchedSourceCircleCodes σ κ next X H,
      jointSignedTerm (fun (_ : WriterRowClass σ κ X→ Fin m) (g : WriterCircleClass σ κ next X→ Fin d)=>
        if CompactPortProperAt σ κ X.length next X.raw g then
          a (terminalInheritedUntouchedSourceRowCode σ κ next X H hs c)
            (terminalInheritedUntouchedSourceCircleCode σ κ next X H hs e) else 0) c.val e.val

noncomputable def terminalRetainedCompactMass (d m : ℕ)
    (a : TerminalRetainedSourceRowCodes σ κ next X H→ TerminalRetainedSourceCircleCodes σ κ next X H→ℝ) : ℝ:=
  ∑c : TerminalRetainedSourceRowCodes σ κ next X H,
    ∑e : TerminalRetainedSourceCircleCodes σ κ next X H,
      jointSignedTerm
        (fun (_ : Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ (cleanStreamEquiv X).1.val X H))→ Fin m)
          (g : RetainedUnitCircleClass σ κ next (cleanStreamEquiv X).1.val X H→ Fin d)=>
            if retainedProper σ κ next (cleanStreamEquiv X).1.val X H g then a c e else 0) c e

theorem terminalUntouchedCompactMass_eq_retained
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) (d m : ℕ)
    (a : TerminalRetainedSourceRowCodes σ κ next X H→ TerminalRetainedSourceCircleCodes σ κ next X H→ℝ) :
    terminalUntouchedCompactMass σ κ next X H hs d m a=
      terminalRetainedCompactMass σ κ next X H d m a*
        ((m : ℝ)*(d.descFactorial 2 : ℝ))^Fintype.card {z : IntrinsicUnit X //z∉H} :=
  sum_terminal_untouched_compact_collision_mass σ κ next X H hs d m a

theorem finiteFeatureScale_eq_fraction (d : ℕ) (hd : 0< d) :
    gramFiniteFeatureScale d=((d : ℝ)-1)/(d : ℝ) := by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  unfold gramFiniteFeatureScale
  field_simp [hd0]

theorem normalizedFreshUnitWeight_aspect (d m : ℕ) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4=gramFiniteFeatureScale d*γ/2 := by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  have hdesc : d.descFactorial 2=d*(d-1) := by
    simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,
      mul_one,Nat.sub_zero]
    rw [Nat.mul_comm]
  have hfull : (2 : ℝ)*((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)=
      gramFiniteFeatureScale d*γ := by
    rw [hdesc,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,←hcal]
    unfold gramFiniteFeatureScale
    field_simp [hd0]
  linarith

/-- The complete original collision signs and arbitrary joint lower-Code
weight survive normalization unchanged. No orientation sum has yet been
taken, so the honest factor is(a*gamma/2)^fresh. -/
theorem terminalUntouchedCompactMass_normalized
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) (d m : ℕ)
    (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (a : TerminalRetainedSourceRowCodes σ κ next X H→ TerminalRetainedSourceCircleCodes σ κ next X H→ℝ) :
    terminalUntouchedCompactMass σ κ next X H hs d m a*(d : ℝ)⁻¹^(2*edgeCountAt σ X.length)=
      terminalRetainedCompactMass σ κ next X H d m a*
        (d : ℝ)⁻¹^(2*terminalRetainedEdgeCount σ κ X H)*
        (gramFiniteFeatureScale d*γ/2)^Fintype.card {z : IntrinsicUnit X //z∉H} := by
  let F:=Fintype.card {z : IntrinsicUnit X //z∉H}
  rw [terminalUntouchedCompactMass_eq_retained,terminalRetainedEdgeCount_add_fresh σ κ X H]
  have he : 2*(terminalRetainedEdgeCount σ κ X H+2*F)=
      2*terminalRetainedEdgeCount σ κ X H+4*F:=by omega
  change terminalRetainedCompactMass σ κ next X H d m a*
    ((m : ℝ)*(d.descFactorial 2 : ℝ))^F*(d : ℝ)⁻¹^(2*(terminalRetainedEdgeCount σ κ X H+2*F))=_
  rw [he,pow_add]
  calc
    _=terminalRetainedCompactMass σ κ next X H d m a*
      (d : ℝ)⁻¹^(2*terminalRetainedEdgeCount σ κ X H)*
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)^F := by
        simp only [mul_pow]
        rw [pow_mul (d : ℝ)⁻¹ 4 F]
        ring
    _=_:=by rw [normalizedFreshUnitWeight_aspect d m hd hcal]

/-- Pure scalar bookkeeping on the FULL orientation alphabet. This is
not a claim that differently oriented States have the same lower Code
lists. That literal reindex belongs to the actual stream parser. -/
theorem normalizedFreshOrientation_sum_aspect (d m : ℕ) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑_ω : {z : IntrinsicUnit X //z∉H}→ Equiv.Perm (Fin 2),
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)^
        Fintype.card {z : IntrinsicUnit X //z∉H})=
      (gramFiniteFeatureScale d*γ)^Fintype.card {z : IntrinsicUnit X //z∉H} := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_perm,
    Fintype.card_fin,show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_pow,normalizedFreshUnitWeight_aspect d m hd hcal]
  congr 1
  ring
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
