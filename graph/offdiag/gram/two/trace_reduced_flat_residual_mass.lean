import graph.offdiag.gram.two.trace_flat_clean_numeric
import graph.multi.walk.clean.full_signed_family
import graph.offdiag.gram.finite.leading
import graph.offdiag.schur.source.clean_numeric_state
import graph.multi.walk.clean.marked
import graph.offdiag.gram.two.trace_flat_physical_matchings
import graph.offdiag.gram.two.trace_two_copy_option
import graph.offdiag.gram.two.trace_flat_distinct_clean_native
import graph.offdiag.gram.two.trace_flat_original_crossing_count

/-!
# Trace reduced flat residual mass

This module collects the following parts, each in its own section:

- `trace_flat_clean_gaussian_family`
- `trace_flat_clean_orientation_family`
- `trace_flat_palette_funding`
- `trace_reduced_flat_residual_mass`: INERT78, UNCOMPILED. Exact actual reduced two-copy numerical mass onto the flat F8/R=Empty original source family. Every row, proper pair, held mate, cyclic predicate, original A and normalization is 
-/

/-! ## `trace_flat_clean_gaussian_family` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {N d m : ℕ}

noncomputable def gaussianMass (X : State N) (d m : ℕ) : ℝ :=
  (Nat.card (Numeric X d m) : ℝ)*(d : ℝ)⁻¹^(2*((∑b : Fin 2,X.length b)+2))
noncomputable def residualMass (X : State N) (d m : ℕ) (a a' : SourceFactor) : ℝ :=
  if Held X a a' ∧ AllNoLeading sourceDegree X.length X.raw then gaussianMass X d m else 0
noncomputable def pointedMass (X : State N) (d m : ℕ) (a a' : SourceFactor) : ℝ :=
  (A X : ℝ)⁻¹*residualMass X d m a a'

/-- Both protected original edges are present in the exact dimension
power. There is no auxiliary sample/color family. -/
theorem gaussianMass_eq_original (X : State N) (e0 : ∀b,Fin (X.length b+1)) :
    gaussianMass X d m =
      (Nat.card (TwoTraceLeading.NumericLabels (rawSumChart X.length e0 X.raw) d m) : ℝ)*
        (d : ℝ)⁻¹^(2*((X.length 0+1)+(X.length 1+1))) := by
  have hc := Nat.card_congr (properNumericLabelsEquiv X.length e0 X.raw (d:=d) (m:=m))
  unfold gaussianMass Numeric
  rw [← hc,Fin.sum_univ_two]
  congr 2
  omega

private theorem fresh_card : Nat.card (Fresh d m) = m*d.descFactorial 2 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

private theorem unitWritten_totalLength (X : State N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    (∑b : Fin 2,(unitWritten X i π).length b) = (∑b : Fin 2,X.length b)+2 := by
  simp only [Fin.sum_univ_two]
  change ((unitEquiv i) (π,X)).val.length 0 + ((unitEquiv i) (π,X)).val.length 1 = _
  rw [unitEquiv_length,unitEquiv_length]
  generalize hs : X.source i = s
  generalize ht : X.target i = t
  fin_cases s <;> fin_cases t <;> simp <;> omega

/-- One actual unit costs m*d(d−1)/d^4. This equality includes d=0 and
empty palettes and is established before any cancellation or abs. -/
theorem unitEquiv_gaussianMass (X : State N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    gaussianMass (unitWritten X i π) d m = gaussianMass X d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m := by
  have hc : (Nat.card (Numeric (unitWritten X i π) d m) : ℝ) =
      (Nat.card (Numeric X d m) : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ) := by
    rw [Nat.card_congr (unitEquiv_numericProductEquiv X i π),Nat.card_prod,
      fresh_card,Nat.cast_mul,Nat.cast_mul]
    ring
  have hp : 2*((∑b : Fin 2,(unitWritten X i π).length b)+2) =
      2*((∑b : Fin 2,X.length b)+2)+4 := by
    rw [unitWritten_totalLength]
    omega
  unfold gaussianMass SchurSourcePhysical.SourceClean.orientedUnitMass
  rw [hc,hp,pow_add]
  ring

/-- A genuine upper numerical witness supplies the OPEN gate iff. If
its complete palette is empty, the FULL mass is zero instead. -/
theorem unitEquiv_residualMass (X : State N) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (a a' : SourceFactor) :
    residualMass (unitWritten X i π) d m a a' =
      residualMass X d m a a'*SchurSourcePhysical.SourceClean.orientedUnitMass d m := by
  let Y := unitWritten X i π
  have hm := unitEquiv_gaussianMass (d:=d) (m:=m) X i π
  change gaussianMass Y d m = gaussianMass X d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m at hm
  change (if Held Y a a' ∧ AllNoLeading sourceDegree Y.length Y.raw then gaussianMass Y d m else 0) =
    (if Held X a a' ∧ AllNoLeading sourceDegree X.length X.raw then gaussianMass X d m else 0)*_
  by_cases hnum : Nonempty (Numeric Y d m)
  · obtain ⟨lab⟩ := hnum
    have hg := and_congr (unitEquiv_held_iff X i π a a')
      (unitEquiv_allNoLeading_iff_of_numeric X i π lab)
    by_cases h : Held X a a' ∧ AllNoLeading sourceDegree X.length X.raw
    · rw [ite_eq_left (hg.mpr h),ite_eq_left h]
      exact hm
    · rw [ite_eq_right (fun hy => h (hg.mp hy)),ite_eq_right h,zero_mul]
  · let : IsEmpty (Numeric Y d m) := ⟨fun lab => hnum ⟨lab⟩⟩
    have hy : gaussianMass Y d m = 0 := by
      unfold gaussianMass
      rw [Nat.card_of_isEmpty]
      simp only [Nat.cast_zero,zero_mul]
    have hx : gaussianMass X d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m = 0 := hm.symm.trans hy
    by_cases h : Held X a a' ∧ AllNoLeading sourceDegree X.length X.raw
    · rw [ite_eq_left h]
      by_cases h' : Held Y a a' ∧ AllNoLeading sourceDegree Y.length Y.raw
      · rw [ite_eq_left h',hy,hx]
      · rw [ite_eq_right h',hx]
    · rw [ite_eq_right h,zero_mul]
      by_cases h' : Held Y a a' ∧ AllNoLeading sourceDegree Y.length Y.raw
      · rw [ite_eq_left h',hy]
      · rw [ite_eq_right h']

theorem orientedUnitMass_eq_featureScale (d m : ℕ) (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    SchurSourcePhysical.SourceClean.orientedUnitMass d m = gramFiniteFeatureScale d*γ/2 := by
  have hd0 : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
  have hdesc : d.descFactorial 2 = d*(d-1) := by
    simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,
      mul_one,Nat.sub_zero]
    rw [Nat.mul_comm]
  unfold SchurSourcePhysical.SourceClean.orientedUnitMass
  rw [hdesc,Nat.cast_mul,Nat.cast_sub (by omega : 1  ≤  d),Nat.cast_one,← hcal]
  unfold gramFiniteFeatureScale
  field_simp [hd0]

/-- Complete actual stream mass, with no multiplicative weight field
assumed in State and no properness asserted for empty palettes. -/
theorem relation_residualMass {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X)
    (a a' : SourceFactor) :
    residualMass X d m a a' = (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,(L i).length)*
      residualMass T d m a a' := by
  have hm := h.weight (fun Z => residualMass Z d m a a') (fun _ _ => SchurSourcePhysical.SourceClean.orientedUnitMass d m)
    (fun i π z => unitEquiv_residualMass z.val i π a a') (fun _ _ _ _ => rfl)
  rw [Finset.prod_pow_eq_pow_sum] at hm
  exact hm.trans (mul_comm _ _)

/-- The original reciprocal is kept as the EXACT terminal-plus-profile
counter. In particular it is never split into a product over units. -/
theorem cleanStream_pointedMass (X : State N) (a a' : SourceFactor) :
    pointedMass X d m a a' =
      ((A (cleanStreamEquiv X).1.val +
        4*(∑i : Fin N,if (cleanStreamEquiv X).1.val.source i  ≠ 
          (cleanStreamEquiv X).1.val.target i then ((cleanStreamEquiv X).2 i).length else 0) : ℕ) : ℝ)⁻¹ *
      (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,((cleanStreamEquiv X).2 i).length) *
      residualMass (cleanStreamEquiv X).1.val d m a a' := by
  have hm := relation_residualMass (d:=d) (m:=m)
    ((cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X) a a'
  change residualMass X d m a a' =
    (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,((cleanStreamEquiv X).2 i).length)*
      residualMass (cleanStreamEquiv X).1.val d m a a' at hm
  unfold pointedMass
  rw [cleanStream_A,hm]
  ring

noncomputable def pointedRawResidualMass (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (d m : ℕ) (a a' : SourceFactor) : ℝ :=
  if P.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots l) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩ ∧ AllNoLeading sourceDegree l P then
    (MultiWalkSource.twoTraceCrossingCount Prod.fst l P : ℝ)⁻¹ *
      (Nat.card (ProperNumericLabels l P d m) : ℝ)*(d : ℝ)⁻¹^(2*((∑b : Fin 2,l b)+2))
  else 0

private theorem fixedLength_pointedMass (l : Fin 2  →  ℕ)
    (Z : {X : State N // X.length = l}) (a a' : SourceFactor) :
    pointedRawResidualMass l (fixedLengthRaw l Z) d m a a' = pointedMass Z.val d m a a' := by
  rcases Z with ⟨⟨k,P,E,hr⟩,hk⟩
  cases hk
  change pointedRawResidualMass k P d m a a' =
    pointedMass ({length:=k,raw:=P,labels:=E,rows:=hr} : State N) d m a a'
  unfold pointedRawResidualMass pointedMass residualMass Held A gaussianMass Numeric
  split_ifs <;> ring

noncomputable def profilePointedWeight (c : StreamCode N) (d m : ℕ)
    (a a' : SourceFactor) : ℝ :=
  ((A c.1.val + 4*(∑i : Fin N,if c.1.val.source i  ≠  c.1.val.target i
    then (c.2 i).length else 0) : ℕ) : ℝ)⁻¹ *
    (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.2 i).length)*residualMass c.1.val d m a a'

private theorem decoded_pointedMass (l : Fin 2  →  ℕ)
    (c : {c : StreamCode N // cleanStreamProfile c = l}) (a a' : SourceFactor) :
    pointedRawResidualMass l (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c))
      d m a a' = profilePointedWeight c.val d m a a' := by
  let Z := (cleanStreamEquiv_fixedLength l).symm c
  have hm := cleanStream_pointedMass (d:=d) (m:=m) Z.val a a'
  have he : cleanStreamEquiv Z.val = c.val :=
    congrArg Subtype.val ((cleanStreamEquiv_fixedLength l).apply_symm_apply c)
  rw [he] at hm
  exact (fixedLength_pointedMass l Z a a').trans hm


noncomputable local instance gaussianFamily78RawFintype (l : Fin 2  →  ℕ) :
    Fintype (NativeRaw l) := Fintype.ofFinite _
noncomputable local instance gaussianFamily78ProfileFintype (N : ℕ) (l : Fin 2  →  ℕ) :
    Fintype {c : StreamCode N // cleanStreamProfile c = l} := Fintype.ofFinite _

/-- The SAME finite original raw count slice and full ALL-label family.
No extra orientation factor is supplied by the palette identity. -/
theorem normalized_sum_profilePointedWeight (l : Fin 2  →  ℕ) (d m : ℕ)
    (a a' : SourceFactor) :
    (∑c : {c : StreamCode N // cleanStreamProfile c = l},profilePointedWeight c.val d m a a') /
        ((2^N*N.factorial : ℕ) : ℝ) =
      ∑P : NativeRaw l,if NoSingletonRows sourceDegree sourceAttachment l P ∧
        cleanRunCount sourceDegree sourceAttachment l P = N
        then pointedRawResidualMass l P d m a a' else 0 := by
  calc
    _ = (∑c : {c : StreamCode N // cleanStreamProfile c = l},
        pointedRawResidualMass l (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)) d m a a') /
        ((2^N*N.factorial : ℕ) : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      exact (decoded_pointedMass l c a a').symm
    _ = _ := normalized_sum_fixedLengthRaw_cleanStreams
      (r:=sourceDegree) (α:=sourceAttachment) l (fun P => pointedRawResidualMass l P d m a a')

/-- Complete ORIGINAL nonsingleton-row raw family, before any absolute
value. ALL oriented labels occur once with their unique 2^N*N! divisor.
The reciprocal counter remains profile-dependent on the right. -/
theorem sum_raw_pointedResidual_eq_complete_cleanStreams
    (l : Fin 2  →  ℕ) (d m : ℕ) (a a' : SourceFactor) :
    (∑P : NativeRaw l,if NoSingletonRows sourceDegree sourceAttachment l P
      then pointedRawResidualMass l P d m a a' else 0) =
    ∑n : Fin ((∑b : Fin 2,l b)+1),
      (∑c : {c : StreamCode n.val // cleanStreamProfile c = l},
        profilePointedWeight c.val d m a a') / ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  rw [sum_raw_rows_eq_complete_cleanStreams (r:=sourceDegree) (α:=sourceAttachment) l]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact decoded_pointedMass l c a a'
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_flat_clean_orientation_family` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource.RawCleanUnitState
variable {N d m : ℕ}
abbrev GapCode (N : ℕ) := MarkedCleanGapCode sourceDegree sourceAttachment N
abbrev Skeleton (N : ℕ) := MarkedGapSkeleton sourceDegree sourceAttachment N
abbrev ZeroGapCode (N : ℕ) :=
  {g : GapCode N // markedSkeletonHitProfile (eraseMarkedGapCode g) = 0}
abbrev ProfileZeroSkeleton (N : ℕ) (l : Fin 2  →  ℕ) :=
  {s : {s : Skeleton N // markedGapSkeletonProfile s = l} // markedSkeletonHitProfile s.val = 0}

noncomputable def codeZeroGapEquiv : StreamCode N ≃ ZeroGapCode N where
  toFun c := ⟨(c.1,fun i => ((c.2 i).reverse,[])),by funext i; rfl⟩
  invFun c := (c.val.1,fun i => (c.val.2 i).1.reverse)
  left_inv c := by
    change (c.1,fun i => ((c.2 i).reverse).reverse) = c
    apply Prod.ext
    · rfl
    · funext i
      exact List.reverse_reverse _
  right_inv c := by
    apply Subtype.ext
    change (c.val.1,fun i => (((c.val.2 i).1.reverse).reverse,[])) = c.val
    apply Prod.ext
    · rfl
    · funext i
      apply Prod.ext
      · exact List.reverse_reverse _
      · have hi := congrFun c.property i
        have hz : (c.val.2 i).2.length = 0 := by
          simpa only [markedSkeletonHitProfile,eraseMarkedGapCode,literalGapShape,
            List.length_map,Pi.zero_apply] using hi
        exact (List.length_eq_zero_iff.mp hz).symm

theorem codeZeroGapEquiv_profile (c : StreamCode N) :
    markedGapProfile (codeZeroGapEquiv c).val = cleanStreamProfile c := by
  funext b
  change markedGapProfile (c.1,fun i => ((c.2 i).reverse,[])) b = cleanStreamProfile c b
  unfold markedGapProfile cleanStreamProfile
  apply congrArg (fun n : ℕ => c.1.val.length b+n)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : c.1.val.source i = b <;> by_cases ht : c.1.val.target i = b
  all_goals simp only [MarkedWordGaps.unmarkedLength,List.map_nil,List.sum_nil,List.length_nil,
    List.length_reverse,Nat.zero_add,Nat.add_zero,hs,ht,ite_true,ite_false]

private def zeroGapProfileRegroup (l : Fin 2  →  ℕ) :
    {g : ZeroGapCode N // markedGapProfile g.val = l} ≃
      {g : {g : GapCode N // markedGapProfile g = l} //
        markedSkeletonHitProfile (eraseMarkedGapCode g.val) = 0} where
  toFun g := ⟨⟨g.val.val,g.property⟩,g.val.property⟩
  invFun g := ⟨⟨g.val.val,g.property⟩,g.val.property⟩
  left_inv _g := rfl
  right_inv _g := rfl

private noncomputable def codeZeroGapEquiv_fixedProfile (l : Fin 2  →  ℕ) :
    {c : StreamCode N // cleanStreamProfile c = l} ≃
      {g : {g : GapCode N // markedGapProfile g = l} //
        markedSkeletonHitProfile (eraseMarkedGapCode g.val) = 0} :=
  ((codeZeroGapEquiv (N:=N)).subtypeEquiv (fun c => by rw [codeZeroGapEquiv_profile])).trans
    (zeroGapProfileRegroup l)

private def zeroSkeletonOrientationsRegroup (l : Fin 2  →  ℕ) :
    {z : (Σs : {s : Skeleton N // markedGapSkeletonProfile s = l},SkeletonOrientations s.val) //
      markedSkeletonHitProfile z.1.val = 0} ≃
      Σs : ProfileZeroSkeleton N l,SkeletonOrientations s.val.val where
  toFun z := ⟨⟨z.val.1,z.property⟩,z.val.2⟩
  invFun z := ⟨⟨z.1.val,z.2⟩,z.1.property⟩
  left_inv _z := rfl
  right_inv _z := rfl

/-- Exact complete fixed-profile fiber. It keeps the actual counter's
strand lengths in its skeleton rather than assuming they can be erased. -/
noncomputable def profileOrientationEquiv (l : Fin 2  →  ℕ) :
    {c : StreamCode N // cleanStreamProfile c = l} ≃
      Σs : ProfileZeroSkeleton N l,SkeletonOrientations s.val.val :=
  (codeZeroGapEquiv_fixedProfile l).trans
    (((markedGapSkeletonEquiv_fixedProfile (r:=sourceDegree) (α:=sourceAttachment) (N:=N) l).subtypeEquiv
      (fun g => by
        have he := (markedGapSkeletonEquiv_fixedProfile (r:=sourceDegree)
          (α:=sourceAttachment) (N:=N) l).symm_apply_apply g
        have her := markedGapSkeletonEquiv_fixedProfile_symm_erase l
          ((markedGapSkeletonEquiv_fixedProfile l g).1)
          ((markedGapSkeletonEquiv_fixedProfile l g).2)
        rw [he] at her
        exact (congrArg (fun f : Fin N  →  ℕ => f = 0)
          (congrArg markedSkeletonHitProfile her)).to_iff)).trans
      (zeroSkeletonOrientationsRegroup l))

/-- Its inverse is literal: the current word is the reverse of every
unmarked orientation tuple, and the terminal is unchanged. -/
theorem profileOrientationEquiv_symm_terminal (l : Fin 2  →  ℕ)
    (s : ProfileZeroSkeleton N l) (v : SkeletonOrientations s.val.val) :
    ((profileOrientationEquiv l).symm ⟨s,v⟩).val.1 = s.val.val.1 := rfl

theorem profileOrientationEquiv_symm_length (l : Fin 2  →  ℕ)
    (s : ProfileZeroSkeleton N l) (v : SkeletonOrientations s.val.val) (i : Fin N) :
    (((profileOrientationEquiv l).symm ⟨s,v⟩).val.2 i).length = (s.val.val.2 i).1 := by
  change ((v i).val.1.reverse).length = _
  rw [List.length_reverse]
  exact (v i).property.1

private theorem zeroSkeleton_trailing (l : Fin 2  →  ℕ) (s : ProfileZeroSkeleton N l) (i : Fin N) :
    (s.val.val.2 i).2 = [] := by
  have hi := congrFun s.property i
  change (s.val.val.2 i).2.length = 0 at hi
  exact List.length_eq_zero_iff.mp hi

noncomputable def skeletonCrossUnits (s : Skeleton N) : ℕ :=
  ∑i : Fin N,if s.1.val.source i  ≠  s.1.val.target i then (s.2 i).1 else 0
noncomputable def skeletonPointedKernel (s : Skeleton N) (d m : ℕ) (a a' : SourceFactor) : ℝ :=
  ((A s.1.val + 4*skeletonCrossUnits s : ℕ) : ℝ)⁻¹ * residualMass s.1.val d m a a'

private theorem profileOrientation_weight (l : Fin 2  →  ℕ)
    (s : ProfileZeroSkeleton N l) (v : SkeletonOrientations s.val.val) (a a' : SourceFactor) :
    profilePointedWeight ((profileOrientationEquiv l).symm ⟨s,v⟩).val d m a a' =
      skeletonPointedKernel s.val.val d m a a' *
        (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount s.val.val := by
  have ht := profileOrientationEquiv_symm_terminal l s v
  have hf : (∑i : Fin N,(((profileOrientationEquiv l).symm ⟨s,v⟩).val.2 i).length) =
      markedSkeletonFreshCount s.val.val := by
    unfold markedSkeletonFreshCount
    apply Finset.sum_congr rfl
    intro i _
    rw [profileOrientationEquiv_symm_length,zeroSkeleton_trailing]
    simp only [List.sum_nil,Nat.add_zero]
  have hc : (∑i : Fin N,if ((profileOrientationEquiv l).symm ⟨s,v⟩).val.1.val.source i  ≠ 
      ((profileOrientationEquiv l).symm ⟨s,v⟩).val.1.val.target i then
        (((profileOrientationEquiv l).symm ⟨s,v⟩).val.2 i).length else 0) =
      skeletonCrossUnits s.val.val := by
    rw [ht]
    unfold skeletonCrossUnits
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : s.val.val.1.val.source i  ≠  s.val.val.1.val.target i
    · simp only [profileOrientationEquiv_symm_length]
    · simp only [h,ite_false]
  unfold profilePointedWeight skeletonPointedKernel
  rw [hf,hc,ht]
  ring

noncomputable local instance orientation78ProfileCodeFintype (l : Fin 2  →  ℕ) :
    Fintype {c : StreamCode N // cleanStreamProfile c = l} := Fintype.ofFinite _
noncomputable local instance orientation78ProfileSkeletonFintype (l : Fin 2  →  ℕ) :
    Fintype {s : Skeleton N // markedGapSkeletonProfile s = l} := Fintype.ofFinite _

/-- The true whole orientation family produces W=2*g, preserving its
EXACT reciprocal A_T+4cross and all original coefficient signs. -/
theorem sum_profilePointedWeight_eq_oriented_skeleton (l : Fin 2  →  ℕ) (a a' : SourceFactor) :
    (∑c : {c : StreamCode N // cleanStreamProfile c = l},profilePointedWeight c.val d m a a') =
    ∑s : ProfileZeroSkeleton N l,skeletonPointedKernel s.val.val d m a a' *
      (2*SchurSourcePhysical.SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount s.val.val := by
  calc
    _ = ∑z : (Σs : ProfileZeroSkeleton N l,SkeletonOrientations s.val.val),
        profilePointedWeight ((profileOrientationEquiv l).symm z).val d m a a' := by
      simpa only [Equiv.symm_apply_apply] using
        (profileOrientationEquiv l).sum_comp
          (fun z => profilePointedWeight ((profileOrientationEquiv l).symm z).val d m a a')
    _ = ∑s : ProfileZeroSkeleton N l,∑v : SkeletonOrientations s.val.val,
        skeletonPointedKernel s.val.val d m a a' *
          (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount s.val.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro v _
      exact profileOrientation_weight l s v a a'
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have hh : markedSkeletonHitCount s.val.val = 0 := by
        unfold markedSkeletonHitCount
        rw [s.property]
        simp
      rw [Finset.sum_const,Finset.card_univ,skeletonOrientations_card,hh,
        Nat.zero_add,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_flat_palette_funding` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof

noncomputable def nativePaletteRowCount (l : Fin 2  →  ℕ) (P : NativeRaw l) : ℕ :=
  Nat.card (Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P))
noncomputable def nativePaletteCircleCount (l : Fin 2  →  ℕ) (P : NativeRaw l) : ℕ :=
  Nat.card (Quotient (fullCircleSetoid l P))

theorem properNumericLabels_card_le_generated_powers
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (d m : ℕ) :
    Nat.card (ProperNumericLabels l P d m)  ≤ 
      m^nativePaletteRowCount l P*d^nativePaletteCircleCount l P := by
  have hc:=Nat.card_le_card_of_injective
    (Subtype.val : ProperNumericLabels l P d m  →  NumericLabels l P d m)
    Subtype.val_injective
  simpa only [NumericLabels,Nat.card_prod,Nat.card_fun,Nat.card_fin,
    nativePaletteRowCount,nativePaletteCircleCount] using hc

/-- Literal scalar dimension ledger for a two-trace generated palette.
All exponents here belong to actual generated class counts. -/
theorem twoTrace_classPalette_normalizer_eq
    {d m : ℕ} (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (E R C : ℕ) :
    (2*(d : ℝ)⁻¹^2)^2*
      ((m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E))=
    4*(γ/2)^R*(d : ℝ)^(-2-(2*(E : ℤ)+2-(2*(R : ℤ)+(C : ℤ)))) := by
  have hd0 : (d : ℝ)  ≠  0:=by exact_mod_cast hd.ne'
  have hm : (m : ℝ)=(γ/2)*(d : ℝ)^2 := by
    calc
      _=((m : ℝ)/(d : ℝ)^2)*(d : ℝ)^2 :=
        (div_mul_cancel₀ _ (pow_ne_zero 2 hd0)).symm
      _=_ := by congr 1;linarith [hcal]
  calc
    _=4*(γ/2)^R*((d : ℝ)^(2*R+C)*(d : ℝ)⁻¹^(2*E+4)) := by
      rw [hm]
      simp only [mul_pow,pow_add,pow_mul]
      ring
    _=4*(γ/2)^R*((d : ℝ)^(((2*R+C : ℕ) : ℤ))*
        (d : ℝ)^(-((2*E+4 : ℕ) : ℤ))) := by
      simp only [zpow_neg,zpow_natCast,inv_pow]
    _=4*(γ/2)^R*(d : ℝ)^
        ((((2*R+C : ℕ) : ℤ))+(-((2*E+4 : ℕ) : ℤ))) := by
      rw [zpow_add₀ hd0]
    _=_ := by
      congr 2
      push_cast
      ring

/-- Gaussian mass of the whole SAME proper palette pays its own native
deficit. This includes the exterior normalized covariance factor. -/
theorem native_proper_palette_covariance_mass_le
    (l : Fin 2  →  ℕ) (P : NativeRaw l) {d m : ℕ} (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 0  ≤  γ) (hγ1 : γ  ≤  2) :
    (2*(d : ℝ)⁻¹^2)^2*
      ((Nat.card (ProperNumericLabels l P d m) : ℝ)*
        (d : ℝ)⁻¹^(2*((∑b : Fin 2,l b)+2)))  ≤ 
      4*(d : ℝ)^(-2-nativeDimensionDeficit l P) := by
  have hc : (Nat.card (ProperNumericLabels l P d m) : ℝ)  ≤ 
      (m : ℝ)^nativePaletteRowCount l P*(d : ℝ)^nativePaletteCircleCount l P := by
    exact_mod_cast properNumericLabels_card_le_generated_powers l P d m
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hd
  have he : 2*((((∑b : Fin 2,l b)+2 : ℕ)) : ℤ)+2-
      (2*(nativePaletteRowCount l P : ℤ)+(nativePaletteCircleCount l P : ℤ))=
      nativeDimensionDeficit l P := by
    unfold nativeDimensionDeficit nativePaletteRowCount nativePaletteCircleCount
    rw [Fin.sum_univ_two]
    push_cast
    ring
  calc
    _  ≤  (2*(d : ℝ)⁻¹^2)^2*
        ((m : ℝ)^nativePaletteRowCount l P*(d : ℝ)^nativePaletteCircleCount l P*
          (d : ℝ)⁻¹^(2*((∑b : Fin 2,l b)+2))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _=4*(γ/2)^nativePaletteRowCount l P*(d : ℝ)^(-2-nativeDimensionDeficit l P) := by
      rw [twoTrace_classPalette_normalizer_eq hd hcal,he]
    _  ≤  4*1*(d : ℝ)^(-2-nativeDimensionDeficit l P) := by
      have hp : (γ/2)^nativePaletteRowCount l P  ≤  (1 : ℝ) :=
        pow_le_one₀ (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ)  ≤  4)) (le_of_lt (zpow_pos hdR _))
    _=_ := by rw [mul_one]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_reduced_flat_residual_mass` -/

section

/-! INERT78, UNCOMPILED. Exact actual reduced two-copy numerical mass
onto the flat F8/R=Empty original source family. Every row, proper pair,
held mate, cyclic predicate, original A and normalization is transported
through computed charts. No numerical source injectivity or extra domain
certificate is assumed. No exterior4*d^-4 factor is included. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin
open InitialWrapHermite OriginalEstimatesProof
variable {d m : ℕ}

def reducedPairLengths (k r : ℕ) : Fin 2 → ℕ := Fin.cases k (fun _=>r)
@[simp] theorem reducedPairLengths_zero (k r : ℕ) : reducedPairLengths k r 0=k := rfl
@[simp] theorem reducedPairLengths_one (k r : ℕ) : reducedPairLengths k r 1=r := rfl
private def heldEdges (k r : ℕ) (b : Fin 2) : Fin (reducedPairLengths k r b+1) :=
  Fin.last (reducedPairLengths k r b)
private def flatHeldSlot (k r : ℕ) (b : Fin 2) (u : Fin 4) :
    FlatTwoPath.NativeSlots (reducedPairLengths k r) := ⟨.inl (b,u),(0 : Fin 1)⟩

private theorem originalHeldSlot0 (k r : ℕ) (u : Fin 4) :
    FlatTwoPath.originalSlots (reducedPairLengths k r) (heldEdges k r) (flatHeldSlot k r 0 u)=
      .inl ⟨(Fin.last k,u),0⟩ := by
  have hs : FlatTwoPath.slotChart (reducedPairLengths k r) (heldEdges k r) (flatHeldSlot k r 0 u)=
      (⟨⟨0,(Fin.last k,u)⟩,0⟩ : FlatTwoPath.ActualSlots (reducedPairLengths k r)) := by
    refine Sigma.ext (FlatTwoPath.factorChart_protected (reducedPairLengths k r) (heldEdges k r) 0 u) ?_
    exact heq_of_eq (Subsingleton.elim _ _)
  change FlatTwoPath.sumSlotChart (reducedPairLengths k r)
    (FlatTwoPath.slotChart (reducedPairLengths k r) (heldEdges k r) (flatHeldSlot k r 0 u))=_
  rw [hs]
  rfl

private theorem originalHeldSlot1 (k r : ℕ) (v : Fin 4) :
    FlatTwoPath.originalSlots (reducedPairLengths k r) (heldEdges k r) (flatHeldSlot k r 1 v)=
      .inr ⟨(Fin.last r,v),0⟩ := by
  have hs : FlatTwoPath.slotChart (reducedPairLengths k r) (heldEdges k r) (flatHeldSlot k r 1 v)=
      (⟨⟨1,(Fin.last r,v)⟩,0⟩ : FlatTwoPath.ActualSlots (reducedPairLengths k r)) := by
    refine Sigma.ext (FlatTwoPath.factorChart_protected (reducedPairLengths k r) (heldEdges k r) 1 v) ?_
    exact heq_of_eq (Subsingleton.elim _ _)
  change FlatTwoPath.sumSlotChart (reducedPairLengths k r)
    (FlatTwoPath.slotChart (reducedPairLengths k r) (heldEdges k r) (flatHeldSlot k r 1 v))=_
  rw [hs]
  rfl

private theorem flatHeld_iff_original (k r : ℕ) (u v : Fin 4)
    (P : FlatTwoPath.NativeRaw (reducedPairLengths k r)) :
    P.val (flatHeldSlot k r 0 u)=flatHeldSlot k r 1 v  ↔ 
      (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P).val
        (.inl ⟨(Fin.last k,u),0⟩)=.inr ⟨(Fin.last r,v),0⟩ := by
  let E:=FlatTwoPath.originalSlots (reducedPairLengths k r) (heldEdges k r)
  have hm:=FlatTwoPath.originalSlots_mate (reducedPairLengths k r) (heldEdges k r) P (flatHeldSlot k r 0 u)
  rw [originalHeldSlot0] at hm
  constructor
  · intro h
    exact hm.trans ((congrArg E h).trans (originalHeldSlot1 k r v))
  · intro h
    apply E.injective
    exact hm.symm.trans (h.trans (originalHeldSlot1 k r v).symm)

private theorem actualRowsReduced_iff_flatRows (k r : ℕ)
    (P : FlatTwoPath.NativeRaw (reducedPairLengths k r)) :
    (copyReducedRows0 (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P) ∧
      copyReducedRows1 (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P))  ↔ 
    MultiWalkSource.NoSingletonRows FlatTwoPath.sourceDegree FlatTwoPath.sourceAttachment (reducedPairLengths k r) P := by
  rw [FlatTwoPath.noSingletonRows_iff_original_rows (reducedPairLengths k r) (heldEdges k r) P]
  constructor
  · rintro ⟨h0,h1⟩ a
    have hn : ¬OriginalPhysicalSingleton
        (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P) a := by
      cases a with
      | inl a=>exact h0 a
      | inr a=>exact h1 a
    by_contra he
    apply hn
    intro b hb
    by_contra hba
    exact he ⟨b,hba,hb⟩
  · intro h
    constructor
    · intro a ha
      obtain ⟨b,hba,hrel⟩:=h (.inl a)
      exact hba (ha b hrel)
    · intro a ha
      obtain ⟨b,hba,hrel⟩:=h (.inr a)
      exact hba (ha b hrel)

private theorem actualCyclicNoLeading_iff_flat (k r : ℕ) (u v : Fin 4)
    (P : FlatTwoPath.NativeRaw (reducedPairLengths k r))
    (hm : P.val (flatHeldSlot k r 0 u)=flatHeldSlot k r 1 v) :
    (CyclicNoLeading (Nat.zero_lt_succ k)
        (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P) ∧
      CyclicNoLeading (Nat.zero_lt_succ r)
        (rawSwap (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P)))  ↔ 
    MultiWalkSource.AllNoLeading FlatTwoPath.sourceDegree (reducedPairLengths k r) P := by
  let Q:=FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P
  have ha : Q.val (.inl ⟨(Fin.last k,u),0⟩)=.inr ⟨(Fin.last r,v),0⟩ :=
    (flatHeld_iff_original k r u v P).mp hm
  have h0 : Crossing Q (.inl ⟨(Fin.last k,u),0⟩) := by
    change copy (Q.val (.inl ⟨(Fin.last k,u),0⟩)) ≠ (0 : Fin 2)
    rw [ha]
    change (1 : Fin 2) ≠ 0
    decide
  have hback : Q.val (.inr ⟨(Fin.last r,v),0⟩)=.inl ⟨(Fin.last k,u),0⟩ := by
    rw [←ha,Q.property.1]
  have h1 : Crossing (rawSwap Q) (.inl ⟨(Fin.last r,v),0⟩) := by
    change copy ((rawSwap Q).val (.inl ⟨(Fin.last r,v),0⟩)) ≠ (0 : Fin 2)
    rw [rawSwap_apply,Sum.swap_inl,hback]
    change (1 : Fin 2) ≠ 0
    decide
  have hW0:=FlatTwoPath.cyclicNoLeading_iff_nativeWalk (reducedPairLengths k r) (heldEdges k r)
    (0 : Fin 2) P u h0
  have hW1:=FlatTwoPath.cyclicNoLeading_iff_nativeWalk (reducedPairLengths k r) (heldEdges k r)
    (1 : Fin 2) P v h1
  change CyclicNoLeading (Nat.zero_lt_succ k) Q  ↔ 
    MultiWalkSource.NoLeadingWalk FlatTwoPath.sourceDegree (reducedPairLengths k r) P (0 : Fin 2) at hW0
  change CyclicNoLeading (Nat.zero_lt_succ r) (rawSwap Q)  ↔ 
    MultiWalkSource.NoLeadingWalk FlatTwoPath.sourceDegree (reducedPairLengths k r) P (1 : Fin 2) at hW1
  constructor
  · rintro ⟨hn0,hn1⟩ b
    fin_cases b
    · exact hW0.mp hn0
    · exact hW1.mp hn1
  · intro hn
    exact ⟨hW0.mpr (hn 0),hW1.mpr (hn 1)⟩

private def FlatReducedGate (k r : ℕ) (u v : Fin 4)
    (P : FlatTwoPath.NativeRaw (reducedPairLengths k r)) : Prop :=
  MultiWalkSource.NoSingletonRows FlatTwoPath.sourceDegree FlatTwoPath.sourceAttachment (reducedPairLengths k r) P ∧
    P.val (flatHeldSlot k r 0 u)=flatHeldSlot k r 1 v ∧
      MultiWalkSource.AllNoLeading FlatTwoPath.sourceDegree (reducedPairLengths k r) P

private theorem actualReducedGate_iff (k r : ℕ) (u v : Fin 4)
    (P : FlatTwoPath.NativeRaw (reducedPairLengths k r)) :
    ((FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P).val
        (.inl ⟨(Fin.last k,u),0⟩)=.inr ⟨(Fin.last r,v),0⟩ ∧
      CyclicNoLeading (Nat.zero_lt_succ k)
        (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P) ∧
      CyclicNoLeading (Nat.zero_lt_succ r)
        (rawSwap (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P))) ∧
      copyReducedRows0 (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P) ∧
      copyReducedRows1 (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) P)  ↔ 
    FlatReducedGate k r u v P := by
  constructor
  · rintro ⟨⟨ha,hn0,hn1⟩,hr0,hr1⟩
    have hm:=(flatHeld_iff_original k r u v P).mpr ha
    exact ⟨(actualRowsReduced_iff_flatRows k r P).mp ⟨hr0,hr1⟩,hm,
      (actualCyclicNoLeading_iff_flat k r u v P hm).mp ⟨hn0,hn1⟩⟩
  · rintro ⟨hr,hm,hn⟩
    have hrows:=(actualRowsReduced_iff_flatRows k r P).mpr hr
    have hnl:=(actualCyclicNoLeading_iff_flat k r u v P hm).mpr hn
    exact ⟨⟨(flatHeld_iff_original k r u v P).mp hm,hnl.1,hnl.2⟩,hrows.1,hrows.2⟩

private abbrev FlatNumericWord (k r d m : ℕ) :=
  ΣP : FlatTwoPath.NativeRaw (reducedPairLengths k r),FlatTwoPath.ProperNumericLabels (reducedPairLengths k r) P d m

private noncomputable def flatActualWordEquiv (k r : ℕ) :
    FlatNumericWord k r d m≃ActualNumericWord (k+1) (r+1) d m :=
  Equiv.sigmaCongr (FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r))
    (fun P=>(FlatTwoPath.properNumericLabelsEquiv (reducedPairLengths k r) (heldEdges k r) P).symm)

private def actualReducedFlatten (k r : ℕ) (u v : Fin 4) :
    {W : ActualNumericWord (k+1) (r+1) d m //
      (W.1.val (.inl ⟨(Fin.last k,u),0⟩)=.inr ⟨(Fin.last r,v),0⟩ ∧
        CyclicNoLeading (Nat.zero_lt_succ k) W.1 ∧
        CyclicNoLeading (Nat.zero_lt_succ r) (rawSwap W.1)) ∧
      copyReducedRows0 W.1 ∧copyReducedRows1 W.1}≃ReducedAnchoredNumericWord k r d m u v where
  toFun X:=⟨⟨X.val,X.property.1⟩,X.property.2⟩
  invFun X:=⟨X.val.val,X.val.property,X.property⟩
  left_inv X:=by apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;apply Subtype.ext;rfl

/-- Full actual reduced numerical family onto the true flat native raw
family and its COMPLETE coupled proper palettes. -/
noncomputable def nativeReducedNumericEquiv (k r : ℕ) (u v : Fin 4) :
    {Z : FlatNumericWord k r d m //FlatReducedGate k r u v Z.1}≃
      ReducedAnchoredNumericWord k r d m u v :=
  ((flatActualWordEquiv k r).subtypeEquiv
    (fun Z=>(actualReducedGate_iff k r u v Z.1).symm)).trans (actualReducedFlatten k r u v)

theorem nativeReducedNumericEquiv_raw (k r : ℕ) (u v : Fin 4)
    (Z : {Z : FlatNumericWord k r d m //FlatReducedGate k r u v Z.1}) :
    (nativeReducedNumericEquiv k r u v Z).val.val.1=
      FlatTwoPath.rawSumChart (reducedPairLengths k r) (heldEdges k r) Z.val.1 := rfl

theorem nativeReducedNumericEquiv_count (k r : ℕ) (u v : Fin 4)
    (Z : {Z : FlatNumericWord k r d m //FlatReducedGate k r u v Z.1}) :
    finalWordCount (nativeReducedNumericEquiv k r u v Z)=
      MultiWalkSource.twoTraceCrossingCount Prod.fst (reducedPairLengths k r) Z.val.1 := by
  change leftCrossingCount (nativeReducedNumericEquiv k r u v Z).val.val.1=_
  rw [nativeReducedNumericEquiv_raw]
  exact FlatTwoPath.actualA_rawSumChart (reducedPairLengths k r) (heldEdges k r) Z.val.1

noncomputable local instance bridgeFlatRawEnumeration (k r : ℕ) :
    Fintype (FlatTwoPath.NativeRaw (reducedPairLengths k r)) := Fintype.ofFinite _
noncomputable local instance bridgeProperNumericEnumeration (k r : ℕ)
    (P : FlatTwoPath.NativeRaw (reducedPairLengths k r)) :
    Fintype (FlatTwoPath.ProperNumericLabels (reducedPairLengths k r) P d m) := Fintype.ofFinite _
noncomputable local instance bridgeActualReducedEnumeration (k r : ℕ) (u v : Fin 4) :
    Fintype (ReducedAnchoredNumericWord k r d m u v) := Fintype.ofFinite _

private theorem bridge_sum_ite_subtype {A : Type*} [Fintype A] (p : A → Prop)
    [DecidablePred p] (f : A → ℝ) :
    (∑a : A,if p a then f a else 0)=∑a : {a //p a},f a.val := by
  calc
    _=∑a∈Finset.univ.filter p,f a:=(Finset.sum_filter (s:=Finset.univ) p f).symm
    _=_:=Finset.sum_subtype _ (fun a=>by simp) f

/-- EXACT proper numerical fiber/cardinality bridge. All actual
NoSingletonRows, held source mates, AllNoLeading, A and FULL E=k+r+2
normalization remain. This is valid at d=0 and m=0; nothing is divided
out or assumed independent. -/
theorem reducedTwoCopyGaussianMass_eq_flat_raw_residual (k r : ℕ) (u v : Fin 4) :
    reducedTwoCopyGaussianMass (d:=d) (m:=m) k r u v (fun A=>(A : ℝ)⁻¹)=
      ∑P : FlatTwoPath.NativeRaw (reducedPairLengths k r),
        if MultiWalkSource.NoSingletonRows FlatTwoPath.sourceDegree FlatTwoPath.sourceAttachment
          (reducedPairLengths k r) P then
          FlatTwoPath.CleanNumeric.pointedRawResidualMass (reducedPairLengths k r) P d m (0,u) (1,v) else 0 := by
  have he:=(nativeReducedNumericEquiv (d:=d) (m:=m) k r u v).sum_comp
    (fun W=>(finalWordCount W : ℝ)⁻¹)
  have ht :
      (∑Z : {Z : FlatNumericWord k r d m //FlatReducedGate k r u v Z.1},
        (finalWordCount (nativeReducedNumericEquiv k r u v Z) : ℝ)⁻¹)=
      ∑Z : FlatNumericWord k r d m,if FlatReducedGate k r u v Z.1 then
        (MultiWalkSource.twoTraceCrossingCount Prod.fst (reducedPairLengths k r) Z.1 : ℝ)⁻¹ else 0 := by
    rw [bridge_sum_ite_subtype]
    apply Finset.sum_congr rfl
    intro Z _
    rw [nativeReducedNumericEquiv_count]
  unfold reducedTwoCopyGaussianMass
  rw [←he,ht,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  have hnorm : twoCopyGaussianNormalizer k r d=
      (d : ℝ)⁻¹^(2*((∑b : Fin 2,reducedPairLengths k r b)+2)) := by
    rw [Fin.sum_univ_two]
    rfl
  dsimp only
  have hmass : FlatTwoPath.CleanNumeric.pointedRawResidualMass
      (reducedPairLengths k r) P d m (0,u) (1,v)=
      if P.val (flatHeldSlot k r 0 u)=flatHeldSlot k r 1 v ∧
          MultiWalkSource.AllNoLeading FlatTwoPath.sourceDegree (reducedPairLengths k r) P then
        (MultiWalkSource.twoTraceCrossingCount Prod.fst (reducedPairLengths k r) P : ℝ)⁻¹*
          (Nat.card (FlatTwoPath.ProperNumericLabels (reducedPairLengths k r) P d m) : ℝ)*
            (d : ℝ)⁻¹^(2*((∑b : Fin 2,reducedPairLengths k r b)+2))
      else 0 := rfl
  by_cases hr : MultiWalkSource.NoSingletonRows FlatTwoPath.sourceDegree FlatTwoPath.sourceAttachment
      (reducedPairLengths k r) P
  · rw [ite_eq_left hr]
    by_cases hg : P.val (flatHeldSlot k r 0 u)=flatHeldSlot k r 1 v ∧
        MultiWalkSource.AllNoLeading FlatTwoPath.sourceDegree (reducedPairLengths k r) P
    · have hh : FlatReducedGate k r u v P:=⟨hr,hg.1,hg.2⟩
      rw [hmass,ite_eq_left hg]
      simp only [ite_eq_left hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      rw [hnorm]
      ring
    · have hh : ¬FlatReducedGate k r u v P:=fun h=>hg ⟨h.2.1,h.2.2⟩
      rw [hmass,ite_eq_right hg]
      simp only [ite_eq_right hh,Finset.sum_const,nsmul_eq_mul,mul_zero]
  · have hh : ¬FlatReducedGate k r u v P:=fun h=>hr h.1
    rw [ite_eq_right hr]
    simp only [ite_eq_right hh,Finset.sum_const,nsmul_eq_mul,mul_zero]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin

end
