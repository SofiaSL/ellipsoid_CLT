import graph.offdiag.gram.two.trace_selected_reflection
import graph.offdiag.gram.two.trace_other_copy_singleton_transport
import graph.multi.walk.gap_no_leading
import graph.offdiag.gram.two.trace_one_held_singleton_sites
import graph.offdiag.gram.two.trace_native_crossing_count
import graph.offdiag.gram.two.trace_one_held_option_codec

/-!
# Trace last held option codec

This module collects the following parts, each in its own section:

- `trace_native_selected_reflection`
- `trace_last_held_option_codec`: INERT76, UNCOMPILED. Complete last-held actual H1 Option family, obtained by conjugating the first-held codec through the TRUE proper numerical reflection Equiv. No claim of definitional involutivity.
-/

/-! ## `trace_native_selected_reflection` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
open StationaryGramSource.LeadingInterval
variable {n ell : ℕ}

def nativeFactorReflection : Equiv.Perm (NativeFactor n ell) :=
  Equiv.sumCongr
    (Equiv.sumCongr gramReflectionFactorFlip (Equiv.refl (GramTraceFactor ell)))
    (gramFactorReflection n)

def nativeSlotReflectionFun : NativeSlots n ell  →  NativeSlots n ell
  | ⟨.inl (.inl u),v⟩ => ⟨.inl (.inl (gramReflectionFactorFlip u)),v⟩
  | ⟨.inl (.inr f),v⟩ => ⟨.inl (.inr f),v⟩
  | ⟨.inr f,v⟩ => ⟨.inr (gramFactorReflection n f),v⟩

theorem nativeSlotReflectionFun_involutive :
    Function.Involutive (nativeSlotReflectionFun (n:=n) (ell:=ell)) := by
  rintro ⟨f,v⟩
  cases f with
  | inl f => cases f with
    | inl u =>
      change (⟨.inl (.inl (gramReflectionFactorFlip (gramReflectionFactorFlip u))),v⟩ :
        NativeSlots n ell) = _
      rw [gramReflectionFactorFlip_twice]
    | inr f => rfl
  | inr f =>
    change (⟨.inr (gramFactorReflection n (gramFactorReflection n f)),v⟩ :
      NativeSlots n ell) = _
    rw [gramFactorReflection_twice]

def nativeSlotReflection : Equiv.Perm (NativeSlots n ell) :=
  Function.Involutive.toPerm nativeSlotReflectionFun nativeSlotReflectionFun_involutive

@[simp] theorem nativeSlotReflection_twice (z : NativeSlots n ell) :
    nativeSlotReflection (nativeSlotReflection z) = z := nativeSlotReflectionFun_involutive z

@[simp] theorem nativeSlotReflection_symm :
    (nativeSlotReflection (n:=n) (ell:=ell)).symm = nativeSlotReflection := rfl

@[simp] theorem nativeSlotReflection_factor (z : NativeSlots n ell) :
    (nativeSlotReflection z).1 = nativeFactorReflection z.1 := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f => cases f <;> rfl
  | inr f => rfl

noncomputable def nativeRawReflect (P : NativeRaw n ell) : NativeRaw n ell := by
  let E := nativeSlotReflection (n:=n) (ell:=ell)
  refine ⟨E.trans (P.val.trans E.symm),?_,?_⟩
  · intro z
    change E.symm (P.val (E (E.symm (P.val (E z))))) = z
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro z hz
    have hh := congrArg (nativeFactorReflection (n:=n) (ell:=ell)) hz
    have hE (w : NativeSlots n ell) : nativeFactorReflection (E.symm w).1 = w.1 := by
      rw [← nativeSlotReflection_factor,Equiv.apply_symm_apply]
    change nativeFactorReflection (E.symm (P.val (E z))).1 =
      nativeFactorReflection z.1 at hh
    rw [hE,← nativeSlotReflection_factor] at hh
    exact P.property.2 (E z) hh

@[simp] theorem nativeRawReflect_apply (P : NativeRaw n ell) (z : NativeSlots n ell) :
    (nativeRawReflect P).val z = nativeSlotReflection.symm (P.val (nativeSlotReflection z)) := rfl

theorem nativeRawReflect_conjugate (P : NativeRaw n ell) (z : NativeSlots n ell) :
    nativeSlotReflection ((nativeRawReflect P).val z) = P.val (nativeSlotReflection z) :=
  Equiv.apply_symm_apply _ _

theorem nativeRawReflect_mate (P : NativeRaw n ell) (z : NativeSlots n ell) :
    (nativeRawReflect P).val (nativeSlotReflection z) = nativeSlotReflection (P.val z) := by
  simp only [nativeRawReflect_apply,nativeSlotReflection_twice,nativeSlotReflection_symm]

@[simp] theorem nativeRawReflect_twice (P : NativeRaw n ell) : nativeRawReflect (nativeRawReflect P) = P := by
  apply Wick.Pairing.ext
  intro z
  simp only [nativeRawReflect_apply,nativeSlotReflection_symm,nativeSlotReflection_twice]

private theorem rotation_last_apply (i : Fin (n+1)) : rotation (Fin.last n) i = i := by
  simp only [rotation,gramActualLastRotation,sub_self,finCycle_apply,add_zero]

private theorem rotation_zero_path (e : Fin n) : rotation (0 : Fin (n+1)) e.castSucc = e.succ := by
  have hr : rotation (0 : Fin (n+1)) = finCycle (nextIndex (0 : Fin (n+1))) := by
    simpa only [rotation_zero] using
      gramNextCommutingPerm_eq_finCycle (rotation (0 : Fin (n+1))) (rotation_next 0)
  rw [hr]
  apply Fin.ext
  change (e.val+((0+1)%(n+1)))%(n+1) = e.val+1
  rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (by have he := e.isLt; omega)]

/-- Literal three-branch original-factor square, with copy1 fixed. -/
theorem nativeSlotReflection_actual (z : NativeSlots n ell) :
    leftSlotReflection (slotChart (ell:=ell) (0 : Fin (n+1)) z) =
      slotChart (ell:=ell) (Fin.last n) (nativeSlotReflection z) := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f => cases f with
    | inl u =>
      change Fin 1 at v
      change leftSlotReflection (slotChart (ell:=ell) (0 : Fin (n+1))
        (⟨.inl (.inl u),v⟩ : NativeSlots n ell)) =
        slotChart (ell:=ell) (Fin.last n) ⟨.inl (.inl (gramReflectionFactorFlip u)),v⟩
      calc
        _ = leftSlotReflection (.inl (⟨(0,u),v⟩ : GramWickSlot (n+1))) :=
          congrArg leftSlotReflection (slotChart_protected (ell:=ell) 0 u v)
        _ = .inl (⟨(Fin.last n,gramReflectionFactorFlip u),v⟩ : GramWickSlot (n+1)) := by
          change Sum.inl (⟨(Fin.rev (0 : Fin (n+1)),gramReflectionFactorFlip u),v⟩ :
            GramWickSlot (n+1)) = _
          rw [Fin.rev_zero]
        _ = _ := (slotChart_protected (ell:=ell) (Fin.last n) (gramReflectionFactorFlip u) v).symm
    | inr f =>
      change Fin 1 at v
      change leftSlotReflection (slotChart (ell:=ell) (0 : Fin (n+1))
        (⟨.inl (.inr f),v⟩ : NativeSlots n ell)) =
        slotChart (ell:=ell) (Fin.last n) ⟨.inl (.inr f),v⟩
      exact (congrArg leftSlotReflection (slotChart_copy1 (0 : Fin (n+1)) f v)).trans
        (slotChart_copy1 (Fin.last n) f v).symm
  | inr f =>
    rcases f with ⟨e,u⟩
    change Fin 1 at v
    change leftSlotReflection (slotChart (ell:=ell) (0 : Fin (n+1))
      (⟨.inr (e,u),v⟩ : NativeSlots n ell)) =
      slotChart (ell:=ell) (Fin.last n) ⟨.inr (Fin.rev e,gramReflectionFactorFlip u),v⟩
    calc
      _ = leftSlotReflection (.inl (⟨(rotation (0 : Fin (n+1)) e.castSucc,u),v⟩ :
          GramWickSlot (n+1))) :=
        congrArg leftSlotReflection (slotChart_gram (ell:=ell) 0 e u v)
      _ = .inl (⟨(rotation (Fin.last n) (Fin.rev e).castSucc,gramReflectionFactorFlip u),v⟩ :
          GramWickSlot (n+1)) := by
        change Sum.inl (⟨(Fin.rev (rotation (0 : Fin (n+1)) e.castSucc),gramReflectionFactorFlip u),v⟩ :
          GramWickSlot (n+1)) = _
        rw [rotation_zero_path,rotation_last_apply,Fin.rev_succ]
      _ = _ := (slotChart_gram (ell:=ell) (Fin.last n) (Fin.rev e) (gramReflectionFactorFlip u) v).symm

/-- The actual reflected original two-copy mate is exactly the native one. -/
theorem nativeRawReflect_actual (P : NativeRaw n ell) :
    rawEquiv (ell:=ell) (0 : Fin (n+1)) (nativeRawReflect P) =
      rawLeftReflect (rawEquiv (ell:=ell) (Fin.last n) P) := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩ := (slotChart (ell:=ell) (0 : Fin (n+1))).surjective z
  apply (leftSlotReflection (k:=n+1) (ell:=ell)).injective
  rw [rawEquiv_mate,nativeSlotReflection_actual,nativeRawReflect_conjugate,
    rawLeftReflect_mate,nativeSlotReflection_actual,rawEquiv_mate]

/-- All positive sites are reversed, including both boundary-adjacent sites. -/
def reflectedPathSite (I : Site n) : Site n := by
  have hs : I.start < I.stop := I.2.property
  have ht : I.stop  ≤  n := by have h := I.2.val.2.isLt; change I.stop < n+1 at h; omega
  exact ⟨(),⟨(⟨n-I.stop,by change n-I.stop < n+1;omega⟩,
    ⟨n-I.start,by change n-I.start < n+1;omega⟩),by change n-I.stop < n-I.start;omega⟩⟩

@[simp] theorem reflectedPathSite_start (I : Site n) :
    (reflectedPathSite I).start = n-I.stop := rfl

@[simp] theorem reflectedPathSite_stop (I : Site n) :
    (reflectedPathSite I).stop = n-I.start := rfl

theorem reflectedPathSite_length (I : Site n) : (reflectedPathSite I).length = I.length := by
  have hs : I.start < I.stop := I.2.property
  have ht : I.stop  ≤  n := by have h := I.2.val.2.isLt; change I.stop < n+1 at h; omega
  change (n-I.start)-(n-I.stop) = I.stop-I.start
  omega

@[simp] theorem reflectedPathSite_twice (I : Site n) : reflectedPathSite (reflectedPathSite I) = I := by
  apply VerticalRootPairGramWick.FreeLinearInterval.site_ext
  · exact Subsingleton.elim _ _
  · change n-(n-I.start) = I.start
    have hs : I.start < I.stop := I.2.property
    have ht := I.2.val.2.isLt
    change I.stop < n+1 at ht
    omega
  · change n-(n-I.stop) = I.stop
    have ht := I.2.val.2.isLt
    change I.stop < n+1 at ht
    omega

def reflectedPathSiteEquiv : Site n ≃ Site n where
  toFun := reflectedPathSite
  invFun := reflectedPathSite
  left_inv := reflectedPathSite_twice
  right_inv := reflectedPathSite_twice

/-- The local reflection is the genuine Gram endpoint/edge reflection. -/
private theorem nativeSlots_ext (z w : NativeSlots n ell)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  dsimp only at hf
  subst g
  have hu : u=v := Fin.ext hv
  subst v
  rfl

private theorem nativeReflection_interval_arithmetic (N a b len k : ℕ)
    (hs : a+len=b) (ht : b ≤ N) (he : k < len) :
    N-b+k = N-(a+(len-(k+1))+1) := by
  omega

theorem reflectedPathSite_slot (I : Site n) (z : GramWickSlot (reflectedPathSite I).length) :
    slot (retainedDegree ell) (reflectedPathSite I) z =
      nativeSlotReflection (slot (retainedDegree ell) I
        (gramSlotReflection I.length (gramWickSlotLengthCast (reflectedPathSite_length I) z))) := by
  rcases z with ⟨⟨e,u⟩,v⟩
  apply nativeSlots_ext
  · apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have he : e.val < I.length := lt_of_lt_of_eq e.isLt (reflectedPathSite_length I)
      have hs := start_add_length I
      have ht := I.2.val.2.isLt
      change I.stop < n+1 at ht
      have hw := gramWickSlotLengthCast_edge_val (reflectedPathSite_length I)
        (⟨(e,u),v⟩ : GramWickSlot (reflectedPathSite I).length)
      change n-I.stop+e.val = n-(I.start+(I.length-
        ((gramWickSlotLengthCast (reflectedPathSite_length I)
          (⟨(e,u),v⟩ : GramWickSlot (reflectedPathSite I).length)).1.1.val+1))+1)
      have hr := nativeReflection_interval_arithmetic n I.start I.stop I.length e.val
        hs (Nat.le_of_lt_succ ht) he
      exact hr.trans (congrArg (fun k : ℕ => n-(I.start+(I.length-(k+1))+1)) hw).symm
    · change u = gramReflectionFactorFlip (gramReflectionFactorFlip
        (gramWickSlotLengthCast (reflectedPathSite_length I)
          (⟨(e,u),v⟩ : GramWickSlot (reflectedPathSite I).length)).1.2)
      rw [gramWickSlotLengthCast_port,gramReflectionFactorFlip_twice]
  · rfl

theorem reflectedPathSite_closed_iff (I : Site n) (P : NativeRaw n ell) :
    Closed (retainedDegree ell) (reflectedPathSite I) (nativeRawReflect P)  ↔ 
      Closed (retainedDegree ell) I P := by
  exact StationaryGramSource.IntrinsicLeading.embedded_closed_iff
    (retainedDegree ell) (retainedDegree ell) I (reflectedPathSite I) P (nativeRawReflect P)
    nativeSlotReflection.toEmbedding
    ((gramWickSlotLengthCast (reflectedPathSite_length I)).trans (gramSlotReflection I.length))
    (reflectedPathSite_slot I) (nativeRawReflect_mate P)

theorem reflectedPathSite_raw (I : Site n) (P : NativeRaw n ell)
    (h : Closed (retainedDegree ell) I P)
    (h' : Closed (retainedDegree ell) (reflectedPathSite I) (nativeRawReflect P)) :
    gramRawLengthCast (reflectedPathSite_length I)
      (raw (retainedDegree ell) (reflectedPathSite I) (nativeRawReflect P) h') =
        gramRawPairingReflect (raw (retainedDegree ell) I P h) := by
  let B := gramWickSlotLengthCast (reflectedPathSite_length I)
  let A := raw (retainedDegree ell) (reflectedPathSite I) (nativeRawReflect P) h'
  have hback (w : GramWickSlot (reflectedPathSite I).length) :
      slot (retainedDegree ell) I (gramSlotReflection I.length (B w)) =
        nativeSlotReflection (slot (retainedDegree ell) (reflectedPathSite I) w) := by
    have h := congrArg (nativeSlotReflection (n:=n) (ell:=ell)) (reflectedPathSite_slot I w)
    have hh : nativeSlotReflection (slot (retainedDegree ell) (reflectedPathSite I) w) =
        slot (retainedDegree ell) I (gramSlotReflection I.length (B w)) := by
      simpa only [nativeSlotReflection_twice] using h
    exact hh.symm
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩ := B.surjective z
  apply (gramSlotReflection I.length).injective
  apply slot_injective (retainedDegree ell) I
  rw [gramRawLengthCast_mate,gramRawPairingReflect_conjugate]
  rw [hback (A.val w),raw_original,nativeRawReflect_conjugate,← hback w]
  exact (raw_original (retainedDegree ell) I P h _).symm

theorem intrinsicRawDeficit_reflect {q : ℕ} (P : GramRawPairing q) :
    StationaryGramSource.IntrinsicLeading.rawDeficit (gramRawPairingReflect P) =
      StationaryGramSource.IntrinsicLeading.rawDeficit P := by
  let ER : Quotient (gramSampleSetoid (gramRawPairingReflect P)) ≃ Quotient (gramSampleSetoid P) :=
    Quotient.congr (gramSampleReflection q) (fun a b => by
      rw [gramSampleSetoid_reflect_eq]
      rfl)
  let EC : Quotient (gramCoordinateSetoid (gramRawPairingReflect P)) ≃ Quotient (gramCoordinateSetoid P) :=
    Quotient.congr (gramCoordinateReflection q) (fun a b => by
      rw [gramCoordinateSetoid_reflect_eq]
      rfl)
  unfold StationaryGramSource.IntrinsicLeading.rawDeficit
  rw [Nat.card_congr ER,Nat.card_congr EC]

theorem reflectedPathSite_deficit (I : Site n) (P : NativeRaw n ell)
    (h : Closed (retainedDegree ell) I P)
    (h' : Closed (retainedDegree ell) (reflectedPathSite I) (nativeRawReflect P)) :
    StationaryGramSource.IntrinsicLeading.deficit (retainedDegree ell)
      (reflectedPathSite I) (nativeRawReflect P) h' =
        StationaryGramSource.IntrinsicLeading.deficit (retainedDegree ell) I P h := by
  change StationaryGramSource.IntrinsicLeading.rawDeficit
    (raw (retainedDegree ell) (reflectedPathSite I) (nativeRawReflect P) h') =
      StationaryGramSource.IntrinsicLeading.rawDeficit (raw (retainedDegree ell) I P h)
  exact (StationaryGramSource.IntrinsicLeading.rawDeficit_lengthCast
    (reflectedPathSite_length I) _).symm.trans
      ((congrArg StationaryGramSource.IntrinsicLeading.rawDeficit
        (reflectedPathSite_raw I P h h')).trans (intrinsicRawDeficit_reflect _))

theorem reflectedPathSite_leading_iff (I : Site n) (P : NativeRaw n ell) :
    StationaryGramSource.IntrinsicLeading.Leading (retainedDegree ell)
      (reflectedPathSite I) (nativeRawReflect P)  ↔ 
        StationaryGramSource.IntrinsicLeading.Leading (retainedDegree ell) I P := by
  have hc := reflectedPathSite_closed_iff I P
  constructor
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mp h,(reflectedPathSite_deficit I P (hc.mp h) h).symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(reflectedPathSite_deficit I P h (hc.mpr h)).trans hδ⟩

/-- No numerical properness or universal source injection is assumed. -/
theorem nativeRawReflect_noLeading_iff (P : NativeRaw n ell) :
    StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree ell) (nativeRawReflect P)  ↔ 
      StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree ell) P := by
  constructor
  · intro h I hI
    exact h (reflectedPathSite I) ((reflectedPathSite_leading_iff I P).mpr hI)
  · intro h J hJ
    apply h (reflectedPathSite J)
    apply (reflectedPathSite_leading_iff (reflectedPathSite J) P).mp
    simpa only [reflectedPathSite_twice] using hJ

def nativeRowReflection : Equiv.Perm (NativeRow n ell) :=
  Equiv.sumCongr (Equiv.refl (RetainedRow ell)) Fin.revPerm

@[simp] theorem nativeRowReflection_twice (q : NativeRow n ell) :
    nativeRowReflection (nativeRowReflection q) = q := by
  cases q with
  | inl q => rfl
  | inr q => exact congrArg Sum.inr (Fin.rev_rev q)

theorem nativeFactorReflection_row (f : NativeFactor n ell) :
    StationaryGramSource.factorRow (retainedAttachment ell) n (nativeFactorReflection f) =
      nativeRowReflection (StationaryGramSource.factorRow (retainedAttachment ell) n f) := by
  cases f with
  | inl f => cases f with
    | inl u =>
      fin_cases u <;>
        simp [nativeFactorReflection,retainedAttachment,StationaryGramSource.factorRow,
          StationaryGramSource.endpoint,nativeRowReflection,gramReflectionFactorFlip,
          finCycle_apply,Fin.rev_zero,Fin.rev_last]
    | inr f => rfl
  | inr f =>
    rcases f with ⟨e,u⟩
    fin_cases u <;>
      simp [nativeFactorReflection,StationaryGramSource.factorRow,nativeRowReflection,
        gramFactorReflection,gramReflectionFactorFlip,finCycle_apply,Fin.rev_castSucc,Fin.rev_succ]

theorem nativeSlotReflection_row (z : NativeSlots n ell) :
    StationaryGramSource.factorRow (retainedAttachment ell) n (nativeSlotReflection z).1 =
      nativeRowReflection (StationaryGramSource.factorRow (retainedAttachment ell) n z.1) := by
  rw [nativeSlotReflection_factor]
  exact nativeFactorReflection_row z.1

theorem nativeRowSetoid_reflect_le (P : NativeRaw n ell) :
    StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n (nativeRawReflect P)  ≤ 
      Setoid.comap nativeRowReflection
        (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    have h := StationaryGramSource.rowSetoid_mate (retainedDegree ell) (retainedAttachment ell)
      n P (nativeSlotReflection z)
    rw [← nativeRawReflect_conjugate P z,nativeSlotReflection_row,nativeSlotReflection_row] at h
    exact h

theorem nativeRowSetoid_reflect_iff (P : NativeRaw n ell) (a b : NativeRow n ell) :
    (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n
      (nativeRawReflect P)).r a b ↔
      (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P).r
        (nativeRowReflection a) (nativeRowReflection b) := by
  constructor
  · intro h
    have hh := nativeRowSetoid_reflect_le P h
    change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P).r
      (nativeRowReflection a) (nativeRowReflection b) at hh
    exact hh
  · intro h
    have h' : (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n
        (nativeRawReflect (nativeRawReflect P))).r (nativeRowReflection a) (nativeRowReflection b) := by
      rw [nativeRawReflect_twice]
      exact h
    have hh := nativeRowSetoid_reflect_le (nativeRawReflect P) h'
    change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n
      (nativeRawReflect P)).r (nativeRowReflection (nativeRowReflection a))
        (nativeRowReflection (nativeRowReflection b)) at hh
    rw [nativeRowReflection_twice,nativeRowReflection_twice] at hh
    exact hh

theorem nativeRawReflect_physicalSingleton_iff (P : NativeRaw n ell) (q : NativeRow n ell) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
      (nativeRawReflect P) (nativeRowReflection q)  ↔ 
        StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) P q := by
  constructor
  · intro h v hv
    have hq : (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n
        (nativeRawReflect P)).r (nativeRowReflection v) (nativeRowReflection q) := by
      apply (nativeRowSetoid_reflect_iff P _ _).mpr
      simpa only [nativeRowReflection_twice] using hv
    exact nativeRowReflection.injective (h (nativeRowReflection v) hq)
  · intro h v hv
    have hh := (nativeRowSetoid_reflect_iff P v (nativeRowReflection q)).mp hv
    rw [nativeRowReflection_twice] at hh
    have he := h (nativeRowReflection v) hh
    apply nativeRowReflection.injective
    simpa only [nativeRowReflection_twice] using he

/-- The selected FULL cyclic gate is transported on the genuine held-crossing
domain, without assuming an intrinsic native predicate for arbitrary words. -/
theorem nativeRawReflect_cyclicNoLeading_iff (P : NativeRaw n ell) (u : Fin 4)
    (hz : Crossing (rawEquiv (ell:=ell) (Fin.last n) P)
      (.inl (gramFactorSlot (Fin.last n,u)))) :
    CyclicNoLeading (Nat.zero_lt_succ n)
      (rawLeftReflect (rawEquiv (ell:=ell) (Fin.last n) P))  ↔ 
        CyclicNoLeading (Nat.zero_lt_succ n) (rawEquiv (ell:=ell) (Fin.last n) P) := by
  have hz' : Crossing (rawEquiv (ell:=ell) (0 : Fin (n+1)) (nativeRawReflect P))
      (.inl (gramFactorSlot (0,gramReflectionFactorFlip u))) := by
    rw [nativeRawReflect_actual]
    have h := (rawLeftReflect_crossing_iff (rawEquiv (ell:=ell) (Fin.last n) P)
      (.inl (gramFactorSlot (Fin.last n,u)))).mpr hz
    have he : leftSlotReflection (.inl (gramFactorSlot (Fin.last n,u))) =
        (.inl (gramFactorSlot (0,gramReflectionFactorFlip u)) : Slots (n+1) ell) := by
      change Sum.inl (⟨(Fin.rev (Fin.last n),gramReflectionFactorFlip u),(0 : Fin 1)⟩ :
        GramWickSlot (n+1)) = _
      rw [Fin.rev_last]
      rfl
    exact he ▸ h
  rw [← nativeRawReflect_actual]
  exact (cyclicNoLeading_iff_protectedPath (0 : Fin (n+1)) (nativeRawReflect P)
    (gramReflectionFactorFlip u) hz').trans
      ((nativeRawReflect_noLeading_iff P).trans
        (cyclicNoLeading_iff_protectedPath (Fin.last n) P u hz).symm)

section ProperWords
variable {d m : ℕ}

/-- Changing the actual protected-edge chart fixes every opposite-copy
slot. Both chart positions are explicit, and the mate law is derived. -/
private noncomputable def nativeChartChange (e0 e1 : Fin (n+1)) :
    Slots (n+1) ell ≃ Slots (n+1) ell :=
  (slotChart (ell:=ell) e0).symm.trans (slotChart (ell:=ell) e1)

private theorem nativeChartChange_copy1 (e0 e1 : Fin (n+1)) (z : GramWickSlot ell) :
    nativeChartChange e0 e1 (.inr z) = .inr z := by
  rcases z with ⟨f,v⟩
  have hs : slotChart (ell:=ell) e0 (⟨.inl (.inr f),v⟩ : NativeSlots n ell) =
      .inr ⟨f,v⟩ := slotChart_copy1 e0 f v
  change slotChart (ell:=ell) e1 ((slotChart (ell:=ell) e0).symm (.inr ⟨f,v⟩)) = _
  have hb : (slotChart (ell:=ell) e0).symm (.inr ⟨f,v⟩) =
      (⟨.inl (.inr f),v⟩ : NativeSlots n ell) :=
    (congrArg (slotChart (ell:=ell) e0).symm hs).symm.trans
      ((slotChart (ell:=ell) e0).symm_apply_apply _)
  exact (congrArg (slotChart (ell:=ell) e1) hb).trans (slotChart_copy1 e1 f v)

private theorem nativeChartChange_mate (e0 e1 : Fin (n+1)) (P : NativeRaw n ell)
    (z : Slots (n+1) ell) :
    (rawEquiv (ell:=ell) e1 P).val (nativeChartChange e0 e1 z) =
      nativeChartChange e0 e1 ((rawEquiv (ell:=ell) e0 P).val z) := by
  let E0 := slotChart (ell:=ell) e0
  let E1 := slotChart (ell:=ell) e1
  have hback : E0.symm ((rawEquiv (ell:=ell) e0 P).val z) = P.val (E0.symm z) := by
    have h := rawEquiv_mate e0 P (E0.symm z)
    rw [E0.apply_symm_apply] at h
    exact (congrArg E0.symm h).trans (E0.symm_apply_apply _)
  change (rawEquiv (ell:=ell) e1 P).val (E1 (E0.symm z)) =
    E1 (E0.symm ((rawEquiv (ell:=ell) e0 P).val z))
  exact (rawEquiv_mate e1 P (E0.symm z)).trans (congrArg E1 hback.symm)

theorem nativeChartChange_other_cyclicNoLeading_iff (e0 e1 : Fin (n+1))
    (P : NativeRaw n ell) (hEll : 0 < ell) :
    CyclicNoLeading hEll (rawSwap (rawEquiv (ell:=ell) e1 P))  ↔ 
      CyclicNoLeading hEll (rawSwap (rawEquiv (ell:=ell) e0 P)) := by
  let L := rawSwap (rawEquiv (ell:=ell) e0 P)
  let U := rawSwap (rawEquiv (ell:=ell) e1 P)
  let E : Slots ell (n+1) ↪ Slots ell (n+1) :=
    ((Equiv.sumComm _ _).trans ((nativeChartChange e0 e1).trans (Equiv.sumComm _ _))).toEmbedding
  have hE (z : GramWickSlot ell) : E (.inl z) = .inl z := by
    change Sum.swap (nativeChartChange e0 e1 (.inr z)) = .inl z
    rw [nativeChartChange_copy1]
    rfl
  have hm (z : Slots ell (n+1)) : U.val (E z) = E (L.val z) := by
    change (rawSwap _).val (Sum.swap (nativeChartChange e0 e1 (Sum.swap z))) =
      Sum.swap (nativeChartChange e0 e1 (Sum.swap ((rawSwap _).val z)))
    rw [rawSwap_mate,nativeChartChange_mate,rawSwap_apply,Sum.swap_swap]
  have hc (J : CyclicSite ell) := cyclic_closed_embedding_iff L U E hE hm hEll J
  have hl (J : CyclicSite ell) : J.Leading hEll U  ↔  J.Leading hEll L := by
    constructor
    · rintro ⟨h,hδ⟩
      refine ⟨(hc J).mp h,?_⟩
      rw [cyclic_local_raw_embedding L U E hE hm hEll J ((hc J).mp h) h]
      exact hδ
    · rintro ⟨h,hδ⟩
      refine ⟨(hc J).mpr h,?_⟩
      rw [← cyclic_local_raw_embedding L U E hE hm hEll J h ((hc J).mpr h)]
      exact hδ
  constructor
  · intro h J hJ
    exact h J ((hl J).mpr hJ)
  · intro h J hJ
    exact h J ((hl J).mp hJ)

/-- All actual proper labels, not an assumed source-injection subdomain. -/
noncomputable def oneHeldLeftReflectionEquiv : OneHeldWord n ell d m ≃ OneHeldWord n ell d m :=
  ((oneHeldActualWordEquiv (ell:=ell) (Fin.last n)).trans
    actualNumericWordLeftReflectionEquiv).trans
      (oneHeldActualWordEquiv (ell:=ell) (0 : Fin (n+1))).symm

theorem oneHeldLeftReflection_actual (W : OneHeldWord n ell d m) :
    oneHeldActualWordEquiv (ell:=ell) (0 : Fin (n+1)) (oneHeldLeftReflectionEquiv W) =
      wordLeftReflect (oneHeldActualWordEquiv (ell:=ell) (Fin.last n) W) := by
  change (oneHeldActualWordEquiv (ell:=ell) (0 : Fin (n+1)))
    ((oneHeldActualWordEquiv (ell:=ell) (0 : Fin (n+1))).symm
      (wordLeftReflect (oneHeldActualWordEquiv (ell:=ell) (Fin.last n) W))) = _
  exact Equiv.apply_symm_apply _ _

theorem oneHeldLeftReflection_raw (W : OneHeldWord n ell d m) :
    (oneHeldLeftReflectionEquiv W).1 = nativeRawReflect W.1 := by
  have h := congrArg (fun V : ActualNumericWord (n+1) ell d m => V.1)
    (oneHeldLeftReflection_actual W)
  change rawEquiv (ell:=ell) (0 : Fin (n+1)) (oneHeldLeftReflectionEquiv W).1 =
    rawLeftReflect (rawEquiv (ell:=ell) (Fin.last n) W.1) at h
  apply (rawEquiv (ell:=ell) (0 : Fin (n+1))).injective
  exact h.trans (nativeRawReflect_actual W.1).symm

/-- Proper NoLeading uses the certificate from THIS SAME reflected word. -/
theorem oneHeldLeftReflection_noLeading_iff (W : OneHeldWord n ell d m) :
    OneHeldNoLeading (oneHeldLeftReflectionEquiv W)  ↔  OneHeldNoLeading W := by
  have hraw : StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree ell)
      (oneHeldLeftReflectionEquiv W).1  ↔ 
        StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree ell) W.1 := by
    rw [oneHeldLeftReflection_raw]
    exact nativeRawReflect_noLeading_iff W.1
  exact (StationaryGramSource.IntrinsicLeading.noLeading_iff (retainedDegree ell)
    (retainedFactorCircle ell) ⊥ (oneHeldLeftReflectionEquiv W).1
      (oneHeldWordGramProper (oneHeldLeftReflectionEquiv W))).symm.trans
        (hraw.trans (StationaryGramSource.IntrinsicLeading.noLeading_iff (retainedDegree ell)
          (retainedFactorCircle ell) ⊥ W.1 (oneHeldWordGramProper W)))

/-- BOTH the actual reflection and the actual chart0-to-last change are
proved on fixed opposite slots. No assumed cyclic chart equality occurs. -/
theorem oneHeldLeftReflection_otherCyclicNoLeading_iff (hEll : 0 < ell)
    (W : OneHeldWord n ell d m) :
    OneHeldOtherCyclicNoLeading hEll (oneHeldLeftReflectionEquiv W)  ↔  OneHeldOtherCyclicNoLeading hEll W := by
  change CyclicNoLeading hEll (rawSwap (rawEquiv (ell:=ell) (Fin.last n)
    (oneHeldLeftReflectionEquiv W).1))  ↔ 
      CyclicNoLeading hEll (rawSwap (rawEquiv (ell:=ell) (Fin.last n) W.1))
  refine (nativeChartChange_other_cyclicNoLeading_iff (0 : Fin (n+1)) (Fin.last n)
    (oneHeldLeftReflectionEquiv W).1 hEll).trans ?_
  rw [oneHeldLeftReflection_raw,nativeRawReflect_actual]
  exact cyclicNoLeading_other_leftReflect_iff hEll (rawEquiv (ell:=ell) (Fin.last n) W.1)

/-- Reflected first-held rows1..n are the actual last-held rows0..n-1;
the retained opposite rows are fixed. This also covers n=0. -/
theorem oneHeldLeftReflection_physicalSingleton_iff (W : OneHeldWord n ell d m)
    (q : NativeRow n ell) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
      (oneHeldLeftReflectionEquiv W).1 (Sum.map id Fin.rev q)  ↔ 
        StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) W.1 q := by
  rw [oneHeldLeftReflection_raw]
  change StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
    (nativeRawReflect W.1) (nativeRowReflection q)  ↔  _
  exact nativeRawReflect_physicalSingleton_iff W.1 q

/-- The original held source leg moves to the opposite native endpoint;
its opposite-copy mate stays the SAME original slot. -/
theorem oneHeldLeftReflection_held_mate_iff (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) :
    (oneHeldLeftReflectionEquiv W).1.val
      (⟨.inl (.inl (gramReflectionFactorFlip u)),⟨0,by change 0 < 1;omega⟩⟩ : NativeSlots n ell) =
        nativeRightSlot ell n z  ↔ 
      W.1.val (⟨.inl (.inl u),⟨0,by change 0 < 1;omega⟩⟩ : NativeSlots n ell) = nativeRightSlot ell n z := by
  rw [oneHeldLeftReflection_raw]
  change (nativeRawReflect W.1).val
      (nativeSlotReflection (⟨.inl (.inl u),⟨0,by change 0 < 1;omega⟩⟩ : NativeSlots n ell)) =
        nativeRightSlot ell n z  ↔  _
  rw [nativeRawReflect_mate]
  constructor
  · intro h
    apply (nativeSlotReflection (n:=n) (ell:=ell)).injective
    exact h
  · intro h
    rw [h]
    rfl

theorem factorFlip_lastHeld_is_firstHeld (u : Fin 4) (hu : u.val < 2) :
    2  ≤  (gramReflectionFactorFlip u).val := by
  fin_cases u <;> norm_num [gramReflectionFactorFlip,finCycle_apply] at *

theorem oneHeldLeftReflection_crossingCount (W : OneHeldWord n ell d m) :
    leftCrossingCount (rawEquiv (ell:=ell) (Fin.last n) (oneHeldLeftReflectionEquiv W).1) =
      leftCrossingCount (rawEquiv (ell:=ell) (Fin.last n) W.1) := by
  rw [oneHeldLeftReflection_raw]
  calc
    _ = leftCrossingCount (rawEquiv (ell:=ell) (0 : Fin (n+1)) (nativeRawReflect W.1)) := by
      rw [leftCrossingCount_eq_nativeRight,leftCrossingCount_eq_nativeRight]
    _ = leftCrossingCount (rawLeftReflect (rawEquiv (ell:=ell) (Fin.last n) W.1)) :=
      congrArg leftCrossingCount (nativeRawReflect_actual W.1)
    _ = _ := leftCrossingCount_leftReflect _

end ProperWords

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_last_held_option_codec` -/

section

/-! INERT76, UNCOMPILED. Complete last-held actual H1 Option family,
obtained by conjugating the first-held codec through the TRUE proper
numerical reflection Equiv. No claim of definitional involutivity. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
variable {n ell d m : ℕ}

/-- All physical selected rows EXCEPT the actual held last row. -/
def LastHeldNoEarlierSingleton (W : OneHeldWord n ell d m) : Prop :=
  ∀q : Fin n,¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
    (retainedAttachment ell) W.1 (.inr q.castSucc)

abbrev LastHeldReducedWord (n ell d m : ℕ) :=
  {W : OneHeldWord n ell d m //LastHeldNoEarlierSingleton W}

theorem oneHeldLeftReflection_noLater_iff (W : OneHeldWord n ell d m) :
    OneHeldNoLaterSingleton (oneHeldLeftReflectionEquiv W) ↔ LastHeldNoEarlierSingleton W := by
  constructor
  · intro h q hs
    have hh:=(oneHeldLeftReflection_physicalSingleton_iff W (.inr q.castSucc)).mpr hs
    have hq:=h (Fin.rev q)
    apply hq
    simpa only [Sum.map_inr,Fin.rev_castSucc] using hh
  · intro h q hs
    apply h (Fin.rev q)
    apply (oneHeldLeftReflection_physicalSingleton_iff W (.inr (Fin.rev q).castSucc)).mp
    simpa only [Sum.map_inr,Fin.rev_castSucc,Fin.rev_rev] using hs

noncomputable def lastHeldReducedReflectionEquiv :
    LastHeldReducedWord n ell d m≃ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) n :=
  oneHeldLeftReflectionEquiv.subtypeEquiv (fun W=>(oneHeldLeftReflection_noLater_iff W).symm)

/-- Exact original held source mate, selected proper NoLeading and
opposite FULL cyclic NoLeading; every certificate is from the SAME word. -/
theorem oneHeldLeftReflection_full_gate_iff (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) :
    OneHeldFullGate (gramReflectionFactorFlip u) z (oneHeldLeftReflectionEquiv W) ↔ 
      OneHeldFullGate u z W := by
  exact and_congr (oneHeldLeftReflection_held_mate_iff W u z)
    (and_congr (oneHeldLeftReflection_noLeading_iff W)
      (oneHeldLeftReflection_otherCyclicNoLeading_iff _ W))

private theorem reflectionInverse_full_gate_iff (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) :
    OneHeldFullGate u z (oneHeldLeftReflectionEquiv.symm W) ↔ 
      OneHeldFullGate (gramReflectionFactorFlip u) z W := by
  have h:=oneHeldLeftReflection_full_gate_iff (oneHeldLeftReflectionEquiv.symm W) u z
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

abbrev LastHeldProfileFamily (i : ℕ) :=
  Σxs : List (OneHeldProfileToken m),LastHeldReducedWord (oneHeldProfileBase i xs) ell d m

noncomputable def lastHeldProfilesReflectionEquiv (i : ℕ) :
    LastHeldProfileFamily (ell:=ell) (d:=d) (m:=m) i≃
      OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) i :=
  Equiv.sigmaCongr (Equiv.refl _) (fun _=>lastHeldReducedReflectionEquiv)

noncomputable def lastHeldProfileWriter (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : LastHeldReducedWord (oneHeldProfileBase i xs) ell d m) :
    OneHeldWord (oneHeldProfileLength i xs) ell d m :=
  oneHeldLeftReflectionEquiv.symm
    (oneHeldProfileWriter i xs (lastHeldReducedReflectionEquiv X))

/-- COMPLETE family and reader, including zero native path length. -/
noncomputable def lastHeldCompleteStripEquiv :
    LastHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0≃
      (Σn : ℕ,OneHeldWord n ell d m) :=
  (lastHeldProfilesReflectionEquiv 0).trans
    (oneHeldCompleteStripEquiv.trans
      (Equiv.sigmaCongr (Equiv.refl _) (fun _=>oneHeldLeftReflectionEquiv.symm)))

theorem lastHeldCompleteStripEquiv_index
    (X : LastHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0) :
    (lastHeldCompleteStripEquiv X).1=X.1.length := by
  exact oneHeldCompleteStripEquiv_index (lastHeldProfilesReflectionEquiv 0 X)

theorem lastHeldProfileWriter_full_gate_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : LastHeldReducedWord (oneHeldProfileBase i xs) ell d m)
    (u : Fin 4) (hu : u.val < 2) (z : GramWickSlot ell) :
    OneHeldFullGate u z (lastHeldProfileWriter i xs X) ↔ OneHeldFullGate u z X.val := by
  unfold lastHeldProfileWriter
  exact (reflectionInverse_full_gate_iff _ u z).trans
    ((oneHeldProfileWriter_full_gate_iff i xs (lastHeldReducedReflectionEquiv X)
      (gramReflectionFactorFlip u) (factorFlip_lastHeld_is_firstHeld u hu) z).trans
        (oneHeldLeftReflection_full_gate_iff X.val u z))

noncomputable def lastHeldGlobalCompleteStripEquiv
    (u : Fin 4) (hu : u.val < 2) (z : GramWickSlot ell) :
    {X : LastHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //OneHeldFullGate u z X.2.val}≃
      {W : (Σn : ℕ,OneHeldWord n ell d m) //OneHeldFullGate u z W.2} :=
  lastHeldCompleteStripEquiv.subtypeEquiv (fun X=>
    (lastHeldProfileWriter_full_gate_iff 0 X.1 X.2 u hu z).symm)

/-- Count equality also uses the genuine inverse, not reflected-address
identification or a supplied terminal count. -/
theorem lastHeldProfileWriter_crossingCount (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : LastHeldReducedWord (oneHeldProfileBase i xs) ell d m) :
    oneHeldCrossingCount (lastHeldProfileWriter i xs X)=oneHeldCrossingCount X.val := by
  have hi (Y : OneHeldWord (oneHeldProfileLength i xs) ell d m) :
      oneHeldCrossingCount (oneHeldLeftReflectionEquiv.symm Y)=oneHeldCrossingCount Y := by
    have h:=oneHeldLeftReflection_crossingCount (oneHeldLeftReflectionEquiv.symm Y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  unfold lastHeldProfileWriter
  exact (hi _).trans ((oneHeldProfileWriter_crossingCount i xs (lastHeldReducedReflectionEquiv X)).trans
    (oneHeldLeftReflection_crossingCount X.val))

private def lastHeldSigmaWordFiberEquiv (N : ℕ) :
    {W : (Σn : ℕ,OneHeldWord n ell d m) //W.1=N}≃OneHeldWord N ell d m where
  toFun W:=W.property ▸ W.val.2
  invFun W:=⟨⟨N,W⟩,rfl⟩
  left_inv W:=by rcases W with ⟨⟨n,W⟩,h⟩;cases h;rfl
  right_inv W:=rfl

/-- Actual fixed original path length, with the SAME last-held gate;
all profile and numerical fibers occur exactly once. -/
noncomputable def lastHeldFixedStripEquiv (N : ℕ) :
    {X : LastHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N}≃
      OneHeldWord N ell d m :=
  (lastHeldCompleteStripEquiv.subtypeEquiv (fun X=>by rw [lastHeldCompleteStripEquiv_index])).trans
    (lastHeldSigmaWordFiberEquiv N)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end
