import graph.multi.walk.gap_no_leading
import graph.vertical.root.pair.fixed.source
import graph.vertical.root.pair.linear.interval

/-! Exact intrinsic/no-leading equivalence with the ORIGINAL Fin-3
source model. Every positive interval, original slot, local raw mate,
endpoint, and the actual trace-labeled properness scope is retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.IntrinsicIntervals
open InitialWrapHermite CompressedLiftGram HorizontalSpaceSupport
variable {B : Type} [Fintype B]

abbrev originalSite (l : B→ℕ) (b : B)
    (J : StationaryGramSource.LeadingInterval.Site (l b)) : FreeInterval.LinearSite l:=⟨b,J.2⟩
omit [Fintype B] in
noncomputable def selectedSite (l : B→ℕ) (b : B)
    (J : FreeInterval.LinearSite l) (hb : J.1=b) : StationaryGramSource.LeadingInterval.Site (l b):=by
  subst b
  exact ⟨(),J.2⟩

 omit [Fintype B] in
 theorem originalSite_selectedSite (l : B→ℕ) (b : B)
    (J : FreeInterval.LinearSite l) (hb : J.1=b) : originalSite l b (selectedSite l b J hb)=J := by
  rcases J with ⟨c,J⟩
  change c=b at hb
  subst b
  rfl

noncomputable def intervalSlots (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (b : B) :
    GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) (walkLength r l) (Sum.inl b)) (l b))≃
      GlobalSlots (productDegree (stemFamily σ r) κ l):=
  (MultiWalkSource.OpenClean.selfSlots (retainedDegree σ κ) (walkLength r l) (Sum.inl b)).trans
    (slotEquiv σ r κ l hσ)

 theorem intervalSlots_slot (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (b : B)
    (J : StationaryGramSource.LeadingInterval.Site (l b)) (z : GramWickSlot J.length) :
    FreeLinearInterval.slot (stemFamily σ r) κ (originalSite l b J) z=
      intervalSlots σ r κ l hσ b (StationaryGramSource.LeadingInterval.slot
        (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) (walkLength r l) (Sum.inl b)) J z) := by
  exact (congrArg (slotEquiv σ r κ l hσ)
    (MultiWalkSource.OpenClean.selfSlots_interval (retainedDegree σ κ) (walkLength r l) (Sum.inl b) J z)).symm

section Actual
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b)) (b : B) (next : B→ B)
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
  {d m : ℕ} (X : SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m)
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) (walkLength r l) (Sum.inl b)
local notation "P₀" => MultiWalkSource.OpenClean.selfRaw (retainedDegree σ κ) (walkLength r l) (Sum.inl b) P
local notation "W" => rawPairingEquiv σ r κ l hσ P
local notation "H" => intervalSlots σ r κ l hσ b

 theorem intervalSlots_mate (z : GlobalSlots (StationaryGramSource.degree D (l b))) :
    (W).val (H z)=H ((P₀).val z) := by
  exact (rawPairingEquiv_mate σ r κ l hσ P
    (MultiWalkSource.OpenClean.selfSlots (retainedDegree σ κ) (walkLength r l) (Sum.inl b) z)).trans
      (congrArg (slotEquiv σ r κ l hσ)
        (MultiWalkSource.OpenClean.selfSlots_mate (retainedDegree σ κ) (walkLength r l) (Sum.inl b) P z))

 theorem originalSite_closed_iff (J : StationaryGramSource.LeadingInterval.Site (l b)) :
    FreeLinearInterval.Closed (stemFamily σ r) κ (originalSite l b J) W↔
      StationaryGramSource.LeadingInterval.Closed D J P₀ := by
  have hm (z : GramWickSlot J.length) :
      (W).val (FreeLinearInterval.slot (stemFamily σ r) κ (originalSite l b J) z)=
        H ((P₀).val (StationaryGramSource.LeadingInterval.slot D J z)) :=
    (congrArg (W).val (intervalSlots_slot σ r κ l hσ b J z)).trans
      (intervalSlots_mate σ r κ l hσ b P _)
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h z
    exact ⟨w,(H).injective ((intervalSlots_slot σ r κ l hσ b J w).symm.trans (hw.trans (hm z)))⟩
  · intro h z
    obtain ⟨w,hw⟩:=h z
    exact ⟨w,(intervalSlots_slot σ r κ l hσ b J w).trans ((congrArg H hw).trans (hm z).symm)⟩

 theorem originalSite_raw (J : StationaryGramSource.LeadingInterval.Site (l b))
    (h : StationaryGramSource.LeadingInterval.Closed D J P₀)
    (h' : FreeLinearInterval.Closed (stemFamily σ r) κ (originalSite l b J) W) :
    FreeLinearInterval.raw (stemFamily σ r) κ (originalSite l b J) W h'=
      StationaryGramSource.LeadingInterval.raw D J P₀ h := by
  apply Wick.Pairing.ext
  intro z
  have hh:=FreeLinearInterval.raw_original (stemFamily σ r) κ (originalSite l b J) W h' z
  have hm : (W).val (FreeLinearInterval.slot (stemFamily σ r) κ (originalSite l b J) z)=
      H ((P₀).val (StationaryGramSource.LeadingInterval.slot D J z)) :=
    (congrArg (W).val (intervalSlots_slot σ r κ l hσ b J z)).trans
      (intervalSlots_mate σ r κ l hσ b P _)
  have he:=(H).injective ((intervalSlots_slot σ r κ l hσ b J
    ((FreeLinearInterval.raw (stemFamily σ r) κ (originalSite l b J) W h').val z)).symm.trans (hh.trans hm))
  exact StationaryGramSource.LeadingInterval.slot_injective D J
    (he.trans (StationaryGramSource.LeadingInterval.raw_original D J P₀ h z).symm)

 theorem originalSite_leading_iff (J : StationaryGramSource.LeadingInterval.Site (l b)) :
    FreeLinearInterval.LeadingAt (stemFamily σ r) κ next W X (originalSite l b J)↔
      StationaryGramSource.IntrinsicLeading.Leading D J P₀ := by
  have hc:=originalSite_closed_iff σ r κ l hσ b P J
  have hd (h : StationaryGramSource.LeadingInterval.Closed D J P₀)
      (h' : FreeLinearInterval.Closed (stemFamily σ r) κ (originalSite l b J) W) :
      gramDimensionDeficit (FreeLinearInterval.pattern (stemFamily σ r) κ next (originalSite l b J) W X h')=
        StationaryGramSource.IntrinsicLeading.deficit D J P₀ h := by
    change StationaryGramSource.IntrinsicLeading.rawDeficit
      (FreeLinearInterval.raw (stemFamily σ r) κ (originalSite l b J) W h')=
        StationaryGramSource.IntrinsicLeading.rawDeficit (StationaryGramSource.LeadingInterval.raw D J P₀ h)
    exact congrArg StationaryGramSource.IntrinsicLeading.rawDeficit (originalSite_raw σ r κ l hσ b P J h h')
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩

 theorem noLeadingWalk_iff_original :
    MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) (walkLength r l) P (Sum.inl b) ↔
      ∀J : FreeInterval.LinearSite l,J.1=b→¬FreeLinearInterval.LeadingAt (stemFamily σ r) κ next W X J := by
  constructor
  · intro h J hb hJ
    have hJ' : FreeLinearInterval.LeadingAt (stemFamily σ r) κ next W X
        (originalSite l b (selectedSite l b J hb)) := (originalSite_selectedSite l b J hb).symm ▸ hJ
    exact h (selectedSite l b J hb) ((originalSite_leading_iff σ r κ l hσ b next P X _).mp hJ')
  · intro h J hJ
    exact h (originalSite l b J) rfl ((originalSite_leading_iff σ r κ l hσ b next P X J).mpr hJ)
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.IntrinsicIntervals
