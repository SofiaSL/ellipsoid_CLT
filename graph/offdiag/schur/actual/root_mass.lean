import graph.offdiag.schur.leading
import graph.linear_interval_one_gap

/-!
# Root mass

This module collects the following parts, each in its own section:

- `interval_transport`: Literal original-slot transport of a closed/leading interval inside an actual copy. The auxiliary embedding is used only with proved raw mate and interval slot identities in concrete surgery applicati
- `gap_no_leading`: Retention of actual leading intervals when a genuine mate crossing excludes a selected edge on either side of an original-slot insertion. Concrete applications prove every exclusion from their actual 
- `root_mass`: The actual Schur numerical root mass with its physical Gaussian normalization, independent of a selected copy chart.
-/

/-! ## `interval_transport` -/

section

/-! Literal original-slot transport of a closed/leading interval inside
an actual copy. The auxiliary embedding is used only with proved raw
mate and interval slot identities in concrete surgery applications. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I]

noncomputable def actualIntervalOldSlots (τ : I→ FramedShape) (l L : I→ℕ) (s : I→ Fin 2) (c c' : I)
    (H : GlobalSlots (sectorDegree τ l s)↪GlobalSlots (sectorDegree τ L s)) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s c) (l c))↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ L s c') (L c')) :=
  (actualCopySlots τ l s c).toEmbedding.trans (H.trans (actualCopySlots τ L s c').symm.toEmbedding)

 omit [Fintype I] in
 theorem actualIntervalOldSlots_original (τ : I→ FramedShape) (l L : I→ℕ) (s : I→ Fin 2) (c c' : I)
    (H : GlobalSlots (sectorDegree τ l s)↪GlobalSlots (sectorDegree τ L s))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s c) (l c))) :
    actualCopySlots τ L s c' (actualIntervalOldSlots τ l L s c c' H z)=
      H (actualCopySlots τ l s c z) := (actualCopySlots τ L s c').apply_symm_apply _

 omit [Fintype I] in
 theorem actualIntervalOldSlots_mate (τ : I→ FramedShape) (l L : I→ℕ) (s : I→ Fin 2) (c c' : I)
    (H : GlobalSlots (sectorDegree τ l s)↪GlobalSlots (sectorDegree τ L s))
    (P : RawPairing τ l s) (Q : RawPairing τ L s)
    (hm : ∀z,Q.val (H z)=H (P.val z))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s c) (l c))) :
    ((actualCopyRawEquiv τ L s c').symm Q).val (actualIntervalOldSlots τ l L s c c' H z)=
      actualIntervalOldSlots τ l L s c c' H (((actualCopyRawEquiv τ l s c).symm P).val z) := by
  apply (actualCopySlots τ L s c').injective
  exact (actualCopyRaw_mate τ L s c' Q _).symm.trans
    ((congrArg Q.val (actualIntervalOldSlots_original τ l L s c c' H z)).trans
      ((hm _).trans ((congrArg H (actualCopyRaw_mate τ l s c P z)).trans
        (actualIntervalOldSlots_original τ l L s c c' H _).symm)))

 omit [Fintype I] in
 theorem actualInterval_leading_iff (τ : I→ FramedShape) (l L : I→ℕ) (s : I→ Fin 2) (c c' : I)
    (P : RawPairing τ l s) (Q : RawPairing τ L s)
    (H : GlobalSlots (sectorDegree τ l s)↪GlobalSlots (sectorDegree τ L s))
    (J : Site (l c)) (K : Site (L c')) (hL : K.length=J.length)
    (hslot : ∀z,actualGramSlot τ L s c' (edge K z.1.1) z.1.2=
      H (actualGramSlot τ l s c (edge J (gramWickSlotLengthCast hL z).1.1)
        (gramWickSlotLengthCast hL z).1.2))
    (hm : ∀z,Q.val (H z)=H (P.val z))
    (hp : ActualCopyProper τ l s P c) (hp' : ActualCopyProper τ L s Q c') :
    ActualCopyLeading τ L s Q c' hp' K↔ActualCopyLeading τ l s P c hp J := by
  apply embedded_leading_iff _ _ _ _ _ _ J K _ _
    (actualIntervalOldSlots τ l L s c c' H) hL _
    (actualIntervalOldSlots_mate τ l L s c c' H P Q hm) hp hp'
  intro z
  apply (actualCopySlots τ L s c').injective
  rw [actualCopySlots_interval,actualIntervalOldSlots_original,actualCopySlots_interval]
  exact hslot z

 omit [Fintype I] in
/-- An actual closed interval's original mates stay in that same copy. -/
 theorem actualCopyClosed_mate_in_copy (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (c : I) (J : Site (l c))
    (hJ : Closed (retainedDegree τ l s c) J ((actualCopyRawEquiv τ l s c).symm P))
    (i : Fin J.length) (u : Fin 4) :
    ∃j : Fin J.length,∃v : Fin 4,
      P.val (actualGramSlot τ l s c (edge J i) u)=actualGramSlot τ l s c (edge J j) v := by
  let z : GramWickSlot J.length:=⟨(i,u),0⟩
  obtain ⟨w,hw⟩:=hJ z
  refine ⟨w.1.1,w.1.2,?_⟩
  have hh:=congrArg (actualCopySlots τ l s c) hw
  rw [actualCopySlots_interval] at hh
  have hm:=actualCopyRaw_mate τ l s c P (slot (retainedDegree τ l s c) J z)
  rw [actualCopySlots_interval] at hm
  exact hm.trans hh.symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `gap_no_leading` -/

section

/-! Retention of actual leading intervals when a genuine mate crossing
excludes a selected edge on either side of an original-slot insertion.
Concrete applications prove every exclusion from their actual raw mates. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I]

private theorem gapSiteLengthCast_length {n N : ℕ} (h : n=N) (J : Site n) :
    (siteLengthCast h J).length=J.length := by cases h;rfl

 omit [Fintype I] in
 theorem actualGap_noLeading_iff (τ : I→ FramedShape) (l L : I→ℕ) (s : I→ Fin 2) (c : I)
    (P : RawPairing τ l s) (Q : RawPairing τ L s)
    (H : GlobalSlots (sectorDegree τ l s)↪GlobalSlots (sectorDegree τ L s))
    (hlen : L c=l c+1) (p : Fin (l c+1))
    (hm : ∀z,Q.val (H z)=H (P.val z))
    (hg : ∀(e : Fin (l c)) (u : Fin 4),H (actualGramSlot τ l s c e u)=
      actualGramSlot τ L s c (Fin.cast hlen.symm (p.succAbove e)) u)
    (hOld : ∀(J : Site (l c)),Closed (retainedDegree τ l s c) J ((actualCopyRawEquiv τ l s c).symm P)→
      J.stop≤ p.val ∨ p.val≤ J.start)
    (hNew : ∀(K : Site (L c)),Closed (retainedDegree τ L s c) K ((actualCopyRawEquiv τ L s c).symm Q)→
      ¬(K.start≤ p.val ∧ p.val< K.stop))
    (hp : ActualCopyProper τ l s P c) (hp' : ActualCopyProper τ L s Q c) :
    ActualCopyNoLeading τ L s Q c hp'↔ActualCopyNoLeading τ l s P c hp := by
  constructor
  · intro hno J hJ
    let ho:=hOld J hJ.1
    let K0:=liftSiteAway p J ho
    let K:=siteLengthCast hlen.symm K0
    have hc : K.length=K0.length:=gapSiteLengthCast_length hlen.symm K0
    have hL : K.length=J.length:=hc.trans (liftSiteAway_length p J ho)
    apply hno K
    apply (actualInterval_leading_iff τ l L s c c P Q H J K hL _ hm hp hp').mpr hJ
    intro z
    let w:=gramWickSlotLengthCast hL z
    have hew : Fin.cast (liftSiteAway_length p J ho) (Fin.cast hc z.1.1)=w.1.1 := by
      apply Fin.ext
      simpa only [Fin.val_cast] using (gramWickSlotLengthCast_edge_val hL z).symm
    have he0:=liftSiteAway_edge p J ho (Fin.cast hc z.1.1)
    rw [hew] at he0
    have he : edge K z.1.1=Fin.cast hlen.symm (p.succAbove (edge J w.1.1)) := by
      apply Fin.ext
      change K.start+z.1.1.val=(p.succAbove (edge J w.1.1)).val
      have hs : K.start=K0.start:=siteLengthCast_start hlen.symm K0
      rw [hs]
      have hh:=congrArg Fin.val he0
      simpa only [Fin.val_cast,edge] using hh
    rw [hg]
    exact congrArg₂ (actualGramSlot τ L s c) he (gramWickSlotLengthCast_port hL z).symm
  · intro hno K hK
    let K0:=siteLengthCast hlen K
    have hc : K0.length=K.length:=gapSiteLengthCast_length hlen K
    have hn : ¬(K0.start≤ p.val ∧ p.val< K0.stop) := by
      simpa only [K0,siteLengthCast_start,siteLengthCast_stop] using hNew K hK.1
    let J:=lowerSiteAway p K0 hn
    have hL : K.length=J.length:=hc.symm.trans (lowerSiteAway_length p K0 hn).symm
    apply hno J
    apply (actualInterval_leading_iff τ l L s c c P Q H J K hL _ hm hp hp').mp hK
    intro z
    let w:=gramWickSlotLengthCast hL z
    let i : Fin K0.length:=Fin.cast hc.symm z.1.1
    have hew : Fin.cast (lowerSiteAway_length p K0 hn).symm i=w.1.1 := by
      apply Fin.ext
      simpa only [i,Fin.val_cast] using (gramWickSlotLengthCast_edge_val hL z).symm
    have he0:=lowerSiteAway_edge p K0 hn i
    rw [hew] at he0
    have he : edge K z.1.1=Fin.cast hlen.symm (p.succAbove (edge J w.1.1)) := by
      apply Fin.ext
      change K.start+z.1.1.val=(p.succAbove (edge J w.1.1)).val
      have hh:=congrArg Fin.val he0
      change (p.succAbove (edge J w.1.1)).val=K0.start+i.val at hh
      have hs : K0.start=K.start:=siteLengthCast_start hlen K
      rw [hs] at hh
      simpa only [i,Fin.val_cast] using hh.symm
    rw [hg]
    exact congrArg₂ (actualGramSlot τ L s c) he (gramWickSlotLengthCast_port hL z).symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `root_mass` -/

section

/-! The actual Schur numerical root mass with its physical Gaussian
normalization, independent of a selected copy chart. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance fullActualRawFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) :
    Fintype (RawPairing τ l s):=Fintype.ofFinite _

noncomputable local instance actualMassRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

noncomputable def actualSignedRootMass (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) : ℝ:=
  (∑X : GeneratedLabels τ l s P d m,∏c : I,
    schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
      (d : ℝ)⁻¹^(2*Nat.card (Row τ l))

 theorem nativeSignedRootMass_eq_actualSignedRootMass (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind=
      actualSignedRootMass (m:=m) τ (setLength l b n) s (rawPairingEquiv τ l s b n P) kind:=
  nativeSignedRootMass_physical_normalization τ l s b n P kind

 theorem actualSignedRootMass_lengthCast (τ : I → FramedShape) (s : I → Fin 2)
    {l L : I → ℕ} (h : l=L) (P : RawPairing τ l s)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    actualSignedRootMass (m:=m) τ L s (actualRawLengthEquiv τ s h P) kind=
      actualSignedRootMass (m:=m) τ l s P kind:=by cases h;rfl

 theorem sum_actualSignedRootMass_stationaryChart (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (w : RawPairing τ (setLength l b n) s → ℝ) :
    (∑P : RawPairing τ (setLength l b n) s,w P*actualSignedRootMass (m:=m) τ (setLength l b n) s P kind)=
    ∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n,
      w (rawPairingEquiv τ l s b n P)*
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind:=by
  let : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  let : Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n):=Fintype.ofFinite _
  have h:=(rawPairingEquiv τ l s b n).sum_comp
    (fun P=>w P*actualSignedRootMass (m:=m) τ (setLength l b n) s P kind)
  rw [←h]
  apply Finset.sum_congr rfl
  intro P _
  rw [nativeSignedRootMass_eq_actualSignedRootMass]

 theorem sum_actualSignedRootMass_canonicalChart (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (w : RawPairing τ l s → ℝ) :
    (∑P : RawPairing τ l s,w P*actualSignedRootMass (m:=m) τ l s P kind)=
    ∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) (l b),
      w (actualCopyRawEquiv τ l s b P)*
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) (l b) P kind:=by
  let : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) (l b)):=
    Finite.of_equiv (RawPairing τ l s) (actualCopyRawEquiv τ l s b).symm
  let : Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) (l b)):=Fintype.ofFinite _
  have h:=(actualCopyRawEquiv τ l s b).sum_comp
    (fun P=>w P*actualSignedRootMass (m:=m) τ l s P kind)
  rw [←h]
  apply Finset.sum_congr rfl
  intro P _
  rw [nativeSignedRootMass_eq_actualSignedRootMass]
  congr 1
  exact actualSignedRootMass_lengthCast τ s (setLength_restore l b) _ kind

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
