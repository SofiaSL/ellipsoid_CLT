import graph.vertical.root.pair.masked.alternating_resources
import graph.vertical.root.pair.terminal.enumeration_resources
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Nat.Choose.Bounds
import graph.multi.walk.stopped_clean_row_charge
import graph.vertical.root.pair.free.flags_pattern
import graph.vertical.root.pair.geometry.join_slack

/-!
# Profile sum

This module collects the following parts, each in its own section:

- `filtered_profile`: A literal filtered original-mask/fiber count. The mask restriction is on computed noncubic fibers; the complete actual decoder recovers the unchanged original raw word. Weak-composition entropy is bou
- `length_count`: The actual bounded terminal length arrays are counted by adding one slack coordinate. Stars and bars costs only an exponential in the total budget and copy count, with no budget-to-copy-count power.
- `paired_base_reserve`: The exact base reserve on the ACTUAL terminal. Only the genuine terminal's no-singleton row field is used. There is no assertion that continuation costs are invariant under clean insertion.
- `profile_sum`: A finite actual profile-sum bound at one literal combined length. The raw domain is the genuine geometric residual domain; terminal zero-unit members embed by forgetting only their complete run labels
-/

/-! ## `filtered_profile` -/

section

/-! A literal filtered original-mask/fiber count. The mask
restriction is on computed noncubic fibers; the complete actual decoder
recovers the unchanged original raw word. Weak-composition entropy is
bounded exponentially, with only ONE target-address power a. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile.Filtered
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {n : ℕ}
noncomputable local instance filteredEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

noncomputable def maskExceptionCount (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA : ℕ)
    (A : MaskedSeed.ProfileMask τ k l G s M κA) : ℕ:=
  AnchoredSubset.noncubicCount
    (MaskedSeed.angleRow τ k l G A.val.val A.val.property.1) (MaskedSeed.roots τ k l A.val.val)

abbrev GoodMask (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3) (l : Fin n→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ):=
  {A : MaskedSeed.ProfileMask τ k l G s M κA //maskExceptionCount τ k l G s M κA A ≤ E}

abbrev GoodSeed (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3) (l : Fin n→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ):=
  {C : MaskedSeed.KappaSeed τ k l G s M κA //maskExceptionCount τ k l G s M κA C.1 ≤ E}

noncomputable local instance goodMaskFintype (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) :
    Fintype (GoodMask τ k l G s M κA E):=Fintype.ofFinite _
noncomputable local instance goodSeedFintype (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) :
    Fintype (GoodSeed τ k l G s M κA E):=Fintype.ofFinite _

noncomputable def goodSeedEquiv (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) :
    GoodSeed τ k l G s M κA E≃
      (ΣA : GoodMask τ k l G s M κA E,Σj : Fin (s/2+1),
        MaskedSeed.UnionSeed τ k l G A.val.val.val A.val.val.property.1 M
          (MaskedSeed.fullComponents τ k l G s M κA A.val+j.val)) where
  toFun C:=⟨⟨C.val.1,C.property⟩,C.val.2⟩
  invFun C:=⟨⟨C.1.val,C.2⟩,C.1.property⟩
  left_inv C:=by rcases C with ⟨⟨A,j,U⟩,hA⟩;rfl
  right_inv C:=by rcases C with ⟨⟨A,hA⟩,j,U⟩;rfl

noncomputable def seedEnvelope (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) : ℕ:=
  ∑A : GoodMask τ k l G s M κA E,
    (s/2+1)*((Fintype.card (PhysicalRow τ l)-(MaskedSeed.roots τ k l A.val.val.val).card)^M*
      MaskedSeed.kappaAlphabet (MaskedSeed.angleRow τ k l G A.val.val.val A.val.val.property.1)
        (MaskedSeed.roots τ k l A.val.val.val) M κA*
      Nat.card (GlobalSlots (productDegree τ k l))^s)

theorem goodSeed_card_mul_factorial_le (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (hn : 0< n) (s M κA E : ℕ) :
    Nat.card (GoodSeed τ k l G s M κA E)*M.factorial ≤ seedEnvelope τ k l G s M κA E := by
  rw [Nat.card_congr (goodSeedEquiv τ k l G s M κA E),Nat.card_sigma,Finset.sum_mul]
  unfold seedEnvelope
  apply Finset.sum_le_sum
  intro A hA
  rw [Nat.card_sigma,Finset.sum_mul]
  have hroot : 0<(MaskedSeed.roots τ k l A.val.val.val).card := by
    have hr : Fintype.card (Fin n) ≤ (MaskedSeed.roots τ k l A.val.val.val).card := by
      rw [←AnchoredSeed.roots_card τ l]
      exact Finset.card_le_card (original_roots_subset_masked τ k l A.val.val.val)
    simp only [Fintype.card_fin] at hr
    omega
  calc
    _ ≤ ∑j : Fin (s/2+1),
        (Fintype.card (PhysicalRow τ l)-(MaskedSeed.roots τ k l A.val.val.val).card)^M*
          MaskedSeed.kappaAlphabet (MaskedSeed.angleRow τ k l G A.val.val.val A.val.val.property.1)
            (MaskedSeed.roots τ k l A.val.val.val) M κA*
          Nat.card (GlobalSlots (productDegree τ k l))^s := by
      apply Finset.sum_le_sum
      intro j hj
      have hc:=MaskedSeed.unionSeed_card_mul_factorial_le τ k l G A.val.val.val
        A.val.val.property.1 hroot M (MaskedSeed.fullComponents τ k l G s M κA A.val+j.val)
      have ha:=MaskedSeed.alphabet_le_kappa
        (MaskedSeed.angleRow τ k l G A.val.val.val A.val.val.property.1)
        (MaskedSeed.roots τ k l A.val.val.val) M κA
        (MaskedSeed.fullComponents τ k l G s M κA A.val)
        (MaskedSeed.fullComponents τ k l G s M κA A.val+j.val) hroot
        (MaskedSeed.profileMask_identity τ k l G s M κA A.val) (by omega)
      have hp:=(congrArg (fun z : ℕ=>Nat.card (GlobalSlots (productDegree τ k l))^z)
        A.val.val.property.2).le
      exact hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hp)
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

abbrev GoodFamily (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3) (l : Fin n→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) (hn : 0< n) (r c a : ℕ):=
  ΣC : GoodSeed τ k l G s M κA E,Fiber τ k l G s M κA C.val hn r c a

theorem fiber_card_le_exp (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3) (l : Fin n→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κA : ℕ)
    (C : MaskedSeed.KappaSeed τ k l G s M κA) (hn : 0< n) (r c a : ℕ) :
    Nat.card (Fiber τ k l G s M κA C hn r c a) ≤ 
      Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*2^(r+c+a) := by
  have hc:=fiber_card_le τ k l G s M κA C hn r c a
  have hb : (r+c+a-1).choose a ≤ 2^(r+c+a) :=
    (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num : 0<(2 : ℕ)) (Nat.sub_le _ _))
  exact hc.trans (Nat.mul_le_mul_left _ hb)

theorem goodFamily_card_le (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3) (l : Fin n→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) (hn : 0< n) (r c a : ℕ) :
    Nat.card (GoodFamily τ k l G s M κA E hn r c a) ≤ 
      Nat.card (GoodSeed τ k l G s M κA E)*
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*2^(r+c+a) := by
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑C : GoodSeed τ k l G s M κA E,
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*2^(r+c+a) := by
      apply Finset.sum_le_sum
      intro C hC
      exact fiber_card_le_exp τ k l G s M κA C.val hn r c a
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card,Nat.cast_id,Nat.mul_assoc]

theorem goodFamily_card_mul_factorial_le (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) (hn : 0< n) (r c a : ℕ) :
    Nat.card (GoodFamily τ k l G s M κA E hn r c a)*M.factorial ≤ 
      seedEnvelope τ k l G s M κA E*
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*2^(r+c+a) := by
  have hc:=Nat.mul_le_mul_right M.factorial (goodFamily_card_le τ k l G s M κA E hn r c a)
  have hs:=goodSeed_card_mul_factorial_le τ k l G hn s M κA E
  calc
    _ ≤ (Nat.card (GoodSeed τ k l G s M κA E)*
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*2^(r+c+a))*M.factorial := hc
    _=(Nat.card (GoodSeed τ k l G s M κA E)*M.factorial)*
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*2^(r+c+a) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile.Filtered

end

/-! ## `length_count` -/

section

/-! The actual bounded terminal length arrays are counted by adding one
slack coordinate. Stars and bars costs only an exponential in the total
budget and copy count, with no budget-to-copy-count power. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
variable {q : ℕ}

noncomputable def boundedLengthSymCode (b : ℕ) (L : BoundedLengths (q:=q) b) :
    Sym (Option (Fin (2*q) ⊕ Fin (2*q))) b :=
  (Sym.equivNatSumOfFintype (Option (Fin (2*q) ⊕ Fin (2*q))) b).symm
    ⟨(fun j => match j with
      | none => b - ∑ k, L.val k
      | some k => L.val k), by
      simp only [Fintype.sum_option]
      exact Nat.sub_add_cancel L.property⟩

theorem boundedLengthSymCode_injective (b : ℕ) :
    Function.Injective (boundedLengthSymCode (q:=q) b) := by
  intro L M hLM
  apply Subtype.ext
  funext j
  have he := congrArg (Sym.equivNatSumOfFintype (Option (Fin (2*q) ⊕ Fin (2*q))) b) hLM
  simp only [boundedLengthSymCode, Equiv.apply_symm_apply] at he
  exact congrFun (congrArg Subtype.val he) (some j)

theorem boundedLengths_card_le_choose (b : ℕ) :
    Nat.card (BoundedLengths (q:=q) b) ≤ (b+4*q).choose b := by
  calc
    _ ≤ Nat.card (Sym (Option (Fin (2*q) ⊕ Fin (2*q))) b) :=
      Nat.card_le_card_of_injective (boundedLengthSymCode (q:=q) b)
        (boundedLengthSymCode_injective b)
    _ = _ := by
      rw [Sym.natCard_sym_eq_choose]
      simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      congr 1
      omega

theorem boundedLengths_card_le_two_pow (b : ℕ) :
    Nat.card (BoundedLengths (q:=q) b) ≤ 2^(b+4*q) :=
  (boundedLengths_card_le_choose b).trans (Nat.choose_le_two_pow (b+4*q) b)

theorem boundedLengths_card_real_le_two_pow (b : ℕ) :
    (Nat.card (BoundedLengths (q:=q) b) : ℝ) ≤ (2 : ℝ)^(b+4*q) := by
  exact_mod_cast boundedLengths_card_le_two_pow (q:=q) b
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `paired_base_reserve` -/

section

/-! The exact base reserve on the ACTUAL terminal. Only the genuine
terminal's no-singleton row field is used. There is no assertion that
continuation costs are invariant under clean insertion. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
noncomputable local instance pairedBaseQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)

 theorem compact_physical_row_card (L : Fin K⊕Fin K→ℕ) :
    Fintype.card (MultiWalkSource.Row (SourceRows σ) (Fin K⊕Fin K) L)=
      (∑b : Fin K,(σ b).squares)+(∑j,L j)+2*K := by
  change Fintype.card ((Σb : Fin K,Fin (σ b).squares) ⊕
    (Σj : Fin K⊕Fin K,Fin (L j+1)))=_
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  omega

 theorem noSingletonRows_quotientSingletonClasses (L : Fin K⊕Fin K→ℕ)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (hrows : NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ) L P) :
    quotientSingletonClasses (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨v,hv⟩:=Quotient.exists_rep q
  have hh:=rowSupport_card_ge_two_of_noSingleton (retainedDegree σ κ)
    (retainedAttachment σ) L P hrows v
  rw [hv] at hh
  have hone:=(Finset.mem_filter.mp hq).2
  omega

 theorem compact_noSingleton_row_ledger (L : Fin K⊕Fin K→ℕ)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (hrows : NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ) L P) :
    2*rowClassCountAt σ κ L P+
      quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)=
      (∑b : Fin K,(σ b).squares)+(∑j,L j)+2*K := by
  have hh:=quotientContinuationCost_identity
    (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)
  rw [noSingletonRows_quotientSingletonClasses σ κ L P hrows,
    Finset.card_empty,add_zero,compact_physical_row_card σ L] at hh
  change _+2*rowClassCountAt σ κ L P=_ at hh
  omega

variable (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)

noncomputable def terminalRowContinuation : ℕ:=
  quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
    (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw)

 theorem terminal_row_dimension_ledger :
    2*rowClassCountAt σ κ (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw+
      terminalRowContinuation σ κ X=
      (∑b : Fin K,(σ b).squares)+(∑j,(cleanStreamEquiv X).1.val.length j)+2*K :=
  compact_noSingleton_row_ledger σ κ (cleanStreamEquiv X).1.val.length
    (cleanStreamEquiv X).1.val.raw (cleanStreamEquiv X).1.val.rows

variable (next : Fin K→ Fin K) (H : Finset (IntrinsicUnit X))

 theorem terminalRetained_paired_base_ledger
    (c : TerminalRetainedSourceRowCodes σ κ next X H) :
    2*Nat.card (Quotient (terminal c))+terminalRowContinuation σ κ X+2*rank c=
      (∑b : Fin K,(σ b).squares)+(∑j,(cleanStreamEquiv X).1.val.length j)+2*K+2*H.card := by
  have ht:=terminal_row_dimension_ledger σ κ X
  have hc:=terminalRetainedRow_card_add_rank σ κ next X H c
  omega

noncomputable def terminalRetainedBaseReserve
    (c : TerminalRetainedSourceRowCodes σ κ next X H) : ℤ:=
  ((∑b : Fin K,(σ b).squares : ℕ) : ℤ)+2*(K : ℤ)+2*(H.card : ℤ)-
    (terminalRowContinuation σ κ X : ℤ)-2*(rank c : ℤ)

 theorem terminalRetained_double_row_eq_base_reserve
    (c : TerminalRetainedSourceRowCodes σ κ next X H) :
    2*(Nat.card (Quotient (terminal c)) : ℤ)=
      ((∑j,(cleanStreamEquiv X).1.val.length j : ℕ) : ℤ)+
        terminalRetainedBaseReserve σ κ X next H c := by
  have hh:=terminalRetained_paired_base_ledger σ κ X next H c
  unfold terminalRetainedBaseReserve
  omega

/-- This is an exact signed-integer exponent split. The SINGLE Gaussian
color weight only has half this base degree; no unweighted response
estimate or full-base funding claim is hidden in this equality. -/
 theorem terminalRetained_squared_aspect_split
    (c : TerminalRetainedSourceRowCodes σ κ next X H) (β : ℝ) (hβ : β≠0) :
    (β^Nat.card (Quotient (terminal c)))^2=
      β^(∑j,(cleanStreamEquiv X).1.val.length j)*
        β^(terminalRetainedBaseReserve σ κ X next H c) := by
  have he:=terminalRetained_double_row_eq_base_reserve σ κ X next H c
  have heNat : ((Nat.card (Quotient (terminal c))*2 : ℕ) : ℤ)=
      2*(Nat.card (Quotient (terminal c)) : ℤ):=by omega
  calc
    _=β^(Nat.card (Quotient (terminal c))*2):=(pow_mul β _ _).symm
    _=β^((Nat.card (Quotient (terminal c))*2 : ℕ) : ℤ):=(zpow_natCast β _).symm
    _=_:=by rw [heNat,he,zpow_add₀ hβ,zpow_natCast]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `profile_sum` -/

section

/-! A finite actual profile-sum bound at one literal combined
length. The raw domain is the genuine geometric residual domain; terminal
zero-unit members embed by forgetting only their complete run labels. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open RootPairTrace MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
open RootPairTrace.MaskedAlternating.Profile
open MatchingEdges.AlternatingSlots MatchingEdges.AlternatingSlots.Canonical
open MatchingEdges.AlternatingSlots.Canonical.WholeComponent
variable {q : ℕ}

abbrev RawLayerAt (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (h : ℕ):=
  {P : MultiWalkSource.RawPairing (retainedDegree σ κ) L //
    NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ) L P ∧
    StructurallyAdmissibleAt σ κ L nextIndex P ∧
    AllNoLeading (retainedDegree σ κ) L P ∧
    classDeficitAt σ κ L nextIndex P ≤ (q : ℤ)+(h : ℤ)}

noncomputable local instance rawLayerFintype (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (h : ℕ) : Fintype (RawLayerAt σ κ L h):=Fintype.ofFinite _

noncomputable def terminalRawAt {N : ℕ} (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (h : ℕ) (T : TerminalLayer σ κ h N) : RawLayerAt σ κ T.val.length h:=
  ⟨T.val.raw,T.val.rows,T.property.2.1.1,T.property.2.1.2,T.property.2.2⟩

private theorem rawLengthCast_injective {F I : Type} (d : F→ℕ)
    {l k : I→ℕ} (he : l=k) : Function.Injective (rawLengthCast d he) := by
  cases he
  intro P U hPU
  exact hPU

theorem originalProfileRaw_injective (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) :
    Function.Injective (originalProfileRaw σ κ L hσ) := by
  intro P U hPU
  have hp:=(rawPairingEquiv σ (sourceProfile L) κ (gramProfile L) hσ).injective hPU
  exact rawLengthCast_injective (retainedDegree σ κ) (combinedLength_eq L).symm hp

variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

noncomputable def layerPattern (P : RawLayerAt σ κ L h) :
    Pattern (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (actualMaskSize (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val))
      (actualAddedSize (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val))
      (actualAnchorCost (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)) := by
  let Y:=originalProfileNumeric σ κ L hσ P.val P.property.2.1
  have hp : NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ)
      (walkLength (sourceProfile L) (gramProfile L)) (profileRaw σ κ L P.val):=
    (noSingletonRows_lengthCast_iff (retainedDegree σ κ) (retainedAttachment σ)
      (combinedLength_eq L).symm P.val).mpr P.property.1
  have hf:=(noSingletonRows_iff_original_freeFlags σ (sourceProfile L) κ (gramProfile L)
    hσ nextIndex (profileRaw σ κ L P.val) Y).mp hp
  exact sameRawPattern (stemFamily σ (sourceProfile L)) κ (gramProfile L) nextIndex
    (originalProfileRaw σ κ L hσ P.val) Y (stemFamilySourceGeometry σ (sourceProfile L) hσ) hf

noncomputable def layerSize (P : RawLayerAt σ κ L h) : ℕ:=
  actualMaskSize (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)
noncomputable def layerAdded (P : RawLayerAt σ κ L h) : ℕ:=
  actualAddedSize (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)
noncomputable def layerAnchor (P : RawLayerAt σ κ L h) : ℕ:=
  actualAnchorCost (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)

noncomputable def layerSeed (P : RawLayerAt σ κ L h) :
    MaskedSeed.KappaSeed (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P):=
  code (stemFamily σ (sourceProfile L)) κ (gramProfile L) (stemFamilySourceGeometry σ (sourceProfile L) hσ)
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    (layerPattern σ κ L hσ h P)

theorem layerSeed_noncubic_le (hq : 0< q) (P : RawLayerAt σ κ L h) :
    Filtered.maskExceptionCount (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
      (layerSeed σ κ L hσ h P).1 ≤ 22*h := by
  have hc:=MaskedSeed.actual_noncubicCount_le_twenty_two_excess
    (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)
    (originalProfileNumeric σ κ L hσ P.val P.property.2.1) hq
  have hd:=P.property.2.2.2
  rw [classDeficitAt_eq_originalProfileRaw σ κ L hσ P.val nextIndex] at hd
  change AnchoredSubset.noncubicCount
      (MaskedSeed.angleRow (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (stemFamilySourceGeometry σ (sourceProfile L) hσ)
        (MaskedSeed.actualMask (stemFamily σ (sourceProfile L)) κ (gramProfile L)
          (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val))
        (MaskedSeed.actual_mask_angular_closed (stemFamily σ (sourceProfile L)) κ (gramProfile L)
          (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)))
      (MaskedSeed.roots (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (MaskedSeed.actualMask (stemFamily σ (sourceProfile L)) κ (gramProfile L)
          (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val))) ≤ 22*h
  have hi : ((AnchoredSubset.noncubicCount
      (MaskedSeed.angleRow (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (stemFamilySourceGeometry σ (sourceProfile L) hσ)
        (MaskedSeed.actualMask (stemFamily σ (sourceProfile L)) κ (gramProfile L)
          (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val))
        (MaskedSeed.actual_mask_angular_closed (stemFamily σ (sourceProfile L)) κ (gramProfile L)
          (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)))
      (MaskedSeed.roots (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (MaskedSeed.actualMask (stemFamily σ (sourceProfile L)) κ (gramProfile L)
          (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)))) : ℤ) ≤ 
        ((22*h : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hi

theorem layerSize_le (hq : 0< q) (P : RawLayerAt σ κ L h) :
    layerSize σ κ L hσ h P ≤ 20*h := by
  have hc:=large_pair_slots_card_le_twenty_excess
    (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) (originalProfileRaw σ κ L hσ P.val)
    (originalProfileNumeric σ κ L hσ P.val P.property.2.1) hq
  have hd:=P.property.2.2.2
  rw [classDeficitAt_eq_originalProfileRaw σ κ L hσ P.val nextIndex] at hd
  have hi : (layerSize σ κ L hσ h P : ℤ) ≤ ((20*h : ℕ) : ℤ) := by
    change ((largePairSlots
      (rawSlotMatching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (originalProfileRaw σ κ L hσ P.val))
      (matching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (stemFamilySourceGeometry σ (sourceProfile L) hσ))).card : ℤ) ≤ _
    push_cast
    omega
  exact_mod_cast hi

noncomputable def layerRows (hq : 0< q) (P : RawLayerAt σ κ L h) : ℕ:=
  (rowControls (wholeRun
    (datum (stemFamily σ (sourceProfile L)) κ (gramProfile L) (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P) (layerSeed σ κ L hσ h P))
    (covered (stemFamily σ (sourceProfile L)) κ (gramProfile L) (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
      (layerSeed σ κ L hσ h P) (by omega : 0<2*q))
    (rawSlotMatching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P.val)))).length

noncomputable def layerCircles (hq : 0< q) (P : RawLayerAt σ κ L h) : ℕ:=
  (circleLengths (wholeRun
    (datum (stemFamily σ (sourceProfile L)) κ (gramProfile L) (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P) (layerSeed σ κ L hσ h P))
    (covered (stemFamily σ (sourceProfile L)) κ (gramProfile L) (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
      (layerSeed σ κ L hσ h P) (by omega : 0<2*q))
    (rawSlotMatching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P.val)))).length

noncomputable def layerAddresses (hq : 0< q) (P : RawLayerAt σ κ L h) : ℕ:=
  profileAddressCount (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ)
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    (by omega : 0<2*q) (layerPattern σ κ L hσ h P)

noncomputable def layerGoodFamily (hq : 0< q) (P : RawLayerAt σ κ L h) :
    Filtered.GoodFamily (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ)
      (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P) (22*h)
      (by omega : 0<2*q) (layerRows σ κ L hσ h hq P) (layerCircles σ κ L hσ h hq P)
      (layerAddresses σ κ L hσ h hq P) := by
  let V:=layerPattern σ κ L hσ h P
  refine ⟨⟨layerSeed σ κ L hσ h P,layerSeed_noncubic_le σ κ L hσ h hq P⟩,
    ⟨V,rfl,?_,rfl,rfl,rfl⟩⟩
  have ht:=RootPairTrace.MaskedAlternating.actualCode_anchoredState (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) V.raw V.noCommon V.rows
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    V.maskCard V.added V.continuation
  exact congrArg (fun s : Finset (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L)))×
    List (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L)))=>s.2.length) ht

structure Index where
  mask : ℕ
  added : ℕ
  anchored : ℕ
  rows : ℕ
  circles : ℕ
  addresses : ℕ
  deriving DecidableEq

noncomputable def actualIndex (hq : 0< q) (P : RawLayerAt σ κ L h) : Index:=
  ⟨layerSize σ κ L hσ h P,layerAdded σ κ L hσ h P,layerAnchor σ κ L hσ h P,
    layerRows σ κ L hσ h hq P,layerCircles σ κ L hσ h hq P,layerAddresses σ κ L hσ h hq P⟩

abbrev ProfileFiber (hq : 0< q) (v : Index):=
  {P : RawLayerAt σ κ L h //actualIndex σ κ L hσ h hq P=v}

noncomputable def profileFamilyCode (hq : 0< q) (v : Index) (X : ProfileFiber σ κ L hσ h hq v) :
    Filtered.GoodFamily (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)
      (by omega : 0<2*q) v.rows v.circles v.addresses := by
  rcases X with ⟨P,hP⟩
  cases hP
  exact layerGoodFamily σ κ L hσ h hq P

theorem profileFamilyCode_raw (hq : 0< q) (v : Index) (X : ProfileFiber σ κ L hσ h hq v) :
    (profileFamilyCode σ κ L hσ h hq v X).2.val.raw=originalProfileRaw σ κ L hσ X.val.val := by
  rcases X with ⟨P,hP⟩
  cases hP
  rfl

theorem profileFamilyCode_injective (hq : 0< q) (v : Index) :
    Function.Injective (profileFamilyCode σ κ L hσ h hq v) := by
  intro X Y he
  apply Subtype.ext
  apply Subtype.ext
  apply originalProfileRaw_injective σ κ L hσ
  have hr:=congrArg (fun C : Filtered.GoodFamily (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)
      (by omega : 0<2*q) v.rows v.circles v.addresses=>C.2.val.raw) he
  exact (profileFamilyCode_raw σ κ L hσ h hq v X).symm.trans
    (hr.trans (profileFamilyCode_raw σ κ L hσ h hq v Y))

noncomputable def profileNumerator (v : Index) : ℕ:=
  Filtered.seedEnvelope (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)*
    Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L)))^v.addresses*
    2^v.rows*2^(v.rows+v.circles+v.addresses)

theorem profileFiber_card_mul_factorial_le (hq : 0< q) (v : Index) :
    Nat.card (ProfileFiber σ κ L hσ h hq v)*v.added.factorial ≤ profileNumerator σ κ L hσ h v := by
  have hi:=Nat.card_le_card_of_injective (profileFamilyCode σ κ L hσ h hq v)
    (profileFamilyCode_injective σ κ L hσ h hq v)
  exact (Nat.mul_le_mul_right _ hi).trans
    (Filtered.goodFamily_card_mul_factorial_le (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)
      (by omega : 0<2*q) v.rows v.circles v.addresses)

noncomputable def actualProfiles (hq : 0< q) : Finset Index:=
  Finset.univ.image (actualIndex σ κ L hσ h hq)

theorem actualProfiles_mask_le (hq : 0< q) (v : Index)
    (hv : v∈actualProfiles σ κ L hσ h hq) : v.mask ≤ 20*h := by
  obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
  exact layerSize_le σ κ L hσ h hq P

noncomputable def actualProfileEquiv (hq : 0< q) :
    RawLayerAt σ κ L h≃Σv : actualProfiles σ κ L hσ h hq,ProfileFiber σ κ L hσ h hq v.val where
  toFun P:=⟨⟨actualIndex σ κ L hσ h hq P,
    Finset.mem_image.mpr ⟨P,Finset.mem_univ _,rfl⟩⟩,⟨P,rfl⟩⟩
  invFun X:=X.2.val
  left_inv P:=rfl
  right_inv X:=by
    rcases X with ⟨⟨v,hv⟩,P,hP⟩
    cases hP
    rfl

/-- The first actual counting bound is a literal FINITE profile sum.
Every mask in seedEnvelope has computed noncubic count<=22h. No aggregate
cardinality oracle or collision-modified raw skeleton occurs. -/
theorem rawLayer_card_le_profile_sum (hq : 0< q) :
    (Nat.card (RawLayerAt σ κ L h) : ℝ) ≤ 
      ∑v : actualProfiles σ κ L hσ h hq,
        (profileNumerator σ κ L hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) := by
  have he : Nat.card (RawLayerAt σ κ L h)=
      ∑v : actualProfiles σ κ L hσ h hq,Nat.card (ProfileFiber σ κ L hσ h hq v.val) := by
    rw [Nat.card_congr (actualProfileEquiv σ κ L hσ h hq),Nat.card_sigma]
  calc
    _=∑v : actualProfiles σ κ L hσ h hq,(Nat.card (ProfileFiber σ κ L hσ h hq v.val) : ℝ) := by
      exact_mod_cast he
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos v.val.added :
        (0 : ℝ)<(v.val.added.factorial : ℝ))).mpr
      exact_mod_cast profileFiber_card_mul_factorial_le σ κ L hσ h hq v.val

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
