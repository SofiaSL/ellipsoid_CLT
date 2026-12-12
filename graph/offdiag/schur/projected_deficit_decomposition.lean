import linalg.duality
import graph.offdiag.tracefree.diagonal
import graph.offdiag.schur.nonboundary_gram_anchor
import graph.offdiag.schur.projected_label_bound

/-!
# Projected deficit decomposition

This module collects the following parts, each in its own section:

- `coarse_spectral_bounds`: Coarse constant spectral bounds from the actual H₂ coordinate Gram
- `projected_deficit_decomposition`: Exact projected-source and free-Euler dimension decomposition
-/

/-! ## `coarse_spectral_bounds` -/

section

/-! # Coarse constant spectral bounds from the actual H₂ coordinate Gram

An actual bound on the small centered-square covariance controls the
trace-free feature correction and the centered diagonal Schur channel.
These are deterministic transfers, not an MP-window assumption for either
the full or trace-free sample Gram.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse

variable {d m : ℕ}

/-- The feature correction is exactly the actual coordinate Gram. -/
theorem traceFreeDiagonalFeatureGram_eq_coordinates_mul_transpose
    (v : Fin m → Fin d → ℝ) :
    traceFreeDiagonalFeatureGram v=traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ := by
  ext i j
  rfl

theorem norm_traceFreeDiagonalFeatureGram_le_centeredSquareGram (hd : d≠0)
    (v : Fin m → Fin d → ℝ) :
    ‖traceFreeDiagonalFeatureGram v‖≤
      ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ := by
  rw [traceFreeDiagonalFeatureGram_eq_coordinates_mul_transpose]
  calc
    _ ≤ ‖traceFreeDiagonalCoordinates v‖*‖(traceFreeDiagonalCoordinates v)ᵀ‖ :=
      Matrix.l2_opNorm_mul _ _
    _ = ‖traceFreeDiagonalCoordinates v‖^2 := by rw [realMatrix_l2_opNorm_transpose];ring
    _ ≤ ‖centeredSquareCoordinates v‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (traceFreeDiagonalCoordinates_norm_le hd v) 2
    _ = _ := (realMatrix_l2_opNorm_transpose_mul_self _).symm

/-- The actual G event bounds G above by four, in addition to its positive
lower edge. No statement about the full Gram upper edge is used. -/
theorem norm_offdiagGram_le_four_of_window (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : ‖offdiagGram v‖≤4 := by
  have hs : IsSelfAdjoint (offdiagGram v) :=
    (Matrix.isHermitian_iff_isSymm.mpr (offdiagGram_isSymm v)).isSelfAdjoint
  rw [←cfc_id ℝ (offdiagGram v) hs]
  apply norm_cfc_le (by norm_num)
  intro x hx
  have hb:=spectrum_abs_sub_le_of_shifted_qfBound hG hx
  have hl:=mp_window_lower_bound hγ hγ1 hb
  have hsq : Real.sqrt γ≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hx0 : 0≤ x := by linarith
  have hx4 : x≤4 := by have hu:=(abs_le.mp hb).2;nlinarith
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx0] using hx4

/-- A true constant H₂ coordinate bound yields a true coarse constant
upper bound on the trace-free sample Gram. -/
theorem norm_traceFreeGram_le_of_offdiag_window_and_centeredSquareGram
    (hd : d≠0) (v : Fin m → Fin d → ℝ) {γ R : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖≤ R) :
    ‖traceFreeGram v‖≤4+R := by
  rw [traceFreeGram_eq_offdiag_add_diagonal hd]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_offdiagGram_le_four_of_window v hγ hγ1 hG)
    ((norm_traceFreeDiagonalFeatureGram_le_centeredSquareGram hd v).trans hH))

noncomputable def traceFreeDiagonalSchurGram (v : Fin m → Fin d → ℝ) : Mat d :=
  1+(traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)⁻¹*traceFreeDiagonalCoordinates v

theorem traceFreeDiagonalSchurGram_loewnerLB (v : Fin m → Fin d → ℝ) :
    LoewnerLB (traceFreeDiagonalSchurGram v) 1 := by
  have hi : LoewnerLB (1 : Mat d) 1 := ⟨Matrix.isSymm_one,fun x=>by simp⟩
  have hp:=((offdiagGram_posSemidef v).inv).conjTranspose_mul_mul_same
    (traceFreeDiagonalCoordinates v)
  have he : (traceFreeDiagonalCoordinates v)ᴴ=(traceFreeDiagonalCoordinates v)ᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial]
  rw [he] at hp
  exact LoewnerLB_add_posSemidef hi hp

/-- The small trace-free Schur inverse is now confined to an actual
constant interval once the independently counted H₂ event holds. -/
theorem norm_traceFreeDiagonalSchurGram_le_of_window_and_centeredSquareGram
    (hd : d≠0) (v : Fin m → Fin d → ℝ) {γ R : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖≤ R) :
    ‖traceFreeDiagonalSchurGram v‖≤1+100*R := by
  have hC : ‖traceFreeDiagonalCoordinates v‖^2≤ R :=
    (pow_le_pow_left₀ (norm_nonneg _) (traceFreeDiagonalCoordinates_norm_le hd v) 2).trans
      ((realMatrix_l2_opNorm_transpose_mul_self _).symm.le.trans hH)
  have hi : ‖(1 : Mat d)‖=1 := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    exact norm_one
  have ht : ‖(traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)⁻¹*
      traceFreeDiagonalCoordinates v‖≤100*R := by
    calc
      _ ≤ (‖(traceFreeDiagonalCoordinates v)ᵀ‖*‖(offdiagGram v)⁻¹‖)*
          ‖traceFreeDiagonalCoordinates v‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (‖traceFreeDiagonalCoordinates v‖*100)*‖traceFreeDiagonalCoordinates v‖ := by
        rw [realMatrix_l2_opNorm_transpose]
        gcongr
        exact norm_inverse_le_of_mp_window hγ hγ1 hG
      _ = 100*‖traceFreeDiagonalCoordinates v‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by norm_num)
  exact (norm_add_le _ _).trans (by rw [hi];exact add_le_add le_rfl ht)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `projected_deficit_decomposition` -/

section

/-! # Exact projected-source and free-Euler dimension decomposition

The signed label sum already canceled root-only coordinate classes.
Accordingly its true dimension degree counts only the actual external
source/Gram classes. Protected external classes are computed intersections,
not an independently supplied mask. Auxiliary free lengths occur solely
in the proved nonnegative Euler excess.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type*} [Fintype I]

noncomputable local instance schurDeficitQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

theorem schur_protected_free_card_identity {Q : Type*} [Fintype Q] (F : Finset Q) :
    F.card+Nat.card {q : Q // q∉F}=Nat.card Q:=by
  have hb:=Finset.card_le_univ F
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_coe]
  omega

noncomputable def generatedFreeRowCount (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℕ:=
  Nat.card {R : Quotient (rowSetoid τ l s P) // R∉protectedGeneratedRows τ l s P}

noncomputable def generatedFreeCircleCount (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℕ:=
  Nat.card {C : Quotient (circleSetoid τ l s P) // C∉protectedGeneratedCircles τ l s P}

noncomputable def protectedExternalCircles (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (circleSetoid τ l s P)):=
  protectedGeneratedCircles τ l s P ∩ externalCircleClasses τ l s P

theorem free_circle_mem_external (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (C : Quotient (circleSetoid τ l s P))
    (hC : C∉protectedGeneratedCircles τ l s P) : C∈externalCircleClasses τ l s P:=by
  obtain ⟨a,ha⟩:=unprotectedGeneratedCircle_gram τ l s P C hC
  exact Finset.mem_image.mpr ⟨.inr a,Finset.mem_univ _,ha⟩

theorem generatedRowCount_protected_free (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    (protectedGeneratedRows τ l s P).card+generatedFreeRowCount τ l s P=
      Nat.card (Quotient (rowSetoid τ l s P)):=
  schur_protected_free_card_identity (protectedGeneratedRows τ l s P)

/-- Every unprotected circle is an actual external Gram class. Root-only
classes are excluded from both sides of this exact projected count. -/
theorem externalCircleCount_protected_free (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    (protectedExternalCircles τ l s P).card+generatedFreeCircleCount τ l s P=
      (externalCircleClasses τ l s P).card:=by
  have hp:=schur_protected_free_card_identity (protectedGeneratedCircles τ l s P)
  have hu : protectedGeneratedCircles τ l s P ∪ externalCircleClasses τ l s P=Finset.univ:=by
    ext C
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    by_cases hC : C∈protectedGeneratedCircles τ l s P
    · exact Or.inl hC
    · exact Or.inr (free_circle_mem_external τ l s P C hC)
  have hc:=Finset.card_union_add_card_inter (protectedGeneratedCircles τ l s P) (externalCircleClasses τ l s P)
  rw [hu,Finset.card_univ] at hc
  dsimp only [generatedFreeCircleCount,protectedExternalCircles]
  simp only [Nat.card_eq_fintype_card] at hp ⊢
  omega

noncomputable def generatedFreeEulerExcess (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℕ:=
  2*(∑b : I,l b)-(2*generatedFreeRowCount τ l s P+generatedFreeCircleCount τ l s P)

noncomputable def generatedProjectedDeficit (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℤ:=
  2*((∑b : I,(τ b).squares : ℕ)+(∑b : I,l b)+Fintype.card I : ℤ)+1-
    2*(Nat.card (Quotient (rowSetoid τ l s P)) : ℤ)-((externalCircleClasses τ l s P).card : ℤ)

noncomputable def generatedProtectedSourceDeficit (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℤ:=
  2*((∑b : I,(τ b).squares : ℕ)+Fintype.card I : ℤ)+1-
    2*((protectedGeneratedRows τ l s P).card : ℤ)-((protectedExternalCircles τ l s P).card : ℤ)

/-- This exact identity retains the signed free-root cancellation and every
actual generated class. It does not assert a source sharp-count estimate. -/
theorem generatedProjectedDeficit_protected_free (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    generatedProjectedDeficit τ l s P=generatedProtectedSourceDeficit τ l s P+
      (generatedFreeEulerExcess τ l s P : ℤ):=by
  have hR:=generatedRowCount_protected_free τ l s P
  have hC:=externalCircleCount_protected_free τ l s P
  have hf:=generated_joint_free_euler τ l s P hports
  change 2*generatedFreeRowCount τ l s P+generatedFreeCircleCount τ l s P≤2*(∑b : I,l b) at hf
  unfold generatedProjectedDeficit generatedProtectedSourceDeficit generatedFreeEulerExcess
  rw [Nat.cast_sub hf]
  have hRi:=congrArg (fun n : ℕ=>(n : ℤ)) hR
  have hCi:=congrArg (fun n : ℕ=>(n : ℤ)) hC
  push_cast at hRi hCi ⊢
  omega

theorem generatedProjectedDeficit_ge_protectedSource (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    generatedProtectedSourceDeficit τ l s P≤ generatedProjectedDeficit τ l s P:=by
  rw [generatedProjectedDeficit_protected_free τ l s P hports]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

theorem generatedProjectedDimensionPower_protected_free (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    {d : ℕ} (hd : 0< d) :
    (d : ℝ)^(1-generatedProjectedDeficit τ l s P)=
      (d : ℝ)^(1-generatedProtectedSourceDeficit τ l s P)*
        ((d : ℝ)⁻¹)^(generatedFreeEulerExcess τ l s P):=by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  rw [generatedProjectedDeficit_protected_free τ l s P hports]
  have he : 1-(generatedProtectedSourceDeficit τ l s P+(generatedFreeEulerExcess τ l s P : ℤ))=
      (1-generatedProtectedSourceDeficit τ l s P)+(-(generatedFreeEulerExcess τ l s P : ℤ)):=by ring
  rw [he,zpow_add₀ hd0,zpow_neg,zpow_natCast,inv_pow]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
