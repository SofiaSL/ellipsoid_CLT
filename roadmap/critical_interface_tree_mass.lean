import roadmap.critical_erased_row_boundary
import roadmap.critical_interface_prices

/-! # The rooted Hermite mass with prescribed row and column labels

Each pin is a physical sample or coordinate label. Counting the coordinate
at a prescribed boundary jointly with the other pins costs one further
factor of the number of coordinates outside the pinned set.
-/

open Filter Topology MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private abbrev TreeShape (t : DerivationTree) := (Cactus.encode t).toShape

private noncomputable def rootPinSet {d m : ℕ} (τ : BipartiteShape) (e : Fin τ.circles) (i : Fin d)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) := Finset.univ.filter (fun L : τ.Labeling d m =>
      L.2 e=i ∧ (∀ s∈P,s∈Set.range L.1) ∧ (∀ j∈Q,j∈Set.range L.2))

private noncomputable def pinEnum {N : ℕ} (P : Finset (Fin N)) : Fin P.card ↪ Fin N := (P.orderEmbOfFin rfl).toEmbedding

private theorem pinRange {N : ℕ} (P : Finset (Fin N)) : Set.range (pinEnum P)=(P:Set (Fin N)) :=
  P.range_orderEmbOfFin rfl

private theorem enum_covers {N a : ℕ} (P : Finset (Fin N)) (L : Fin a ↪ Fin N) :
    (∀ j,pinEnum P j∈Set.range L) ↔ ∀ j∈P,j∈Set.range L := by
  constructor
  · intro h j hj
    have : j∈Set.range (pinEnum P) := (pinRange P).symm ▸ hj
    obtain ⟨k,rfl⟩ := this
    exact h k
  · intro h j
    apply h
    change pinEnum P j∈(P:Set (Fin N))
    rw [←pinRange P]
    exact Set.mem_range_self j

private theorem joint_pin_count {d m : ℕ} (τ : BipartiteShape) (e : Fin τ.circles) (i : Fin d)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (hi : i∉Q) :
    (d-Q.card)*d.descFactorial Q.card*m.descFactorial P.card*(rootPinSet τ e i P Q).card ≤
      τ.squares.descFactorial P.card*τ.circles.descFactorial Q.card*Fintype.card (τ.Labeling d m) := by
  classical
  let R := Finset.univ.filter (fun x : Fin τ.squares ↪ Fin m => ∀ j,pinEnum P j∈Set.range x)
  let C := Finset.univ.filter (fun x : Fin τ.circles ↪ Fin d => (∀ j,pinEnum Q j∈Set.range x) ∧ x e=i)
  have hR : m.descFactorial P.card*R.card=τ.squares.descFactorial P.card*m.descFactorial τ.squares :=
    HorizontalPins.pinned_embedding_count (pinEnum P) τ.squares
  have hC : (d-Q.card)*d.descFactorial Q.card*C.card ≤ τ.circles.descFactorial Q.card*d.descFactorial τ.circles :=
    cut_columns_with_root_count e i (pinEnum Q) (by rwa [pinRange])
  have hs : rootPinSet τ e i P Q=R ×ˢ C := by
    ext L
    simp only [rootPinSet,R,C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,enum_covers]
    tauto
  rw [hs,Finset.card_product,card_labeling]
  calc _ = (m.descFactorial P.card*R.card)*((d-Q.card)*d.descFactorial Q.card*C.card) := by ac_rfl
       _ ≤ (τ.squares.descFactorial P.card*m.descFactorial τ.squares)*(τ.circles.descFactorial Q.card*d.descFactorial τ.circles) :=
         Nat.mul_le_mul hR.le hC
       _ = _ := by ac_rfl

private theorem desc_mono {a b : ℕ} (hb : a ≤ b) (k : ℕ) : a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul (Nat.sub_le_sub_right hb k) ih

private theorem all_tree_mass {d m : ℕ} (hd : 0 < d) (γ : ℝ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (t : DerivationTree) :
    (Fintype.card ((TreeShape t).Labeling d m):ℝ)*(TreeShape t).hermiteNorm d/orbitPrice t ≤ (d:ℝ)*γ^t.cost := by
  have hn := (TreeShape t).hermiteNorm_nonneg d
  have hc : (Fintype.card ((TreeShape t).Labeling d m):ℝ) ≤
      (m:ℝ)^(TreeShape t).squares*(d:ℝ)^(TreeShape t).circles := by exact_mod_cast (TreeShape t).card_labeling_le d m
  have hcols : (TreeShape t).circles-1+1=(TreeShape t).circles := by rw [Cactus.encode_circles]; omega
  have hnorm := encode_norm_mul_backtrackPower t hd hcal
  apply (div_le_iff₀ (orbitPrice_pos t)).2
  calc _ ≤ ((m:ℝ)^(TreeShape t).squares*(d:ℝ)^(TreeShape t).circles)*(TreeShape t).hermiteNorm d := mul_le_mul_of_nonneg_right hc hn
       _ = (d:ℝ)*((TreeShape t).hermiteNorm d*backtrackPowerFactor (Cactus.encode t) d m) := by
         rw [show (d:ℝ)^(TreeShape t).circles=(d:ℝ)^((TreeShape t).circles-1)*d by rw [←pow_succ,hcols]]
         dsimp [backtrackPowerFactor,TreeShape]
         ring
       _ = _ := by rw [hnorm,orbitPrice,div_pow]; ring

private theorem fixed_tree {d m S : ℕ} (hd : 0 < d) (γ : ℝ) (_hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (t : DerivationTree) (hS : t.cost ≤ S) (a : ℝ) (e : Fin (TreeShape t).circles) (i : Fin d)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (hi : i∉Q) :
    (∑ L : (TreeShape t).Labeling d m, if L.2 e=i ∧ (∀ s∈P,s∈Set.range L.1) ∧ (∀ j∈Q,j∈Set.range L.2)
      then fourierWeight ((TreeShape t).placedIndex (Cactus.encode_index_le_two t) L.1 L.2)*a^2/orbitPrice t else 0) ≤
    (((d:ℝ)/(d-Q.card:ℕ))*((S.descFactorial P.card:ℝ)/(m.descFactorial P.card:ℝ))*
      (((2*S+2).descFactorial Q.card:ℝ)/(d.descFactorial Q.card:ℝ)))*(γ^t.cost*a^2) := by
  classical
  let τ := TreeShape t
  let V := rootPinSet τ e i P Q
  have hm' : 0 < m.descFactorial P.card := Nat.descFactorial_pos.mpr (by simpa using P.card_le_univ)
  have hq' : 0 < d.descFactorial Q.card := Nat.descFactorial_pos.mpr (by simpa using Q.card_le_univ)
  have hlt : Q.card < d := by
    have hq : Q ⊂ Finset.univ := (Finset.ssubset_univ_iff.mpr (fun he => hi (he ▸ Finset.mem_univ i)))
    simpa using Finset.card_lt_card hq
  have hs : τ.squares ≤ S := by simpa only [τ,TreeShape,FramedShape.toShape_squares,Cactus.encode_squares] using hS
  have hcols : τ.circles ≤ 2*S+2 := by change (Cactus.encode t).toShape.circles ≤ _; rw [Cactus.encode_circles]; omega
  have hcount : (d-Q.card)*d.descFactorial Q.card*m.descFactorial P.card*V.card ≤
      S.descFactorial P.card*(2*S+2).descFactorial Q.card*Fintype.card (τ.Labeling d m) :=
    (joint_pin_count τ e i P Q hi).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (desc_mono hs _) (desc_mono hcols _)))
  let D : ℝ := ((d-Q.card:ℕ):ℝ)*(d.descFactorial Q.card:ℝ)*(m.descFactorial P.card:ℝ)
  have hdq : 0 < d-Q.card := Nat.sub_pos_of_lt hlt
  have hD : 0 < D := by dsimp [D]; positivity
  have cv : (V.card:ℝ) ≤ (S.descFactorial P.card:ℝ)*((2*S+2).descFactorial Q.card:ℝ)*Fintype.card (τ.Labeling d m)/D := by
    apply (le_div_iff₀ hD).2
    rw [mul_comm]
    dsimp [D]
    exact_mod_cast hcount
  have hn := τ.hermiteNorm_nonneg d
  have hr := orbitPrice_pos t
  simp_rw [fourierWeight_placedIndex]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (V.card:ℝ)*(τ.hermiteNorm d*a^2/orbitPrice t) ≤ _
  apply (mul_le_mul_of_nonneg_right cv (div_nonneg (mul_nonneg hn (sq_nonneg _)) hr.le)).trans
  let N : ℝ := (S.descFactorial P.card:ℝ)*((2*S+2).descFactorial Q.card:ℝ)/D
  have hN : 0 ≤ N := by dsimp [N]; positivity
  calc _ = N*(((Fintype.card (τ.Labeling d m):ℝ)*τ.hermiteNorm d/orbitPrice t)*a^2) := by dsimp [N]; ring
       _ ≤ N*(((d:ℝ)*γ^t.cost)*a^2) := mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_right (all_tree_mass hd γ hcal t) (sq_nonneg _)) hN
       _ = _ := by dsimp [N,D]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- Summing native Hermite weights for one prescribed boundary and two
families of physical pins under the original finite support. -/
theorem rooted_interface_mass {d m S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hS : ∀ t∈f.support,t.cost ≤ S) (γ : ℝ) (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (e : (t : f.support) → Fin (TreeShape t.val).circles) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) (hi : i∉Q) :
    (∑ t : f.support, ∑ L : (TreeShape t.val).Labeling d m, if L.2 (e t)=i ∧ (∀ s∈P,s∈Set.range L.1) ∧ (∀ j∈Q,j∈Set.range L.2)
      then fourierWeight ((TreeShape t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2)*(f t.val)^2/orbitPrice t.val else 0) ≤
    (d:ℝ)/(d-Q.card:ℕ)*((S.descFactorial P.card:ℝ)/(m.descFactorial P.card:ℝ))*
      (((2*S+2).descFactorial Q.card:ℝ)/(d.descFactorial Q.card:ℝ))*orderedMass γ f := by
  apply (Finset.sum_le_sum (fun t _ => fixed_tree hd γ hg hcal t.val (hS t.val t.property) (f t.val) (e t) i P Q hi)).trans_eq
  rw [←Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)

/-- The native one-tree sum entering each side of the squared marked pair. -/
noncomputable def rootedPinMass {m d : ℕ} (f : DerivationTree →₀ ℝ)
    (e : (t : f.support) → Fin (TreeShape t.val).circles) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) : ℝ :=
  ∑ t : f.support, ∑ L : (TreeShape t.val).Labeling d m, if L.2 (e t)=i ∧ (∀ s∈P,s∈Set.range L.1) ∧ (∀ j∈Q,j∈Set.range L.2)
    then fourierWeight ((TreeShape t.val).placedIndex (Cactus.encode_index_le_two t.val) L.1 L.2)*(f t.val)^2/orbitPrice t.val else 0

theorem rootedPinMass_nonneg {m d : ℕ} (f : DerivationTree →₀ ℝ)
    (e : (t : f.support) → Fin (TreeShape t.val).circles) (i : Fin d) (P : Finset (Fin m)) (Q : Finset (Fin d)) :
    0 ≤ rootedPinMass f e i P Q := by
  apply Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun L _ => ?_
  split_ifs
  · rw [fourierWeight_placedIndex]
    exact div_nonneg (mul_nonneg ((TreeShape t.val).hermiteNorm_nonneg _) (sq_nonneg _)) (orbitPrice_pos _).le
  · exact le_rfl

/-- Summing the two independently completed, boundary-pinned tree expansions
over the names of all their common sample and coordinate labels. -/
theorem two_rooted_pin_mass {d m S h k : ℕ} (hd : 0 < d) (hm : 0 < m) (hmd : 2*S ≤ m) (hdf : 2*(2*S+2) ≤ d)
    (f : DerivationTree →₀ ℝ) (hS : ∀ t∈f.support,t.cost ≤ S) (γ : ℝ) (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hV : orderedMass γ f ≤ 1)
    (e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i₁ i₂ : Fin d) :
    (∑ P∈(Finset.univ : Finset (Fin m)).powersetCard h,
      ∑ Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i₁∉Q ∧ i₂∉Q),
        rootedPinMass f e₁ i₁ P Q*rootedPinMass f e₂ i₂ P Q) ≤
      4*4^(h+k)*(2*(S:ℝ)+2)^(2*(h+k))/((m:ℝ)^h*(d:ℝ)^k) := by
  classical
  let R := (Finset.univ : Finset (Fin m)).powersetCard h
  let K := ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i₁∉Q ∧ i₂∉Q)
  let u := (S.descFactorial h:ℝ)/(m.descFactorial h:ℝ)
  let v := ((2*S+2).descFactorial k:ℝ)/(d.descFactorial k:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have bound (P : Finset (Fin m)) (hp : P∈R) (Q : Finset (Fin d)) (hq : Q∈K)
      (e : (t : f.support) → Fin (TreeShape t.val).circles) (i : Fin d) (hi : i∉Q) :
      rootedPinMass f e i P Q ≤ 2*u*v := by
    have hpc := (Finset.mem_powersetCard.mp hp).2
    have hqc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
    have hh := rooted_interface_mass hd f hS γ hg hcal e i P Q hi
    change rootedPinMass f e i P Q ≤ _ at hh
    rw [hpc,hqc] at hh
    by_cases hc : k ≤ 2*S+2
    · have hk' : 2*k ≤ d := by omega
      have hsub : 0 < d-k := by omega
      have hd2 : (d:ℝ)/(d-k:ℕ) ≤ 2 := by
        apply (div_le_iff₀ (Nat.cast_pos.mpr hsub : (0:ℝ)<(d-k:ℕ))).2
        exact_mod_cast (show d ≤ 2*(d-k) by omega)
      exact hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd2 hu) hv) hV
        (Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)) (by positivity)).trans_eq (mul_one _))
    · have hz := Nat.descFactorial_of_lt (lt_of_not_ge hc)
      simpa only [hz,Nat.cast_zero,zero_div,mul_zero,zero_mul,u,v] using hh
  have row (P : Finset (Fin m)) (hp : P∈R) : ∑ Q∈K,rootedPinMass f e₁ i₁ P Q*rootedPinMass f e₂ i₂ P Q ≤
      (K.card:ℝ)*((2*u*v)*(2*u*v)) := by
    apply (Finset.sum_le_sum (g:=fun _ => (2*u*v)*(2*u*v)) (fun Q hq => ?_)).trans_eq
    · simp
    exact mul_le_mul (bound P hp Q hq e₁ i₁ (Finset.mem_filter.mp hq).2.1)
      (bound P hp Q hq e₂ i₂ (Finset.mem_filter.mp hq).2.2) (rootedPinMass_nonneg ..) (by positivity)
  have hmass : (∑ P∈R, ∑ Q∈K,rootedPinMass f e₁ i₁ P Q*rootedPinMass f e₂ i₂ P Q) ≤
      ((m:ℝ)^h*(d:ℝ)^k)*((2*u*v)*(2*u*v)) := by
    apply (Finset.sum_le_sum row).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hR : R.card ≤ m^h := by simpa only [R,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using Nat.choose_le_pow m h
    have hK : K.card ≤ d^k := (Finset.card_filter_le ..).trans (by
      simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using Nat.choose_le_pow d k)
    exact_mod_cast Nat.mul_le_mul hR hK
  apply hmass.trans
  by_cases hh : h ≤ S
  · by_cases hk : k ≤ 2*S+2
    · have hp := two_tree_pin_price (S:=S) hm hd (show 2*h ≤ m by omega) (show 2*k ≤ d by omega)
        (show S ≤ 2*S+2 by omega) (show S ≤ 2*S+2 by omega) (le_refl (2*S+2)) (le_refl (2*S+2))
      change _ ≤ _ at hp
      calc _ = 4*((m:ℝ)^h*(d:ℝ)^k*((S.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*((2*S+2).descFactorial k:ℝ)/(d.descFactorial k:ℝ))*
            ((S.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*((2*S+2).descFactorial k:ℝ)/(d.descFactorial k:ℝ))) := by dsimp [u,v]; ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
    · simp only [v,Nat.descFactorial_of_lt (lt_of_not_ge hk),Nat.cast_zero,zero_div,mul_zero]
      positivity
  · simp only [u,Nat.descFactorial_of_lt (lt_of_not_ge hh),Nat.cast_zero,zero_div,mul_zero,zero_mul]
    positivity

/-- The literal two-tree labeling sum for both calibrated families,
simultaneously in both pin counts and in the two exterior indices. -/
theorem calibrated_two_rooted_pin_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i₁ i₂ : Fin d),
      (∑ P∈(Finset.univ : Finset (Fin (m d))).powersetCard h,
        ∑ Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i₁∉Q ∧ i₂∉Q),
          rootedPinMass f e₁ i₁ P Q*rootedPinMass f e₂ i₂ P Q) ≤
      4*4^(h+k)*(2*(S:ℝ)+2)^(2*(h+k))/((m d:ℝ)^h*(d:ℝ)^k) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_pair_columns hε hu,eventually_ge_atTop (4:ℕ)]
    with d ⟨hd,hdm,hb,_,hvar,_⟩ hcol hd4
  let S := (witness hε hu).size d
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  have hsize : (4*S+1)^2 ≤ d := by
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hh := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast hcol.trans hh
  have hroom : 2*(2*S+2) ≤ d := by
    by_cases h0 : S=0
    · simpa only [h0,mul_zero,zero_add] using hd4
    · have hpos : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr h0
      nlinarith only [hsize,hpos,Nat.zero_le (S^2)]
  have hV : orderedMass γ f ≤ 1 := by
    rw [show orderedMass γ f=leadingVariance γ f from (retained_leadingVariance_eq _ _ _ _ hb _).symm]
    exact hvar
  intro _ _ h k e₁ e₂ i₁ i₂
  exact two_rooted_pin_mass hd (hd.trans_le hdm) (by omega : 2*S ≤ m d) hroom f
    (fun t ht => retained_support_cost _ _ _ _ t ht) γ (by dsimp [γ,aspect]; positivity)
    (by dsimp [γ,aspect]; ring) hV e₁ e₂ i₁ i₂

/-- The native double-tree sum remains geometrically summable after allowing
a factor for each marked label and an arbitrary fixed exponential in the
number of marks. The weighted-size threshold uses two units for a row. -/
theorem calibrated_weighted_rooted_pin_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ), 2 ≤ 2*h+k → ∀ (e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i₁ i₂ : Fin d),
      A^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
      (∑ P∈(Finset.univ : Finset (Fin (m d))).powersetCard h,
        ∑ Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i₁∉Q ∧ i₂∉Q),
          rootedPinMass f e₁ i₁ P Q*rootedPinMass f e₂ i₂ P Q) ≤ C*(1/16:ℝ)^(h+k)/d := by
  obtain ⟨C,hC,hh⟩ := calibrated_interface_prices hε hu fam (4*A) (by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,calibrated_two_rooted_pin_mass hε hu hs fam] with d hprice htree
  intro S f h k hw e₁ e₂ i₁ i₂
  have pairBound := htree h k e₁ e₂ i₁ i₂
  apply (mul_le_mul_of_nonneg_left pairBound (by positivity : 0 ≤ A^(h+k+1)*(2*(S:ℝ)+2)^(h+k))).trans
  apply le_trans _ (hprice h k hw)
  change A^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
    (4*4^(h+k)*(2*(S:ℝ)+2)^(2*(h+k))/((m d:ℝ)^h*(d:ℝ)^k)) ≤
    (4*A)^(h+k+1)*(2*(S:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k)
  rw [mul_pow,pow_succ (4:ℝ) (h+k),show 3*(h+k)=(h+k)+2*(h+k) by omega,pow_add (2*(S:ℝ)+2) (h+k) (2*(h+k))]
  exact le_of_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation
