import graph.fixed.word
import graph.variance.classes
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.norm.fixed_word

/-!
# Geometric trace moments for the seed cap difference

The aspect factor retains a geometric weight for every original tree cost.
That weight survives the actual stopped-core count and every greedy peak
removal. Summing complete signed graph words therefore costs a weighted
coefficient mass, rather than the unweighted number of long-cap levels.

For seed cap differences, all common levels cancel exactly. The remaining
weighted coefficient mass is geometric in the original cutoff, while the
long cutoff enters only a polynomial size condition that holds eventually.
This file uses no unfinished comparison estimate.
-/

set_option maxRecDepth 4096

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

noncomputable local instance geometricWitnessFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem geometric_aspect_binary_power_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 3/8) {K S M δ : ℕ} (hbalance : K=2*S+M) (hM : M≤2*δ) :
    ρ^S * (2 : ℝ)^(K/2) ≤ (7/8 : ℝ)^K * 4^δ := by
  have hhalf : K/2=S+M/2 := by omega
  have hρ' : ρ ≤ (7/8 : ℝ)^2/2 := by norm_num at *; linarith
  have hη : (7/8 : ℝ)^M * 4^δ ≥ 2^(M/2) := by
    have hpow : (7/8 : ℝ)^(2*δ) ≤ (7/8 : ℝ)^M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
    calc
      (2 : ℝ)^(M/2) ≤ 2^δ := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ((7/8 : ℝ)^2*4)^δ := pow_le_pow_left₀ (by norm_num) (by norm_num) δ
      _ = (7/8 : ℝ)^(2*δ)*4^δ := by rw [mul_pow,pow_mul]
      _ ≤ (7/8 : ℝ)^M*4^δ := mul_le_mul_of_nonneg_right hpow (by positivity)
  calc
    _ ≤ ((7/8 : ℝ)^2/2)^S * 2^(K/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ' S) (by positivity)
    _ = (7/8 : ℝ)^(2*S)*2^(M/2) := by
      rw [hhalf,pow_add,div_pow,pow_mul]
      field_simp
    _ ≤ (7/8 : ℝ)^(2*S)*((7/8 : ℝ)^M*4^δ) :=
      mul_le_mul_of_nonneg_left hη (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,← hbalance]

private theorem geometric_actualWickLabelFactor_mul_binary_le {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0< d)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (hρ1 : (m : ℝ)/(d : ℝ)^2≤3/8) :
    actualWickLabelFactor ts d m p * (2 : ℝ)^((∑ i, (ts i).cost)/2) ≤
      (d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*
        4^(dimensionDeficit ts p).toNat/(d : ℝ)^(dimensionDeficit ts p).toNat := by
  have hp := overlapMoment_ne_zero_of_witness ts hd p W
  have hδ := dimensionDeficit_nonneg ts d p hp
  have he : (dimensionDeficit ts p : ℝ)=((dimensionDeficit ts p).toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hδ).symm
  have hm := middleSquares_total_le_twice_deficit ts d p hp
  have hmNat : (∑ i, (middleSquares p i).card) ≤ 2*(dimensionDeficit ts p).toNat := by omega
  have haspect := geometric_aspect_binary_power_le
    (div_nonneg (Nat.cast_nonneg m) (sq_nonneg (d : ℝ))) hρ1
    (aspect_square_cost_balance ts d p hp) hmNat
  calc
    _ ≤ ((d : ℝ)*((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ))) *
          (2 : ℝ)^((∑ i, (ts i).cost)/2) :=
      mul_le_mul_of_nonneg_right (actualWickLabelFactor_le_actual_aspect ts hd p W) (by positivity)
    _ = (d : ℝ)*
        (((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square)*
          (2 : ℝ)^((∑ i, (ts i).cost)/2))*(d : ℝ)^(-(dimensionDeficit ts p : ℝ)) := by ring
    _ ≤ (d : ℝ)*((7/8 : ℝ)^(∑ i, (ts i).cost)*
        4^(dimensionDeficit ts p).toNat)*(d : ℝ)^(-(dimensionDeficit ts p : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haspect (Nat.cast_nonneg d))
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = _ := by
      rw [he,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_natCast,div_eq_mul_inv]
      ring

private theorem geometric_fixedWordTerminalMass_le_metadata {k d m δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ)
    (hρ : (m : ℝ)/(d : ℝ)^2≤3/8) :
    fixedWordTerminalMass ts d m δ ≤
      ((d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*4^δ/(d : ℝ)^δ)*
        (fixedWordMetadataCount ts δ : ℝ) := by
  classical
  let b : ℝ := (2 : ℝ)^((∑ i, (ts i).cost)/2)
  have hb : 0< b := by dsimp [b]; positivity
  let c : ℝ := (d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*4^δ/(d : ℝ)^δ
  have hc : 0≤ c := by dsimp [c]; positivity
  have hcard : (Nat.card (FixedWordTerminalWick ts δ) : ℝ) ≤
      (fixedWordMetadataCount ts δ : ℝ)*b := by
    dsimp [b]
    exact_mod_cast fixedWordTerminalWick_card_le ts hd hk hδ
  apply (mul_le_mul_iff_left₀ hb).mp
  rw [fixedWordTerminalMass_eq_wick_sum,Finset.sum_mul]
  calc
    _ ≤ ∑ X : FixedWordTerminalWick ts δ, c := by
      apply Finset.sum_le_sum
      intro X _
      have h := geometric_actualWickLabelFactor_mul_binary_le ts hd X.1.val X.2 hρ
      have hnat : (dimensionDeficit ts X.1.val).toNat=δ := by rw [X.1.property.2]; simp
      simpa only [hnat] using h
    _ = (Nat.card (FixedWordTerminalWick ts δ) : ℝ)*c := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ((fixedWordMetadataCount ts δ : ℝ)*b)*c := mul_le_mul_of_nonneg_right hcard hc
    _ = _ := by ring

private theorem geometric_fixedWordTerminalMass_le_polynomial {k d m δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ)
    (hcap : δ≤2*(∑ i, (ts i).cost)+1)
    (hρ : (m : ℝ)/(d : ℝ)^2≤3/8) :
    fixedWordTerminalMass ts d m δ ≤
      (d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*
        ((2*(fixedWordCoreBase (∑ i, (ts i).cost) : ℝ))/d)^δ := by
  have hm := geometric_fixedWordTerminalMass_le_metadata ts hd hk hδ hρ
  have hp : (fixedWordMetadataCount ts δ : ℝ) ≤
      (((500*((∑ i, (ts i).cost)+1))^300 : ℕ) : ℝ)^δ := by
    exact_mod_cast fixedWordMetadataCount_le_polynomial ts hδ hcap
  calc
    _ ≤ ((d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*4^δ/(d : ℝ)^δ)*
        (((500*((∑ i, (ts i).cost)+1))^300 : ℕ) : ℝ)^δ :=
      hm.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by
      unfold fixedWordCoreBase
      rw [Nat.cast_mul]
      generalize (((500*((∑ i,(ts i).cost)+1))^300 : ℕ) : ℝ)=P
      have hfour : (4 : ℝ)^δ=2^δ*2^δ := by rw [← mul_pow];norm_num
      norm_num only [Nat.cast_ofNat]
      simp only [div_pow,mul_pow,hfour]
      ring

private theorem geometric_sum_le_of_injective {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Injective f) (w : B → ℝ) (hw : ∀ b,0≤ w b) :
    (∑ a,w (f a)) ≤ ∑ b,w b := by
  classical
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hw b)

private noncomputable def geometric_stoppedDeficitEncode {k d : ℕ}
    (ts : Fin k → DerivationTree) (hk : 0< k) (p : FixedWordStoppedPattern ts d) :
    Σ δ : Finset.Ico 1 (2*(∑ i,(ts i).cost)+2), FixedWordTerminalPattern ts δ.val := by
  let δ := (dimensionDeficit ts p.val).toNat
  have hpos := fixedWordStopped_deficit_pos ts d hk p
  have hcap := dimensionDeficit_toNat_le ts p.val
  refine ⟨⟨δ,Finset.mem_Ico.mpr ⟨by dsimp [δ];omega,by dsimp [δ];omega⟩⟩,
    ⟨p.val,p.property.2,?_⟩⟩
  dsimp [δ]
  omega

private theorem geometric_stoppedDeficitEncode_injective {k d : ℕ}
    (ts : Fin k → DerivationTree) (hk : 0< k) :
    Function.Injective (geometric_stoppedDeficitEncode (d:=d) ts hk) := by
  intro p q he
  apply Subtype.ext
  exact congrArg (fun z : Σ δ : Finset.Ico 1 (2*(∑ i,(ts i).cost)+2),
    FixedWordTerminalPattern ts δ.val => z.2.val) he

private theorem geometric_fixedWordStoppedMass_le_dimension {k d m R : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k)
    (hcost : (∑ i,(ts i).cost)≤ R) (hρ : (m : ℝ)/(d : ℝ)^2≤3/8)
    (hsmall : (2*(fixedWordCoreBase R : ℝ))/d≤1/2) :
    (∑ p : FixedWordStoppedPattern ts d,overlapWeight d m p.val) ≤
      (d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost) := by
  classical
  let I := Finset.Ico 1 (2*(∑ i,(ts i).cost)+2)
  let ratio : ℝ := (2*(fixedWordCoreBase R : ℝ))/d
  have hratio0 : 0≤ ratio := by
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hratio1 : ratio<1 := by dsimp [ratio];linarith
  have hbase : (2*(fixedWordCoreBase (∑ i,(ts i).cost) : ℝ))/d≤ ratio :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast fixedWordCoreBase_mono hcost) (by norm_num))
      (Nat.cast_nonneg d)
  have hsum : (∑ p : FixedWordStoppedPattern ts d,overlapWeight d m p.val) ≤
      ∑ δ∈I,fixedWordTerminalMass ts d m δ := by
    have hi := geometric_sum_le_of_injective (geometric_stoppedDeficitEncode (d:=d) ts hk)
      (geometric_stoppedDeficitEncode_injective (d:=d) ts hk)
      (fun z : Σ δ : I,FixedWordTerminalPattern ts δ.val => overlapWeight d m z.2.val)
      (fun z => overlapWeight_nonneg d m z.2.val)
    change (∑ p : FixedWordStoppedPattern ts d,overlapWeight d m p.val) ≤ _ at hi
    apply hi.trans_eq
    rw [Fintype.sum_sigma]
    exact Finset.sum_coe_sort I (fun δ=>fixedWordTerminalMass ts d m δ)
  calc
    _ ≤ ∑ δ∈I,(d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost)*ratio^δ := by
      apply hsum.trans
      apply Finset.sum_le_sum
      intro δ hδ
      have hmem := Finset.mem_Ico.mp hδ
      have hb := geometric_fixedWordTerminalMass_le_polynomial (δ:=δ) ts hd hk (by omega) (by omega) hρ
      exact hb.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀
          (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hbase δ) (by positivity))
    _ = (d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost)*∑ δ∈I,ratio^δ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost)*(ratio/(1-ratio)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [I,pow_one] using geom_sum_Ico_le_of_lt_one hratio0 hratio1
        (m:=1) (n:=2*(∑ i,(ts i).cost)+2)
    _ ≤ (d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost)*1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_one (by linarith : 0<1-ratio)).mpr
      dsimp [ratio]
      linarith
    _ = _ := mul_one _

private theorem geometric_proper_leadingCovariance_le {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (t u : DerivationTree) (hu : Cactus.Proper u) :
    Cactus.leadingCovariance γ t u ≤ (7/8 : ℝ)^(t.cost+u.cost) := by
  by_cases he : Nonempty (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)
  · obtain ⟨e⟩ := he
    have hc : t.cost=u.cost := by
      simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using
        Fintype.card_congr e.square
    have hb := Cactus.leadingCovariance_row_le hγ t {u} (by
      intro v hv
      simpa only [Finset.mem_singleton.mp hv] using hu)
    simp only [Finset.sum_singleton] at hb
    calc
      _ ≤ γ^t.cost := hb
      _ ≤ ((7/8 : ℝ)^2)^t.cost := pow_le_pow_left₀ hγ (by norm_num at *;linarith) _
      _ = _ := by rw [← pow_mul,← hc];congr 1; omega
  · have hz : Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)=0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun e=>he ⟨e⟩⟩
    simp only [Cactus.leadingCovariance,hz,Nat.cast_zero,zero_mul]
    positivity

private theorem geometric_adjacentSkip_cost_eq {n : ℕ}
    (ts : Fin (n+2) → DerivationTree) (a : Fin (n+1)) :
    (∑ r : Fin n,(ts (adjacentSkip a r)).cost)+
      ((ts a.castSucc).cost+(ts a.succ).cost)=∑ i,(ts i).cost := by
  have h := Fin.sum_univ_succAbove (fun i => (ts i).cost) a.castSucc
  have h' := Fin.sum_univ_succAbove (fun i : Fin (n+1) => (ts (a.castSucc.succAbove i)).cost) a
  rw [h'] at h
  have hmid : a.castSucc.succAbove a=a.succ := by
    apply Fin.ext
    simp [Fin.succAbove]
  have hskip (r : Fin n) : a.castSucc.succAbove (a.succAbove r)=adjacentSkip a r := by
    by_cases hr : r.val< a.val
    · rw [Fin.succAbove_of_castSucc_lt a r hr,
        Fin.succAbove_of_castSucc_lt a.castSucc r.castSucc hr]
      apply Fin.ext
      simp [adjacentSkip,hr]
    · rw [Fin.succAbove_of_le_castSucc a r (Nat.le_of_not_gt hr),
        Fin.succAbove_of_le_castSucc a.castSucc r.succ (by
          change a.val≤ r.val+1
          omega)]
      apply Fin.ext
      simp [adjacentSkip,hr]
  simpa only [hmid,hskip,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.symm

private theorem geometric_greedyTerminalPattern_weight_le_all {k d m : ℕ}
    (ts : Fin k → DerivationTree) (word : Fin k → Bool × Bool) :
    (∑ p : GreedyTerminalPattern ts d word,overlapWeight d m p.val) ≤
      ∑ p : TraceOverlapPattern (Shapes ts),overlapWeight d m p :=
  geometric_sum_le_of_injective Subtype.val Subtype.val_injective
    (overlapWeight d m) (overlapWeight_nonneg d m)

private theorem geometric_fixedWord_greedyCode_mass_le_dimension {d m R : ℕ} (hd : 0< d)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2*(fixedWordCoreBase R : ℝ))/d≤1/2) :
    ∀ k : ℕ,0< k → ∀ (ts : Fin k → DerivationTree),
      (∀ i,Cactus.Proper (ts i)) → (∑ i,(ts i).cost)≤ R →
      ∀ word : Fin k → Bool × Bool,
        (∑ c : GreedyPeakWordCode d k ts word,greedyPeakWordWeight d m k ts word c) ≤
          (d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ts hproper hcost word
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · let : IsEmpty (GreedyPeakWordCode d 1 ts word) := ⟨fun p=>
        p.property.1 (encoded_singleton_overlapMoment_eq_zero ts d p.val)⟩
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      positivity
    rcases k with _ | n
    · have hbase : (∑ c : GreedyPeakWordCode d 2 ts word,
          greedyPeakWordWeight d m 2 ts word c)=
          ∑ p : GreedyTerminalPattern ts d word,overlapWeight d m p.val := by
        apply Fintype.sum_equiv
          (show GreedyPeakWordCode d 2 ts word ≃ GreedyTerminalPattern ts d word from Equiv.refl _)
        intro p
        rfl
      rw [hbase]
      calc
        _ ≤ ∑ p : TraceOverlapPattern (Shapes ts),overlapWeight d m p :=
          geometric_greedyTerminalPattern_weight_le_all ts word
        _ ≤ (d : ℝ)*Cactus.leadingCovariance γ (ts 0) (ts 1) :=
          sum_overlapWeight_two_encoded_le ts hd hcal.le
        _ ≤ (d : ℝ)*(7/8 : ℝ)^((ts 0).cost+(ts 1).cost) :=
          mul_le_mul_of_nonneg_left
            (geometric_proper_leadingCovariance_le hγ hγ1 (ts 0) (ts 1) (hproper 1))
            (Nat.cast_nonneg d)
        _ = _ := by rw [Fin.sum_univ_two]
    · cases ha : greedyFRPeak word with
      | none =>
        rw [sum_greedyPeakWordWeight_none ts d m word ha]
        have hsubset : (∑ p : GreedyTerminalPattern ts d word,overlapWeight d m p.val) ≤
            ∑ p : FixedWordStoppedPattern ts d,overlapWeight d m p.val := by
          let f : GreedyTerminalPattern ts d word → FixedWordStoppedPattern ts d := fun p=>
            ⟨p.val,p.property.1,greedyTerminalPattern_noAdjacent_of_none ts d word ha p⟩
          have hf : Function.Injective f := by
            intro p q he
            exact Subtype.ext (congrArg (fun r : FixedWordStoppedPattern ts d=>r.val) he)
          exact geometric_sum_le_of_injective f hf (fun p=>overlapWeight d m p.val)
            (fun p=>overlapWeight_nonneg d m p.val)
        exact hsubset.trans (geometric_fixedWordStoppedMass_le_dimension ts hd (by omega) hcost
          (by rw [hcal];linarith) hsmall)
      | some a =>
        rw [sum_greedyPeakWordWeight_some ts d m word a ha hcal]
        have heq := geometric_adjacentSkip_cost_eq ts a
        have hchildcost : (∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost)≤ R := by
          calc
            _ ≤ (∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost)+
                ((ts a.castSucc).cost+(ts a.succ).cost) := Nat.le_add_right _ _
            _ = _ := heq
            _ ≤ _ := hcost
        have hchild := ih (n+1) (by omega) (by omega) (fun r=>ts (adjacentSkip a r))
          (fun r=>hproper (adjacentSkip a r)) hchildcost
          (fun r=>word (adjacentSkip a r))
        calc
          _ ≤ Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ)*
              ((d : ℝ)*(7/8 : ℝ)^(∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost)) :=
            mul_le_mul_of_nonneg_left hchild (Cactus.leadingCovariance_nonneg hγ _ _)
          _ ≤ (7/8 : ℝ)^((ts a.castSucc).cost+(ts a.succ).cost)*
              ((d : ℝ)*(7/8 : ℝ)^(∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost)) :=
            mul_le_mul_of_nonneg_right
              (geometric_proper_leadingCovariance_le hγ hγ1 _ _ (hproper a.succ)) (by positivity)
          _ = _ := by
            rw [mul_left_comm,← pow_add,Nat.add_comm,heq]

/-- A cost-weighted fixed-word trace estimate retains geometric decay in
all original factors, uniformly up to a polynomial total-cost condition. -/
theorem integral_fixed_proper_word_trace_le_geometric {k d m R : ℕ}
    (ts : Fin k → DerivationTree) (hk : 0< k) (hd : 0< d)
    (hproper : ∀ i,Cactus.Proper (ts i)) (hcost : (∑ i,(ts i).cost)≤ R)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2*(fixedWordCoreBase R : ℝ))/d≤1/2) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i=>(Cactus.encode (ts i)).toShape.matrix v)).prod.trace
        ∂gaussianSample d m) ≤ (d : ℝ)*4^k*(7/8 : ℝ)^(∑ i,(ts i).cost) := by
  classical
  rw [integral_matrixProduct_trace_overlap _ hk]
  have hnonzero : (∑ p : TraceOverlapPattern (Shapes ts),overlapWeight d m p)=
      ∑ p : GreedyNonzeroPattern ts d,overlapWeight d m p.val := by
    let U : Finset (TraceOverlapPattern (Shapes ts)) := Finset.univ.filter (fun p=>overlapMoment d p≠0)
    have hsum : (∑ p : TraceOverlapPattern (Shapes ts),overlapWeight d m p)=
        ∑ p∈U,overlapWeight d m p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hm : overlapMoment d p=0 := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact overlapWeight_eq_zero_of_moment_eq_zero d m p hm
    rw [hsum]
    exact Finset.sum_subtype _ (by intro p;simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]) _
  rw [hnonzero]
  calc
    _ ≤ ∑ word : Fin k → Bool × Bool,∑ c : GreedyPeakWordCode d k ts word,
        greedyPeakWordWeight d m k ts word c := sum_nonzeroOverlap_weight_le_greedyPeakWordCodes hd ts
    _ ≤ ∑ _word : Fin k → Bool × Bool,(d : ℝ)*(7/8 : ℝ)^(∑ i,(ts i).cost) :=
      Finset.sum_le_sum (fun word _=>geometric_fixedWord_greedyCode_mass_le_dimension
        hd hcal hγ hγ1 hsmall k hk ts hproper hcost word)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul]
      norm_num
      ring

private theorem geometric_greedyDeficit_mass_le {d m R δ : ℕ} (hd : 0 < d) (hδ : 0 < δ)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) :
    ∀ k : ℕ, 0 < k → ∀ (ts : Fin k → DerivationTree),
      (∀ i, Cactus.Proper (ts i)) → (∑ i, (ts i).cost) ≤ R →
      ∀ word : Fin k → Bool × Bool,
        (∑ c : GreedyDeficitWordCode d k ts word (δ : ℤ),
          greedyPeakWordWeight d m k ts word c.val) ≤
            (d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*(2*(fixedWordCoreBase R : ℝ)/d)^δ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ts hproper hcost word
    by_cases hs : k ≤ 2
    · let := greedyDeficitWordCode_isEmpty_small hk hs ts d word
        (by exact_mod_cast hδ : (0 : ℤ) < (δ : ℤ))
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      positivity
    · rcases k with _ | k
      · omega
      rcases k with _ | k
      · omega
      rcases k with _ | n
      · omega
      cases ha : greedyFRPeak word with
      | none =>
        rw [sum_greedyDeficitWordWeight_none ts d m word ha (δ : ℤ)]
        let f : {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = (δ : ℤ)} →
            FixedWordTerminalPattern ts δ := fun p =>
          ⟨p.val.val,greedyTerminalPattern_noAdjacent_of_none ts d word ha p.val,p.property⟩
        have hf : Function.Injective f := by
          intro p q he
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun r : FixedWordTerminalPattern ts δ => r.val) he
        have hb := geometric_sum_le_of_injective f hf
          (fun p : FixedWordTerminalPattern ts δ => overlapWeight d m p.val)
          (fun p => overlapWeight_nonneg d m p.val)
        change (∑ p : {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = (δ : ℤ)},
          overlapWeight d m p.val.val) ≤ fixedWordTerminalMass ts d m δ at hb
        apply hb.trans
        by_cases hcap : δ ≤ 2*(∑ i,(ts i).cost)+1
        · apply (geometric_fixedWordTerminalMass_le_polynomial ts hd (by omega) hδ hcap
            (by rw [hcal]; linarith)).trans
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast fixedWordCoreBase_mono hcost) (by norm_num)) (by positivity)
        · let : IsEmpty (FixedWordTerminalPattern ts δ) := ⟨fun p => by
            have hb := dimensionDeficit_toNat_le ts p.val
            rw [p.property.2] at hb
            simp only [Int.toNat_natCast] at hb
            omega⟩
          simp only [fixedWordTerminalMass,Finset.univ_eq_empty,Finset.sum_empty]
          positivity
      | some a =>
        rw [sum_greedyDeficitWordWeight_some ts d m word a ha (δ : ℤ) hcal]
        have heq := geometric_adjacentSkip_cost_eq ts a
        have hchildcost : (∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost) ≤ R :=
          (Nat.le_add_right _ _).trans (heq.le.trans hcost)
        have hchild := ih (n+1) (by omega) (by omega) (fun r => ts (adjacentSkip a r))
          (fun r => hproper (adjacentSkip a r)) hchildcost
          (fun r => word (adjacentSkip a r))
        calc
          _ ≤ Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ) *
              ((d : ℝ)*(7/8 : ℝ)^(∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost)*
                (2*(fixedWordCoreBase R : ℝ)/d)^δ) :=
            mul_le_mul_of_nonneg_left hchild (Cactus.leadingCovariance_nonneg hγ _ _)
          _ ≤ (7/8 : ℝ)^((ts a.castSucc).cost+(ts a.succ).cost) *
              ((d : ℝ)*(7/8 : ℝ)^(∑ r : Fin (n+1),(ts (adjacentSkip a r)).cost)*
                (2*(fixedWordCoreBase R : ℝ)/d)^δ) :=
            mul_le_mul_of_nonneg_right
              (geometric_proper_leadingCovariance_le hγ hγ1 _ _ (hproper a.succ)) (by positivity)
          _ = _ := by
            rw [←mul_assoc,mul_left_comm ((7/8:ℝ)^_) (d:ℝ),←pow_add,Nat.add_comm,heq]

/-- The actual fixed-deficit sum retains the geometric weight of all original tree
costs. The polynomial cost is raised only to the specified positive deficit. -/
theorem fixedWord_actual_deficit_mass_le_geometric {k d m R δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0 < d) (hk : 0 < k) (hδ : 0 < δ)
    (hproper : ∀ i, Cactus.Proper (ts i)) (hcost : (∑ i, (ts i).cost) ≤ R)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4) :
    (∑ p : GreedyNonzeroDeficitPattern ts d (δ : ℤ), overlapWeight d m p.val) ≤
      (d : ℝ)*4^k*(7/8 : ℝ)^(∑ i, (ts i).cost)*(2*(fixedWordCoreBase R : ℝ)/d)^δ := by
  classical
  have hb := sum_actual_deficit_weight_le_sparse_greedyPeakWordCodes (m := m) hd ts
    (δ : ℤ) Finset.univ (fun p => Finset.mem_univ _)
  calc
    _ ≤ ∑ word : Fin k → Bool × Bool,
        (d : ℝ)*(7/8 : ℝ)^(∑ i, (ts i).cost)*(2*(fixedWordCoreBase R : ℝ)/d)^δ := by
      apply hb.trans
      apply Finset.sum_le_sum
      intro word _
      exact geometric_greedyDeficit_mass_le hd hδ hcal hγ hγ1 k hk ts hproper hcost word
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.WeightedProperMoment
open Quantitative ProperRecursion OriginalEstimatesProof.CorePhysical

theorem weighted_combination_trace_moment
    {d m k : ℕ} (f : DerivationTree →₀ ℝ) (hk : 0 < k)
    (hword : ∀ ts : Fin k → DerivationTree,
      (∀ i, ts i ∈ f.support) →
      (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun i => (Cactus.encode (ts i)).toShape.matrix v)).prod.trace
          ∂gaussianSample d m) ≤
        (d : ℝ)*4^k*(7/8 : ℝ)^(∑ i, (ts i).cost)) :
    |∫ v : Fin m → Fin d → ℝ, (evaluate v f^k).trace ∂gaussianSample d m| ≤
      (d : ℝ)*(4*(∑ t ∈ f.support, |f t| *(7/8 : ℝ)^t.cost))^k := by
  let g := NonnegativeMoments.absolute f
  have hsum : (∑ t : g.support, g t.val*(7/8 : ℝ)^t.val.cost) =
      ∑ t ∈ f.support, |f t| *(7/8 : ℝ)^t.cost := by
    change (∑ t : g.support, |f t.val| *(7/8 : ℝ)^t.val.cost) = _
    rw [Finset.univ_eq_attach]
    exact (g.support.sum_attach (fun t => |f t| * (7/8 : ℝ)^t.cost)).trans
      (by simp only [g, NonnegativeMoments.absolute_support])
  refine (NonnegativeMoments.absolute_trace_moment f hk).trans ?_
  change (∫ v : Fin m → Fin d → ℝ, (evaluate v g^k).trace ∂gaussianSample d m) ≤ _
  rw [TraceWords.integral_evaluate_trace_pow_eq_words]
  calc
    _ ≤ ∑ word : Fin k → g.support, (∏ i, g (word i).val)*
        ((d : ℝ)*4^k*(7/8 : ℝ)^(∑ i, (word i).val.cost)) := by
      apply Finset.sum_le_sum
      intro word _
      exact mul_le_mul_of_nonneg_left
        (hword (fun i => (word i).val) (fun i => by
          simpa only [g,NonnegativeMoments.absolute_support] using (word i).property))
        (Finset.prod_nonneg (fun i _ => NonnegativeMoments.absolute_nonneg f _))
    _ = (d : ℝ)*4^k*(∑ word : Fin k → g.support,
        ∏ i, (g (word i).val*(7/8 : ℝ)^(word i).val.cost)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro word _
      rw [Finset.prod_mul_distrib, ←Finset.prod_pow_eq_pow_sum]
      ring
    _ = (d : ℝ)*4^k*(∑ t : g.support, g t.val*(7/8 : ℝ)^t.val.cost)^k := by
      rw [Fintype.sum_pow]
    _ = _ := by rw [hsum,mul_pow]; ring

end EllipsoidFitting.Graph.WeightedProperMoment
