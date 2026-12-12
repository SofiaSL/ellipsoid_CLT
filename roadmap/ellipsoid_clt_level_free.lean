import roadmap.ellipsoid_clt_level_shift_process
import roadmap.ellipsoid_clt_stretch_cone

/-!
# Uncapped sections and the smaller polynomial shift

The free section is built recursively from the PSD cone. Its joint
projection energy is upper semicontinuous by the cut formula, giving
the history measurability needed by the stopped width process.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral
open PilotWidth (cutoffTime offset band)
open PilotWidth.Shift (law Pair sign clipped prev D)
variable {d m l : ℕ}

/-- The uncapped prefix at a real level.
Paper: Removing the operator cap, equation (U1). -/
def free (a : ℝ) (v : Fin m → Fin d → ℝ) : ℕ → SectionCone (MatE d)
  | 0 => stretchedCone 0 (by norm_num)
  | l+1 => if h : l < m then (free a v l).cut (rowVector a (v ⟨l,h⟩)) else free a v l

theorem free_succ (a : ℝ) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    free a v (i.val+1) = (free a v i.val).cut (rowVector a (v i)) := by
  rw [free,dite_eq_left i.isLt]

theorem free_dimension_zero (a : ℝ) (v : Fin m → Fin d → ℝ) :
    (free a v 0).dimension = haarCenter d := by
  have h := initialProbe_preserving d
  rw [SectionCone.dimension,← h.map_eq,integral_map h.measurable.aemeasurable
    (free a v 0).continuous_energy.aestronglyMeasurable,← statDimension_zero,statDimension]
  simp only [free,stretchedCone_energy,energyRV,zero_div]

theorem free_energy_upper (a : ℝ) (l : ℕ) :
    UpperSemicontinuous (fun z : (Fin m → Fin d → ℝ) × MatE d =>
      (free a z.1 l).energy z.2) := by
  induction l with
  | zero =>
    simp only [free]
    exact ((stretchedCone 0 (by norm_num)).continuous_energy.comp continuous_snd).upperSemicontinuous
  | succ l ih =>
    by_cases h : l < m
    · simp only [free,dite_eq_left h,SectionCone.energy_cut]
      refine upperSemicontinuous_ciInf
        (f:=fun t (p : (Fin m → Fin d → ℝ) × MatE d) =>
          (free a p.1 l).energy (p.2+t • rowVector a (p.1 ⟨l,h⟩)))
        (fun p => ?_) (fun t => ?_)
      · refine ⟨0,?_⟩
        rintro _ ⟨_,rfl⟩
        exact SectionCone.energy_nonneg _ _
      have hr := continuous_rowVector (d:=d) a
      exact ih.comp (show Continuous (fun p : (Fin m → Fin d → ℝ) × MatE d =>
        (p.1,p.2+t • rowVector a (p.1 ⟨l,h⟩))) by fun_prop)
    simpa only [free,dite_eq_right h] using ih

theorem free_energy_meas (a : ℝ) (l : ℕ) :
    Measurable (fun z : (Fin m → Fin d → ℝ) × MatE d =>
      (free a z.1 l).energy z.2) := (free_energy_upper a l).measurable

theorem free_dimension_meas (a : ℝ) (l : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => (free a v l).dimension) :=
  ((free_energy_meas a l).stronglyMeasurable.integral_prod_right'
    (ν:=stdGaussian (MatE d))).measurable

theorem mem_free_inner (a : ℝ) (v : Fin m → Fin d → ℝ) (l : ℕ) (x : MatE d) :
    x ∈ free a v l ↔ (toMat x).PosSemidef ∧
      ∀ i : Fin m, i.val < l → ⟪rowVector a (v i),x⟫ = 0 := by
  induction l with
  | zero =>
    rw [free,mem_stretchedCone]
    simp only [stretchTrace,zero_mul,zero_smul,add_zero,Nat.not_lt_zero,false_implies,
      implies_true,and_true]
    constructor
    · rintro ⟨y,hy,rfl⟩;rwa [toMat_ofMat]
    exact fun h => ⟨toMat x,h,(ofMat_toMat x).symm⟩
  | succ l ih =>
    by_cases h : l < m
    · rw [free,dite_eq_left h,SectionCone.mem_cut,ih]
      constructor
      · rintro ⟨⟨hp,hh⟩,he⟩
        refine ⟨hp,fun i hi => ?_⟩
        by_cases hi' : i.val < l
        · exact hh i hi'
        rwa [show i = ⟨l,h⟩ by exact Fin.ext (by simp;omega)]
      rintro ⟨hp,hh⟩
      exact ⟨⟨hp,fun i hi => hh i (by omega)⟩,hh _ (by simp)⟩
    rw [free,dite_eq_right h,ih]
    exact and_congr_right fun _ => forall_congr' fun i =>
      imp_congr_left (by omega)

theorem mem_free (a : ℝ) (v : Fin m → Fin d → ℝ) (l : ℕ) (x : MatE d) :
    x ∈ free a v l ↔ (toMat x).PosSemidef ∧ ∀ i : Fin m, i.val < l →
      v i ⬝ᵥ (toMat x *ᵥ v i) = (1-a/(d:ℝ))*(toMat x).trace := by
  rw [mem_free_inner]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  rw [rowVector,real_inner_comm,inner_ofMat,frobInner_comm,row_inner]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [dotProduct,trace]
  rw [mul_eq_zero,or_iff_right (by positivity),sub_eq_zero]

theorem cone_subset_free {a : ℝ} (hd : 4 < (d:ℝ)) (ha : a < d)
    (v : Fin m → Fin d → ℝ) (l : ℕ) {x : MatE d} (hx : x ∈ cone a v l) :
    x ∈ free a v l := by
  obtain ⟨hp,_,he⟩ := (mem_cone hd ha _ _ _).mp hx
  exact (mem_free _ _ _ _).mpr ⟨hp,he⟩

theorem free_subset (a : ℝ) (v : Fin m → Fin d → ℝ) {k l : ℕ} (h : k ≤ l)
    {x : MatE d} (hx : x ∈ free a v l) : x ∈ free a v k := by
  obtain ⟨hp,he⟩ := (mem_free_inner _ _ _ _).mp hx
  exact (mem_free_inner _ _ _ _).mpr ⟨hp,fun i hi => he i (hi.trans_le h)⟩

theorem free_update (a : ℝ) (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ) :
    free a (Function.update v i g) i.val = free a v i.val := by
  apply SetLike.ext
  intro x
  rw [mem_free_inner,mem_free_inner]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [Function.update_of_ne (by intro he;subst he;omega)]

namespace Free

def gap (a : ℝ) (v : Fin m → Fin d → ℝ) (l : ℕ) :=
  (free a v l).dimension - (cone a v l).dimension

def Band (a : ℝ) (v : Fin m → Fin d → ℝ) (l : ℕ) : Prop :=
  |offset l (history a v)| ≤ band d ∧ gap a v l ≤ band d

def weight (d : ℕ) (s : Bool) := sign s / (log (d:ℝ)^80)
def Z (i s : Bool) (g : MatE d) := g + weight d s • clipped i g
def probe (i s : Bool) (q : ℝ) (p : Pair d) := p.1 + q • Z i s p.2

def U (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) :=
  ∫ p, K.energy (probe i s q p) ∂law d

def J (a : ℝ) (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :=
  2*∫ p, K.drop (cutoffTime K) (probe i s q p) (Level.rowVector a g) ∂law d

def Histories (a : ℝ) : Prop :=
  ∀ {d m : ℕ} (l : ℕ) (i s : Bool) (q : ℝ),
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      J a (free a p.1 l) i s q p.2)

def Step (a : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (l : ℕ) (v : Fin m → Fin d → ℝ),
    (d:ℝ)*log d^900 ≤ D d l → Band a v l →
    ∀ (i s : Bool) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
    let K := free a v l
    let r := D d l
    (∀ g, U (K.cut (Level.rowVector a g)) i s q ≤ U K i s q - J a K i s q g) ∧
    Integrable (fun g => (J a K i s q g)^2) (standardPointLaw d) ∧
    (∫ g, (J a K i s q g)^2 ∂standardPointLaw d) ≤ log (d:ℝ)^5 ∧
    U K i s q - (∫ g, J a K i s q g ∂standardPointLaw d) - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(U K i s (prev r q) - r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^112

end Free
end EllipsoidFitting.CriticalCLT.Level
