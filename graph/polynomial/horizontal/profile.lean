import graph.polynomial.horizontal.chain_factorials
import graph.polynomial.horizontal.native_support
import graph.polynomial.horizontal.fourier_contraction
import quantitative.polynomial
import graph.polynomial.spectral_escape
import graph.polynomial.horizontal.group_degrees

/-!
# Profile

This module collects the following parts, each in its own section:

- `profile_count`: Counting exceptional row and column profiles in the eight physical groups
- `profile_placements`: Physical placement of an exceptional incidence profile
- `profile_scalar`: Dimension gain in the eight-table estimate
- `profile_horizon`: Summing the horizontal profile costs over all deficits and polynomial levels
- `profile_kernel`: The fixed-profile fourth moment for source and complete tail kernels
- `profile_sum`: Covering labeled fourth-moment terms by counted exceptional profiles
-/

/-! ## `profile_count` -/

section

/-! # Counting exceptional row and column profiles in the eight physical groups

Each exceptional column in one source or tail stores at most two slots.
Two optional row labels suffice to recover that complete column, including
multiplicity two at a single row. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins

abbrev ProfileGroup := Fin 4 × Bool

/-- A column on the exceptional rows, with its actual total degree bound. -/
abbrev ProfileColumn (A : Type) [Fintype A] :=
  {v : A → Fin 3 // (∑ i, (v i).val) ≤ 2}

private theorem exists_column_code {A : Type} [Fintype A] (v : ProfileColumn A) :
    ∃ code : Fin 2 → Option A, ∀ i,
      (Finset.univ.filter (fun k => code k=some i)).card = (v.val i).val := by
  let V := Σ i, Fin (v.val i).val
  have hV : Fintype.card V ≤ 2 := by simpa [V,Fintype.card_sigma] using v.property
  let e : V ↪ Fin 2 := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  let f := fun a : V => some a.1
  let code := Function.extend e f (fun _ => none)
  have happly (a : V) : code (e a) = some a.1 := e.injective.extend_apply _ _ a
  refine ⟨code,fun i => ?_⟩
  let b : Fin (v.val i).val ↪ Fin 2 :=
    ⟨fun j => e ⟨i,j⟩,fun _ _ he => eq_of_heq ((Sigma.mk.inj (e.injective he)).2)⟩
  have he : Finset.univ.filter (fun k => code k=some i) = Finset.univ.map b := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hk
      by_cases hr : ∃ a, e a=k
      · obtain ⟨⟨a,j⟩,rfl⟩ := hr
        rw [happly] at hk
        cases Option.some.inj hk
        exact ⟨j,rfl⟩
      · have hh : code k = none := Function.extend_apply' _ _ _ hr
        rw [hh] at hk
        cases hk
    · rintro ⟨j,rfl⟩
      exact happly ⟨i,j⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem profileColumn_card (A : Type) [Fintype A] :
    Nat.card (ProfileColumn A) ≤ (Fintype.card A+1)^2 := by
  choose code h using exists_column_code (A:=A)
  have hi : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [←h x i,←h y i,he]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Nat.card_le_card_of_injective code hi

/-- Symbolic incidences of numbered exceptional labels with the eight
groups. Row and column numbers need no physical realizations yet. -/
structure PinMembership (r c : ℕ) where
  rows : Fin r → Finset ProfileGroup
  cols : Fin c → Finset ProfileGroup
deriving DecidableEq, Fintype

abbrev PinMembership.Rows {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := {i // u ∈ M.rows i}
abbrev PinMembership.Cols {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := {j // u ∈ M.cols j}

abbrev ExceptionalTables {r c : ℕ} (M : PinMembership r c) :=
  ∀ u, M.Cols u → ProfileColumn (M.Rows u)

theorem exceptionalTables_card {r c : ℕ} (M : PinMembership r c) :
    Nat.card (ExceptionalTables M) ≤
      ∏ u, (Fintype.card (M.Rows u)+1)^(2*Fintype.card (M.Cols u)) := by
  rw [Nat.card_pi]
  apply Finset.prod_le_prod
  intro u _
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=M.Cols u),pow_mul]
  exact Nat.pow_le_pow_left (profileColumn_card _) _

theorem pinMembership_card (r c : ℕ) : Nat.card (PinMembership r c) = 256^(r+c) := by
  let e : PinMembership r c ≃ (Fin r → Finset ProfileGroup) × (Fin c → Finset ProfileGroup) :=
    ⟨fun M => ⟨M.rows,M.cols⟩,fun q => ⟨q.1,q.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_finset,Fintype.card_fin,Fintype.card_fin,pow_add]
  norm_num [ProfileGroup]

/-- All ordered injective placements of numbered pins, before any diagram
constraints, cost at most one free physical label per pin. -/
theorem pinPlacement_card (r c m d : ℕ) :
    Nat.card ((Fin r ↪ Fin m) × (Fin c ↪ Fin d)) ≤ m^r*d^c := by
  have count (a b : ℕ) : Nat.card (Fin a ↪ Fin b) ≤ b^a := by
    have hh := Nat.card_le_card_of_injective (fun e : Fin a ↪ Fin b => (e : Fin a → Fin b))
      (fun e f h => Function.Embedding.ext fun i => congrFun h i)
    simpa only [Nat.card_fun,Nat.card_fin] using hh
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (count r m) (count c d)


open OriginalEstimatesProof ActualMixedCollision Quantitative

/-- A full quotient column of one source or complete tail contains at most
two slots, including those at the internal joins of consecutive tree factors. -/
theorem chainTableColumn_sum_le_two {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} {centered flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts centered flip p) (u : ProfileGroup) (t : Quotient p.circle) :
    (∑ s : Quotient p.square, chainTableDegree flip (s,t) u) ≤ 2 := by
  let F := fun s : Quotient p.square => ChainCoordinateSlots flip u s t
  have hcell (s : Quotient p.square) : chainTableDegree flip (s,t) u = Nat.card (F s) :=
    Nat.card_congr (chainTableSlotEquiv flip (s,t) u)
  simp_rw [hcell]
  rw [←Nat.card_sigma]
  let A := {a : FourierSlotOccurrence (CorePhysical.Shapes ts) //
    chainSlotGroup flip a = u ∧ chainColumn (p:=p) a=t}
  let f : (Σ s, F s) → A := fun z => ⟨z.2.val,z.2.property.1,z.2.property.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨s,⟨a,ha⟩⟩ ⟨s',⟨b,hb⟩⟩ he
    have hh : a=b := congrArg (fun v : A => v.val) he
    subst b
    have hs : s=s' := ha.2.1.symm.trans hb.2.1
    subst s'
    rfl
  exact (Nat.card_le_card_of_injective f hf).trans (recoveredPatternSector_group_column_slots_le_two h u t)

/-- Restricting the original quotient tables to any list of distinct pinned
rows and columns gives an element of the counted symbolic inventory. -/
noncomputable def nativeExceptionalTables {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} {centered flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts centered flip p) {r c : ℕ} (M : PinMembership r c)
    (rows : Fin r ↪ Quotient p.square) (cols : Fin c ↪ Quotient p.circle) : ExceptionalTables M := by
  intro u j
  let f (i : M.Rows u) : Fin 3 :=
    ⟨chainTableDegree flip (rows i.val,cols j.val) u,Nat.lt_succ_of_le (chainTableDegree_le_two h _ _)⟩
  refine ⟨f,?_⟩
  have hh := chainTableColumn_sum_le_two h u (cols j.val)
  let e : M.Rows u ↪ Quotient p.square := ⟨fun i => rows i.val,fun _ _ he => Subtype.ext (rows.injective he)⟩
  apply le_trans _ hh
  change (∑ i, (fun s => chainTableDegree flip (s,cols j.val) u) (e i)) ≤ _
  apply le_trans (b:=∑ s ∈ Finset.univ.map e, chainTableDegree flip (s,cols j.val) u)
  · rw [Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => Nat.zero_le _)

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_placements` -/

section

/-! # Physical placement of an exceptional incidence profile -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins

namespace PinMembership
variable {r c d m : ℕ} (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)

noncomputable def rowPin (u : ProfileGroup) : Fin (Fintype.card (M.Rows u)) ↪ Fin m :=
  ((Fintype.equivFin (M.Rows u)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans rs

noncomputable def colPin (u : ProfileGroup) : Fin (Fintype.card (M.Cols u)) ↪ Fin d :=
  ((Fintype.equivFin (M.Cols u)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans cs

@[simp] theorem rowPin_apply (u : ProfileGroup) (i) :
    M.rowPin rs u i = rs ((Fintype.equivFin (M.Rows u)).symm i).val := rfl
@[simp] theorem colPin_apply (u : ProfileGroup) (i) :
    M.colPin cs u i = cs ((Fintype.equivFin (M.Cols u)).symm i).val := rfl

/-- Extend the sparse row data in each exceptional column by zero on the
rest of the physical Fourier array. -/
noncomputable def placeTables (T : ExceptionalTables M) (u : ProfileGroup) : FourierIndex d m :=
  fun x y => if hx : ∃ i : M.Rows u, rs i.val=x then
    if hy : ∃ j : M.Cols u, cs j.val=y then (T u hy.choose).val hx.choose else 0
  else 0

theorem placeTables_on (T : ExceptionalTables M) (u : ProfileGroup) (i : M.Rows u) (j : M.Cols u) :
    M.placeTables rs cs T u (rs i.val) (cs j.val) = (T u j).val i := by
  let hx : ∃ k : M.Rows u, rs k.val=rs i.val := ⟨i,rfl⟩
  let hy : ∃ k : M.Cols u, cs k.val=cs j.val := ⟨j,rfl⟩
  unfold placeTables
  rw [dite_eq_left hx,dite_eq_left hy,show hx.choose=i from Subtype.ext (rs.injective hx.choose_spec),
    show hy.choose=j from Subtype.ext (cs.injective hy.choose_spec)]

/-- Every supported physical rectangle with column degree at most two is
one of the counted sparse tables for the same membership and placement. -/
theorem exists_placeTables (E : ProfileGroup → FourierIndex d m)
    (hcol : ∀ u j, (∑ i : M.Rows u, (E u (rs i.val) (cs (j : M.Cols u).val)).val) ≤ 2)
    (hsup : ∀ u x y, E u x y ≠ 0 →
      (∃ i : M.Rows u, rs i.val=x) ∧ (∃ j : M.Cols u, cs j.val=y)) :
    ∃ T : ExceptionalTables M, M.placeTables rs cs T=E := by
  let T : ExceptionalTables M := fun u j => ⟨fun i => E u (rs i.val) (cs j.val), hcol u j⟩
  refine ⟨T,?_⟩
  funext u x y
  by_cases hx : ∃ i : M.Rows u, rs i.val=x
  · by_cases hy : ∃ j : M.Cols u, cs j.val=y
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      exact M.placeTables_on rs cs T u i j
    · have hz : E u x y=0 := by_contra fun hn => hy (hsup u x y hn).2
      simp [placeTables,hx,hy,hz]
  · have hz : E u x y=0 := by_contra fun hn => hx (hsup u x y hn).1
    simp [placeTables,hx,hz]

end PinMembership
end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_scalar` -/

section

/-! # Dimension gain in the eight-table estimate

The exact incidence surplus cancels the physical row and column placements.
All dependence on the number of exceptional profiles is paid before summing
over the dimension deficit. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins

private theorem desc_lower (x a : ℕ) (ha : 2*a ≤ x) : x^a  ≤  2^a*x.descFactorial a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hh := ih (by omega)
    have hlast : x  ≤  2*(x-a) := by omega
    rw [pow_succ,pow_succ,Nat.descFactorial_succ]
    calc
      _  ≤  (2^a*x.descFactorial a)*(2*(x-a)) := Nat.mul_le_mul hh hlast
      _ = _ := by ring

noncomputable def pinnedGroupSquare (d m N a b : ℕ) : ℝ :=
  8^(1+4*a+2*b)*(N:ℝ)^(a+b+2)*(2*d) / ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))

private theorem group_square_bound {d m N a b : ℕ} (hd : 1 ≤ d) (hm : d^2 ≤ 8*m)
    (ha : 2*a ≤ m) (hb : 2*b ≤ d) :
    pinnedGroupSquare d m N a b * (d:ℝ)^(2*a+b)  ≤
      2^(4+16*a+7*b)*(N:ℝ)^(a+b+2)*d := by
  have hA := desc_lower m a ha
  have hB := desc_lower d b hb
  have hD : d^(2*a+b)  ≤  (16^a*2^b)*(m.descFactorial a*d.descFactorial b) := by
    have hh : (d^2)^a ≤ 8^a * (2^a*m.descFactorial a) := by
      apply (Nat.pow_le_pow_left hm a).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hA
    rw [pow_add,pow_mul]
    apply (Nat.mul_le_mul hh hB).trans_eq
    rw [show 16^a = 8^a*2^a by rw [←mul_pow]; rfl]
    ring
  have hpos : 0 < m.descFactorial a*d.descFactorial b := Nat.mul_pos
    (Nat.descFactorial_pos.mpr (by omega)) (Nat.descFactorial_pos.mpr (by omega))
  have hposR : (0:ℝ) < (m.descFactorial a:ℝ)*(d.descFactorial b:ℝ) := by exact_mod_cast hpos
  have hDR : (d:ℝ)^(2*a+b)  ≤  ((16:ℝ)^a*2^b)*((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by exact_mod_cast hD
  have hratio := (div_le_iff₀ hposR).mpr hDR
  let U := (8:ℝ)^(1+4*a+2*b)*(N:ℝ)^(a+b+2)*(2*d)
  calc
    _ = U*((d:ℝ)^(2*a+b)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))) := by unfold U pinnedGroupSquare; ring
    _  ≤  U*((16:ℝ)^a*2^b) := mul_le_mul_of_nonneg_left hratio (by dsimp [U]; positivity)
    _ = _ := by
      dsimp [U]
      rw [show (8:ℝ)=2^3 by norm_num,show (16:ℝ)=2^4 by norm_num,←pow_mul,←pow_mul]
      rw [show 4+16*a+7*b=3*(1+4*a+2*b)+1+4*a+b by omega]
      simp only [pow_add,pow_one]
      ring

/-- The full scalar coming from eight local responses and all counts at a
fixed inventory and deficit, including sixteen choices of centering sectors. -/
noncomputable def nativeProfileScalar (d m N r c z : ℕ) (R C : ProfileGroup → ℕ) : ℝ :=
  16 * (m:ℝ)^r*d^c * 256^(r+c) * (∏ u, (1+(R u:ℝ))^(2*C u)) *
    16^(12*z+36) * Real.sqrt (∏ u, pinnedGroupSquare d m N (R u) (C u))

private theorem local_product {d m N : ℕ} {R C : ProfileGroup → ℕ} (hd : 1 ≤ d)
    (hm : d^2 ≤ 8*m) (hr : ∀ u, 2*R u ≤ m) (hc : ∀ u, 2*C u ≤ d) :
    (∏ u, pinnedGroupSquare d m N (R u) (C u)) * (d:ℝ)^(2*(∑ u,R u)+(∑ u,C u))  ≤
      2^(32+16*(∑ u,R u)+7*(∑ u,C u))*(N:ℝ)^((∑ u,R u)+(∑ u,C u)+16)*d^8 := by
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun u _ => by unfold pinnedGroupSquare; positivity) (fun u _ => group_square_bound (N:=N) hd hm (hr u) (hc u))
  simpa only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_const,Finset.prod_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,show 4*2=8 by decide,show 8*4=32 by decide,
    show 8*2=16 by decide,Nat.cast_id,mul_assoc] using hh


/-- At deficit two the incidence budget bounds every row count by fifteen,
so the exceptional table count is independent of the word volume. -/
def profileVolumePower (z : ℕ) : ℕ :=
  if z ≤ 2 then 3*z + 17 else 15*z + 53

set_option maxHeartbeats 1800000 in
/-- After summing memberships, placing exceptional labels, counting sparse
exceptional tables, and applying the eight squared response bounds, the
unpaired fourth term pays one inverse dimension for each deficit. -/
theorem nativeProfileScalar_bound {d m N r c z : ℕ} (R C : ProfileGroup → ℕ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hr : ∀ u, 2*R u ≤ m) (hc : ∀ u, 2*C u ≤ d) (hRN : ∀ u, R u ≤ N)
    (hsur : 2*(∑ u,R u)+(∑ u,C u)=4*r+2*c+2*z+6)
    (hcap : 2*(∑ u,R u)+(∑ u,C u) ≤ 6*z+18) (hcount : r+c ≤ 6*z+18) :
    nativeProfileScalar d m N r c z R C * (d:ℝ)^z ≤
      2^(200*(z+4))*(N:ℝ)^(profileVolumePower z)*d := by
  let t := ∑ u,R u
  let s := ∑ u,C u
  let L := ∏ u,pinnedGroupSquare d m N (R u) (C u)
  let e := 4+8*(r+c)+8*s+4*(12*z+36)
  let A : ℝ := 16*(m:ℝ)^r*d^c*256^(r+c)*(∏ u,(1+(R u:ℝ))^(2*C u))*16^(12*z+36)
  have hdR : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := Finset.prod_nonneg fun u _ => by unfold pinnedGroupSquare; positivity
  let B := if z ≤ 2 then 1 else N
  let k := if z ≤ 2 then 0 else 2*s
  have hE : (∏ u, (1+(R u:ℝ))^(2*C u)) ≤ (16*(B:ℝ))^(2*s) := by
    have hrow (u : ProfileGroup) : 1+(R u:ℝ) ≤ 16*B := by
      have hsum : R u ≤ ∑ w, R w :=
        Finset.single_le_sum_of_canonicallyOrdered (f := R) (Finset.mem_univ u)
      by_cases hz : z ≤ 2
      · have hsmall : R u ≤ 15 := by omega
        simp only [B, ite_eq_left hz, Nat.cast_one, mul_one]
        exact_mod_cast (show 1+R u ≤ 16 by omega)
      · simp only [B, ite_eq_right hz]
        have h : (R u:ℝ) ≤ N := by exact_mod_cast hRN u
        linarith only [h, hNR]
    have he := Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun u _ => by positivity : ∀ u ∈ Finset.univ, 0 ≤ (1+(R u:ℝ))^(2*C u))
      (fun u _ => pow_le_pow_left₀ (by positivity) (hrow u) (2*C u))
    simpa only [Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,s] using he
  have hBk : (B:ℝ)^(2*s) = (N:ℝ)^k := by
    by_cases hz : z ≤ 2 <;> simp [B, k, hz]
  have hmR : (m:ℝ)^r ≤ ((d:ℝ)^2)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm') r
  have hA : A ≤ 2^e*(d:ℝ)^(2*r+c)*(N:ℝ)^k := by
    calc
      _ ≤ 16*((d:ℝ)^2)^r*d^c*256^(r+c)*(16*(B:ℝ))^(2*s)*16^(12*z+36) := by
        dsimp [A]
        gcongr
      _ = _ := by
        dsimp [e]
        rw [show (16:ℝ)=2^4 by norm_num,show (256:ℝ)=2^8 by norm_num,mul_pow,hBk,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
        simp only [pow_add]
        ring
  have hprod := local_product (N:=N) hd hm hr hc
  change L*(d:ℝ)^(2*t+s) ≤ 2^(32+16*t+7*s)*(N:ℝ)^(t+s+16)*d^8 at hprod
  let Q := 4*r+2*c+6
  have hden : 2*z+Q=2*t+s := by dsimp only [Q,t,s]; omega
  have hdistr : 2*(2*r+c)+8=2+Q := by dsimp only [Q]; omega
  have hexp : 2*e+(32+16*t+7*s) ≤ 2*(200*(z+4)) := by dsimp [e,s,t]; omega
  have hNexp : 2*k+(t+s+16) ≤ 2*(profileVolumePower z) := by
    dsimp only [k, profileVolumePower, s, t]
    split <;> omega
  have hpowD : 0 < (d:ℝ)^Q := pow_pos hdR _
  have hAp : 0≤ A := by dsimp [A]; positivity
  have hbig := mul_le_mul (pow_le_pow_left₀ hAp hA 2) hprod (by positivity) (by positivity)
  have hs : (A*Real.sqrt L*(d:ℝ)^z)^2 * (d:ℝ)^Q ≤
      ((2:ℝ)^(200*(z+4))*(N:ℝ)^(profileVolumePower z)*d)^2*(d:ℝ)^Q := by
    calc
      _ = A^2*(L*(d:ℝ)^(2*t+s)) := by
        have he : (d:ℝ)^(2*t+s) = ((d:ℝ)^z)^2*(d:ℝ)^Q := by
          rw [←hden,pow_add _ (2*z) Q,pow_mul' (d:ℝ) 2 z]
        rw [he]
        simp only [mul_pow,Real.sq_sqrt hL]
        ring
      _ ≤ _ := hbig
      _ = (2:ℝ)^(2*e+(32+16*t+7*s))*(N:ℝ)^(2*k+(t+s+16))*(d:ℝ)^(2*(2*r+c)+8) := by
        simp only [pow_add,pow_mul',mul_pow]
        ring
      _ ≤ (2:ℝ)^(2*(200*(z+4)))*(N:ℝ)^(2*(profileVolumePower z))*(d:ℝ)^(2+Q) := by
        rw [hdistr]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp)
          (pow_le_pow_right₀ hNR hNexp) (by positivity) (by positivity)) (by positivity)
      _ = _ := by simp only [pow_add,pow_mul',mul_pow]; ring
  change A*Real.sqrt L*(d:ℝ)^z ≤ _
  exact (sq_le_sq₀ (mul_nonneg (mul_nonneg hAp (Real.sqrt_nonneg _)) (pow_nonneg hdR.le _))
    (by positivity)).mp ((mul_le_mul_iff_left₀ hpowD).mp hs)


private theorem pin_count_choices (z : ℕ) : 6*z+19 ≤ 32^(z+1) := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [pow_succ]
    omega

set_option maxRecDepth 4000 in
/-- All row and column count choices and the residual constants can be
summed geometrically in the deficit as soon as the word volume is at
most the 100th root of dimension. -/
theorem absorb_profile_budget {d N z : ℕ} {v : ℝ} (hz : 2 ≤ z)
    (hN : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ)) (hlarge : (2:ℝ)^440 ≤ (d:ℝ)^(1/100:ℝ))
    (hb : v*(d:ℝ)^z ≤ 2^(200*(z+4))*(N:ℝ)^(profileVolumePower z)*d) :
    (6*(z:ℝ)+19)^2*v ≤ (d:ℝ)^(-(1/4):ℝ)*(1/2:ℝ)^(z-2) := by
  let x := (d:ℝ)^(1/100:ℝ)
  have hx2 : (2:ℝ) ≤ x := (show (2:ℝ) ≤ 2^440 by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by decide : 1 ≤ 440)).trans hlarge
  have hx : (1:ℝ) ≤ x := (by norm_num : (1:ℝ) ≤ 2).trans hx2
  have hxp : 0< x := zero_lt_one.trans_le hx
  have hd : x^100 = (d:ℝ) := by
    unfold x
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hdq : x^25 = (d:ℝ)^(1/4:ℝ) := by
    unfold x
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hdpos : (0:ℝ)< d := hd ▸ pow_pos hxp _
  have hchoices : (6*(z:ℝ)+19)^2 ≤ ((2:ℝ)^5)^(2*(z+1)) := by
    have hh : 6*(z:ℝ)+19 ≤ (32:ℝ)^(z+1) := by exact_mod_cast pin_count_choices z
    rw [show (2:ℝ)^5=32 by norm_num,pow_mul']
    exact pow_le_pow_left₀ (by positivity) hh 2
  have hconstant : (6*(z:ℝ)+19)^2*2^(200*(z+4)) ≤ x^(z+1) := by
    calc
      _ ≤ ((2:ℝ)^5)^(2*(z+1))*2^(200*(z+4)) := mul_le_mul_of_nonneg_right hchoices (by positivity)
      _ = (2:ℝ)^(5*(2*(z+1))+200*(z+4)) := by rw [←pow_mul,←pow_add]
      _ ≤ (2:ℝ)^(440*(z+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hlarge _
  have hxpow : (6*(z:ℝ)+19)^2*v*(d:ℝ)^z*x^25*(2:ℝ)^(z-2) ≤ (d:ℝ)^z := by
    calc
      _ = (6*(z:ℝ)+19)^2*(v*(d:ℝ)^z)*(x^25*2^(z-2)) := by ring
      _ ≤ (6*(z:ℝ)+19)^2*(2^(200*(z+4))*(N:ℝ)^(profileVolumePower z)*d)*(x^25*2^(z-2)) := by gcongr
      _ = ((6*(z:ℝ)+19)^2*2^(200*(z+4)))*(N:ℝ)^(profileVolumePower z)*x^100*x^25*2^(z-2) := by rw [hd]; ring
      _ ≤ x^(z+1)*x^(profileVolumePower z)*x^100*x^25*x^(z-2) := by
        apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) hx2 _) (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hconstant (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hxp.le _)
      _ = x^((z+1)+(profileVolumePower z)+100+25+(z-2)) := by simp only [pow_add,mul_assoc]
      _ ≤ x^(100*z) := pow_le_pow_right₀ hx (by unfold profileVolumePower; split <;> omega)
      _ = _ := by rw [pow_mul,hd]
  have hp : (6*(z:ℝ)+19)^2*v*(x^25*(2:ℝ)^(z-2)) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hdpos z)).mp
    convert hxpow using 1 <;> ring
  rw [Real.rpow_neg hdpos.le,←hdq,one_div,inv_pow,←mul_inv,←one_div]
  exact (le_div_iff₀ (mul_pos (pow_pos hxp _) (by positivity))).mpr hp

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_horizon` -/

section

/-! # Summing the horizontal profile costs over all deficits and polynomial levels -/

open Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph.HorizontalPins
local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength polynomialDegree

/-- Simultaneous size bound for the number of columns of any one source or tail. -/
noncomputable def horizontalProfileVolume (d : ℕ) := 2*polynomialWitness.size d*(J d+1)+1

theorem horizontalProfileVolume_bound : ∀ᶠ d : ℕ in atTop,
    (horizontalProfileVolume d:ℝ) ≤ (d:ℝ)^(1/100:ℝ) := by
  let C : ℝ := 1+2*500000*(2048*polynomialSizeCutoff+1)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1), hlarge.eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with d hlog hc hd
  let x := (d:ℝ)^polynomialExponent
  let y := (d:ℝ)^(1/100000:ℝ)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have hx : 1 ≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hy : 1 ≤ y := Real.one_le_rpow hd1 (by norm_num)
  have hlogd : Real.log (d:ℝ) ≤ y := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), one_mul] using hlog
  have hlog' : Real.log ((d:ℝ)+1) ≤ 2*y := by
    have hh := Real.log_le_log (show 0 < (d:ℝ)+1 by positivity) (show (d:ℝ)+1 ≤ 2*d by linarith)
    rw [Real.log_mul (by norm_num) hp.ne'] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hlogd,hy]
  have hk : (K d:ℝ) ≤ 2048*x := (polynomialDegree.bounds hd).2
  have hD : 12*(K d:ℝ)+2 ≤ 24578*x := by linarith only [hk,hx]
  have hJ : (J d:ℝ)+1 ≤ 500000*(x*y) := by
    have hl := polynomialEscapeLength_le K d
    have hl0 : 0 ≤ Real.log ((d:ℝ)+1) := Real.log_nonneg (by linarith)
    have he := mul_le_mul hD (show 2+8*Real.log ((d:ℝ)+1) ≤ 18*y by linarith only [hlog',hy])
      (by positivity) (by positivity)
    nlinarith only [hl,he,one_le_mul_of_one_le_of_one_le hx hy]
  have hs := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (polynomialWitness.size d:ℝ) ≤ polynomialSizeCutoff*(K d:ℝ)+1 at hs
  have hC0 : 0 ≤ polynomialSizeCutoff := by norm_num [polynomialSizeCutoff]
  have hS : (polynomialWitness.size d:ℝ) ≤ (2048*polynomialSizeCutoff+1)*x := by
    linarith only [hs,mul_le_mul_of_nonneg_left hk hC0,hx]
  have he : x*y*x=(d:ℝ)^(polynomialExponent+1/100000+polynomialExponent) := by
    dsimp only [x,y]
    rw [←Real.rpow_add hp,←Real.rpow_add hp]
  have hl : (horizontalProfileVolume d:ℝ) ≤ C*(x*y*x) := by
    dsimp only [horizontalProfileVolume,C]
    push_cast
    have hh := mul_le_mul hJ hS (Nat.cast_nonneg _) (by positivity)
    have hxyp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hx hy) hx
    nlinarith only [hh,hxyp]
  rw [he] at hl
  apply hl.trans
  have hc' : C ≤ (d:ℝ)^(1/100000:ℝ) := hc
  calc
    _ ≤ (d:ℝ)^(1/100000:ℝ) * (d:ℝ)^(polynomialExponent+1/100000+polynomialExponent) :=
      mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hp.le _)
    _ = (d:ℝ)^volumeExponent := by
      rw [←Real.rpow_add hp]; congr 1; unfold volumeExponent; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 volumeExponent_le



private theorem deficit_geom_sum (Z : Finset ℕ) (hZ : ∀ z ∈ Z, 2 ≤ z) :
    ∑ z ∈ Z, (1/2:ℝ)^(z-2) ≤ 2 := by
  have hi : Set.InjOn (fun z => z-2) (Z:Set ℕ) := fun a ha b hb hh => by
    have := hZ a ha; have := hZ b hb; change a-2=b-2 at hh; omega
  rw [←Finset.sum_image (f:=fun k => (1/2:ℝ)^k) hi]
  have h := Summable.sum_le_tsum (s:=Z.image (fun z => z-2))
    (fun i _ => by positivity : ∀ i ∉ Z.image (fun z => z-2), 0 ≤ (1/2:ℝ)^i)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),show (1-1/2:ℝ)⁻¹=2 by norm_num] at h

/-- Uniform over every finite deficit set and all admissible row/column
profile counts. The hypotheses can use each individual inventory bound. -/
theorem horizontalProfile_sum_bound : ∀ᶠ d : ℕ in atTop,
    ∀ (Z : Finset ℕ) (b : ℕ → ℕ → ℕ → ℝ),
      (∀ z ∈ Z, 2 ≤ z) →
      (∀ z ∈ Z, ∀ r ∈ Finset.range (6*z+19), ∀ c ∈ Finset.range (6*z+19),
        b z r c*(d:ℝ)^z ≤ 2^(200*(z+4))*(horizontalProfileVolume d:ℝ)^(profileVolumePower z)*d) →
      (∑ z ∈ Z, ∑ r ∈ Finset.range (6*z+19), ∑ c ∈ Finset.range (6*z+19), b z r c) ≤
        2*(d:ℝ)^(-(1/4):ℝ) := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [horizontalProfileVolume_bound,hlarge.eventually_ge_atTop ((2:ℝ)^440),
      eventually_gt_atTop (0:ℕ)] with d hN hlarge hd
  intro Z b hZ hb
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hd
  let v := fun z : ℕ => (2^(200*(z+4))*(horizontalProfileVolume d:ℝ)^(profileVolumePower z)*d)/(d:ℝ)^z
  have hv (z : ℕ) : v z*(d:ℝ)^z = 2^(200*(z+4))*(horizontalProfileVolume d:ℝ)^(profileVolumePower z)*d :=
    div_mul_cancel₀ _ (pow_ne_zero _ hdpos.ne')
  have hz (z : ℕ) (hz : z ∈ Z) :
      (∑ r ∈ Finset.range (6*z+19), ∑ c ∈ Finset.range (6*z+19), b z r c) ≤
        (d:ℝ)^(-(1/4):ℝ)*(1/2:ℝ)^(z-2) := by
    apply le_trans _ (absorb_profile_budget (hZ z hz) hN hlarge (hv z).le)
    calc
      _ ≤ ∑ _r ∈ Finset.range (6*z+19), ∑ _c ∈ Finset.range (6*z+19), v z := by
        apply Finset.sum_le_sum
        intro r hr
        apply Finset.sum_le_sum
        intro c hc
        exact (le_div_iff₀ (pow_pos hdpos _)).mpr (hb z hz r hr c hc)
      _ = (6*(z:ℝ)+19)^2*v z := by simp [sq,mul_assoc]
  apply (Finset.sum_le_sum hz).trans
  rw [←Finset.mul_sum,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (deficit_geom_sum Z hZ) (Real.rpow_nonneg hdpos.le _)

/-- Summing the quarter-power fourth-moment estimate over every tested
level and dividing by the fourth power of the collision radius still tends
to zero. -/
theorem horizontalProfile_window_tendsto :
    Tendsto (fun d : ℕ => ((J d:ℝ)*(K d:ℝ)^20)*(2*(d:ℝ)^(-(1/4):ℝ))) atTop (𝓝 0) := by
  have hlim := (polynomialDegree.pow_div_dimension 22 (t:=1/4) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have h := hlim.const_mul 70000
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall (fun d => by positivity))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hJ := Graph.HorizontalJoin.escape_length_le_square hd
  have hK : (J d:ℝ) ≤ 35000*(K d:ℝ)^2 := by linarith only [hJ]
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  calc
    _ ≤ (35000*(K d:ℝ)^2*(K d:ℝ)^20)*(2*((d:ℝ)^(1/4:ℝ))⁻¹) := by gcongr
    _ = _ := by ring

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `profile_kernel` -/

section

/-! # The fixed-profile fourth moment for source and complete tail kernels -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

def groupLength (n : ℕ) (u : ProfileGroup) := if u.2 then 1 else n+1

theorem groupLength_pos (n : ℕ) (u : ProfileGroup) : 0< groupLength n u := by
  unfold groupLength; split <;> omega

noncomputable abbrev eightKernel (f : DerivationTree →₀ ℝ) (n : ℕ) {d m : ℕ} (u : ProfileGroup) :=
  horizontalWordKernel (d:=d) (m:=m) f (groupLength_pos n u)

theorem eightKernel_nonneg {d m : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) (u : ProfileGroup)
    (F : FourierIndex d m) : 0 ≤ eightKernel f n u F := by
  rw [eightKernel,horizontalWordKernel,←labeledWord_kernel (groupLength_pos n u) F]
  exact Finset.sum_nonneg fun z _ => by
    split <;> first | exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _) | exact le_rfl

theorem fixed_profile_kernel_bound {r c d m n N S : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u)
      (eightKernel f n) ≤ Real.sqrt (∏ u, pinnedGroupSquare d m N (R u) (C u)) := by
  intro R C
  apply (profileMass_le_sqrt _ _ _ _ _ (eightKernel_nonneg f n)).trans (Real.sqrt_le_sqrt _)
  apply Finset.prod_le_prod₀ (fun u _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro u _
  have hru := Fintype.card_le_of_embedding (M.rowPin rs u)
  have hcu := Fintype.card_le_of_embedding (M.colPin cs u)
  simp only [Fintype.card_fin] at hru hcu
  have hp : 0 < (m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ) :=
    mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hru) (by exact_mod_cast Nat.descFactorial_pos.mpr hcu)
  let j := groupLength n u
  have hj : j ≤ n+1 := by dsimp only [j,groupLength]; split <;> omega
  have hJ : 2*(j*S)+1 ≤ N := (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S hj)) 1).trans hN
  have hJ' : ((j*S:ℕ):ℝ) ≤ N := by exact_mod_cast (show j*S≤ N by omega)
  have hJ'' : ((2*(j*S)+1:ℕ):ℝ) ≤ N := by exact_mod_cast hJ
  have h := pinned_word_kernel hd hγ hcal (groupLength_pos n u) f hf hs hv (M.rowPin rs u) (M.colPin cs u)
  have hl : (m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ) *
      (∑ F ∈ Finset.univ.filter (UsesPins (M.rowPin rs u) (M.colPin cs u)), (eightKernel f n u F)^2)
      ≤ (N:ℝ)^(R u+C u+2)*(2*d) := by
    rw [show R u+C u+2=R u+(C u+2) by omega,pow_add]
    rw [Nat.cast_mul] at hJ'
    apply (le_trans (by simpa only [Nat.cast_mul] using h) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hJ' _)
      (pow_le_pow_left₀ (by positivity) hJ'' _) (by positivity) (by positivity)) (by positivity)
  unfold pinnedGroupSquare
  apply (le_div_iff₀ hp).mpr
  have hv8 : (Fintype.card ProfileGroup:ℝ) = 8 := by norm_num [ProfileGroup]
  rw [hv8,mul_assoc, mul_comm _ ((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)),mul_assoc]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ)≤8^(1+4*R u+2*C u)))

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_sum` -/

section

/-! # Covering labeled fourth-moment terms by counted exceptional profiles -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

abbrev ProfileSpace (z m d : ℕ) :=
  Σ r : Fin (6*z+19), Σ c : Fin (6*z+19), Σ M : PinMembership r.val c.val,
    ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)) × ExceptionalTables M

abbrev rowCount {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := Fintype.card (M.Rows u)
abbrev colCount {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := Fintype.card (M.Cols u)

structure Valid {r c : ℕ} (M : PinMembership r c) (N z : ℕ) : Prop where
  rows : ∀ u, rowCount M u ≤ N
  cols : ∀ u, colCount M u ≤ N
  surplus : 2*(∑ u,rowCount M u)+(∑ u,colCount M u)=4*r+2*c+2*z+6
  incidences : 2*(∑ u,rowCount M u)+(∑ u,colCount M u) ≤ 6*z+18
  pins : r+c ≤ 6*z+18

def ProfileFits {z m d : ℕ} (N : ℕ) (P : ProfileSpace z m d) (F : ProfileGroup → FourierIndex d m) : Prop :=
  let M := P.2.2.1
  let pl := P.2.2.2.1
  Valid M N z ∧ ∃ X : HorizontalNetwork.Edge ProfileGroup → FourierIndex d m, ∀ u,
    Fits (M.rowPin pl.1) (M.colPin pl.2) (M.placeTables pl.1 pl.2 P.2.2.2.2)
      (fun v => 1+4*rowCount M v+2*colCount M v) u (F u) (HorizontalNetwork.row ProfileGroup X u)

noncomputable def sectorWeight {n d m : ℕ} {C flip : Fin 4 → Bool} {f : DerivationTree →₀ ℝ}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) : ℝ :=
  (∏ a, |f (l.1 a).val|) * ∏ u, Real.sqrt (fourierWeight (recoveredSectorTables l u))

theorem sectorWeight_nonneg {n d m : ℕ} {C flip : Fin 4 → Bool} {f : DerivationTree →₀ ℝ}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) : 0 ≤ sectorWeight l := by
  dsimp only [sectorWeight]; positivity

private theorem exact_sector_kernel {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (F : ProfileGroup → FourierIndex d m) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if recoveredSectorTables l=F then sectorWeight l else 0) ≤ ∏ u, eightKernel f n u (F u) := by
  have hh := recoveredSector_exact_table_mass_le (n:=n) (f:=f) (centered:=C) (flip:=flip) F
  convert hh using 1
  · apply Finset.sum_congr rfl
    intro l _
    dsimp only [sectorWeight]
    split <;> simp_all only
  · rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool]
    rfl

/-- Positive mass of any collection of prescribed physical table tuples. -/
theorem sector_mass_by_tables {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (H : (ProfileGroup → FourierIndex d m) → Prop) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if H (recoveredSectorTables l) then sectorWeight l else 0) ≤
    ∑ F, if H F then ∏ u, eightKernel f n u (F u) else 0 := by
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let v := fun (F : ProfileGroup → FourierIndex d m) (l : L) =>
    if H F then (if recoveredSectorTables l=F then sectorWeight l else 0) else 0
  have hs (l : L) : (if H (recoveredSectorTables l) then sectorWeight l else 0) = ∑ F,v F l := by
    rw [Finset.sum_eq_single (recoveredSectorTables l)]
    · simp [v]
    · intro F _ hF; simp [v,Ne.symm hF]
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro F _
  by_cases h : H F
  · simp only [v,h,ite_true]
    exact exact_sector_kernel f C flip F
  · simp [v,h]

/-- Positive finite sums are bounded by any cover of the summands. -/
theorem sum_le_cover {A I : Type} [Fintype A] [Fintype I] (g : A → Prop) (cover : I → A → Prop)
    (w : A → ℝ) (hw : ∀ a, 0≤ w a) (hc : ∀ a, g a → ∃ i, cover i a) :
    (∑ a, if g a then w a else 0) ≤ ∑ i, ∑ a, if cover i a then w a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have hn (i : I) : 0 ≤ (if cover i a then w a else 0) := by split <;> simp [hw]
  split
  next h =>
    obtain ⟨i,hi⟩ := hc a h
    simpa only [hi,ite_true] using Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  next => exact Finset.sum_nonneg fun i _ => hn i

end EllipsoidFitting.Graph.HorizontalPins

end
