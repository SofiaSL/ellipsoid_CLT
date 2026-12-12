import graph.polynomial.vertical.secondary_family

/-!
# Masked energy

This module collects the following parts, each in its own section:

- `canonical_fibers`: Exact forward and reverse multiplicities of one fresh canonical stem
- `canonical_physical`: Fresh stem labels and their exact normalized Hermite coefficient
- `masked_energy`: Positive Fourier energy dominates a subfamily of restricted physical placements
-/

/-! ## `canonical_fibers` -/

section

/-! # Exact forward and reverse multiplicities of one fresh canonical stem -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open DerivativeFourier.Secondary

variable {d m : ℕ}

abbrev Step (d m : ℕ) := PinnedTable d m × Edit d m

structure Clean (z : Step d m) : Prop where
  boundary : boundaryMatch z
  raised : z.2.choices=fun _=>true
  distinct : Function.Injective z.2.ports
  row : ∀c,z.1.2.2 z.2.row c=0
  column : ∀r,z.1.2.2 r z.2.outerL=0

theorem delta_clean {z : Step d m} (h : Clean z) (r : Fin m) (c : Fin d) :
    z.2.delta r c = if r=z.2.row ∧ c∈Set.range z.2.ports then 1 else 0 := by
  by_cases hr : r=z.2.row
  · simp only [Edit.delta,hr,ite_true,true_and,h.raised]
    by_cases hc : c∈Set.range z.2.ports
    · obtain ⟨t,rfl⟩ := hc
      simp only [Set.mem_range_self,ite_true,h.distinct.eq_iff]
      simp [PatternExpansion.choiceSign]
    · have hn t : z.2.ports t ≠ c := fun e=>hc ⟨_,e⟩
      simp [hn,hc]
  · simp [Edit.delta,hr]

theorem output_row {z : Step d m} (h : Clean z) (c : Fin d) :
    (secondaryTarget z).2.2 z.2.row c = if c∈Set.range z.2.ports then 1 else 0 := by
  simp [secondaryTarget,delta_clean h,h.row]

theorem output_column {z : Step d m} (h : Clean z) (r : Fin m) :
    (secondaryTarget z).2.2 r z.2.outerL = if r=z.2.row then 1 else 0 := by
  have hc : z.2.outerL∈Set.range z.2.ports := ⟨0,rfl⟩
  simp only [secondaryTarget,h.column,zero_add,delta_clean h,hc,and_true]

theorem inner_ports {x y : Step d m} (hx : Clean x) (hy : Clean y) (h : secondaryTarget x=secondaryTarget y) :
    x.2.row=y.2.row ∧ ((x.2.innerL=y.2.innerL ∧ x.2.innerR=y.2.innerR) ∨
      (x.2.innerL=y.2.innerR ∧ x.2.innerR=y.2.innerL)) := by
  have hL : x.2.outerL=y.2.outerL := congrArg (fun z : PinnedTable d m=>z.1) h
  have hR : x.2.outerR=y.2.outerR := congrArg (fun z : PinnedTable d m => z.2.1) h
  have hr : x.2.row=y.2.row := by
    have H := output_column hx x.2.row
    rw [h,hL,output_column hy,ite_eq_left rfl] at H
    by_contra e
    simp [e] at H
  have hit (t : Fin 4) : x.2.ports t∈Set.range y.2.ports := by
    have H := output_row hx (x.2.ports t)
    rw [h,hr,output_row hy,ite_eq_left (Set.mem_range_self t)] at H
    by_contra e
    simp [e] at H
  have inner (t : Fin 4) (ht₀ : t≠0) (ht₁ : t≠1) :
      x.2.ports t=y.2.innerL ∨ x.2.ports t=y.2.innerR := by
    obtain ⟨q,hq⟩ := hit t
    fin_cases q
    · exact False.elim (ht₀ (hx.distinct (hq.symm.trans hL.symm)))
    · exact False.elim (ht₁ (hx.distinct (hq.symm.trans hR.symm)))
    · exact Or.inl hq.symm
    · exact Or.inr hq.symm
  have h₂ := inner 2 (by decide) (by decide)
  have h₃ := inner 3 (by decide) (by decide)
  have hne : x.2.innerL≠x.2.innerR := fun e => (by decide : (2:Fin 4)≠3) (hx.distinct (a₁:=2) (a₂:=3) e)
  change x.2.innerL=y.2.innerL ∨ x.2.innerL=y.2.innerR at h₂
  change x.2.innerR=y.2.innerL ∨ x.2.innerR=y.2.innerR at h₃
  exact ⟨hr,by rcases h₂ with a|a <;> rcases h₃ with b|b <;> first | exact False.elim (hne (a.trans b.symm)) | exact Or.inl ⟨a,b⟩ | exact Or.inr ⟨a,b⟩⟩

theorem eq_edit {x y : Edit d m} (hr : x.row=y.row) (hL : x.outerL=y.outerL) (hR : x.outerR=y.outerR)
    (hi : x.innerL=y.innerL) (hj : x.innerR=y.innerR) (hc : x.choices=y.choices) : x=y :=
  Prod.ext hr (Prod.ext hL (Prod.ext hR (Prod.ext hi (Prod.ext hj hc))))

def swap (x : Edit d m) : Edit d m := (x.row,x.outerL,x.outerR,x.innerR,x.innerL,x.choices)

theorem forward_card (E : Finset (Step d m)) (hE : ∀z∈E,Clean z) (F : PinnedTable d m) :
    (E.filter (fun z=>z.1=F)).card ≤ m*d^2 := by
  let g := fun z : Step d m => (z.2.row,z.2.outerL,z.2.outerR)
  have H : (E.filter (fun z=>z.1=F)).card≤(Finset.univ : Finset (Fin m×Fin d×Fin d)).card := by
    apply Finset.card_le_card_of_injOn g (fun _ _=>Finset.mem_univ _)
    intro x hx y hy he
    obtain ⟨hxE,hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyE,hy⟩ := Finset.mem_filter.mp hy
    have hxy := hx.trans hy.symm
    have hhx := hE x hxE
    have hhy := hE y hyE
    exact Prod.ext hxy (eq_edit (congrArg (fun z : Fin m×Fin d×Fin d=>z.1) he) (congrArg (fun z : Fin m×Fin d×Fin d => z.2.1) he)
      (congrArg (fun z : Fin m×Fin d×Fin d => z.2.2) he)
      (hhx.boundary.1.trans ((congrArg Prod.fst hxy).trans hhy.boundary.1.symm))
      (hhx.boundary.2.trans ((congrArg (fun z : PinnedTable d m=>z.2.1) hxy).trans hhy.boundary.2.symm))
      (hhx.raised.trans hhy.raised.symm))
  simpa [pow_two] using H

theorem reverse_card (E : Finset (Step d m)) (hE : ∀z∈E,Clean z) (F : PinnedTable d m) :
    (E.filter (fun z=>secondaryTarget z=F)).card≤2 := by
  let D := E.filter (fun z=>secondaryTarget z=F)
  by_cases he : D.Nonempty
  · obtain ⟨q,hq⟩ := he
    have hq' := hE q (Finset.mem_filter.mp hq).1
    apply le_trans ?_ (Finset.card_le_two (a:=q.2) (b:=swap q.2))
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro x hx
      obtain ⟨hxE,hx'⟩ := Finset.mem_filter.mp hx
      have hxC := hE x hxE
      have heq := hx'.trans (Finset.mem_filter.mp hq).2.symm
      obtain ⟨hr,hi|hi⟩ := inner_ports hxC hq' heq
      · exact Finset.mem_insert.mpr (Or.inl (eq_edit hr (congrArg (fun z : PinnedTable d m=>z.1) heq)
          (congrArg (fun z : PinnedTable d m=>z.2.1) heq) hi.1 hi.2 (hxC.raised.trans hq'.raised.symm)))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq_edit hr (congrArg (fun z : PinnedTable d m=>z.1) heq)
          (congrArg (fun z : PinnedTable d m=>z.2.1) heq) hi.1 hi.2 (hxC.raised.trans hq'.raised.symm)))
    · intro x hx y hy he
      exact secondary_reverse_injective (hE x (Finset.mem_filter.mp hx).1).boundary (hE y (Finset.mem_filter.mp hy).1).boundary
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  · simp [show E.filter (fun z=>secondaryTarget z=F)=∅ from Finset.not_nonempty_iff_eq_empty.mp he]

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end

/-! ## `canonical_physical` -/

section

/-! # Fresh stem labels and their exact normalized Hermite coefficient -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open BipartiteShape PatternExpansion DerivativeFourier.Secondary
variable {d m : ℕ}

def fresh (τ : FramedShape) : Finset (Pattern τ.toShape × (Fin 4→ Bool)) :=
  {((none,none,none),fun _=>true)}

private theorem outside_of_previous_none {A B : Type} (e : A ↪ B) (x : B) (h : previous e x=none) :
    x∉Set.range e := by
  rintro ⟨y,rfl⟩
  rw [previous_apply] at h
  contradiction

theorem clean_fresh (τ : FramedShape) (π : Pattern τ.toShape) (b : Fin 4→ Bool)
    (s : Fin (decorated τ.toShape π).shape.squares ↪ Fin m) (c : Fin (decorated τ.toShape π).shape.circles ↪ Fin d)
    (hb : (π,b)∈fresh τ) :
    Clean (secondarySource τ.toShape π s c,physicalEdit τ.toShape π s c b) := by
  obtain ⟨rfl,rfl⟩ : π=(none,none,none) ∧ b=fun _=>true := Prod.ext_iff.mp (Finset.mem_singleton.mp hb)
  let π : Pattern τ.toShape := (none,none,none)
  let u := physicalEdit τ.toShape π s c (fun _=>true)
  let S := sourceRows τ.toShape π s
  let C := sourceCols τ.toShape π c
  have H := previous_pattern τ.toShape π s c (fun _=>true)
  dsimp only at H
  have hr : previous S u.row=none := congrArg (fun p : Pattern τ.toShape=>p.1) H
  have hc : previous C u.outerL=none := congrArg (fun p : Pattern τ.toShape=>p.2.1) H
  refine ⟨secondary_physical_match ..,rfl,?_,?_,?_⟩
  · intro a b he
    have h := c.injective (((physical_ports τ.toShape π s c _ a).symm.trans he).trans (physical_ports _ _ _ _ _ b))
    have e (t : Fin 4) : ((decorated τ.toShape π).dec t).val=t.val := by fin_cases t <;> rfl
    exact Fin.ext ((e a).symm.trans ((congrArg Fin.val h).trans (e b)))
  · intro a
    change (place τ.toShape.index S C u.row a:ℤ)=0
    exact_mod_cast place_away_row τ.toShape.index S C u.row (outside_of_previous_none _ _ hr) a
  · intro r
    change (place τ.toShape.index S C r u.outerL:ℤ)=0
    exact_mod_cast place_away_col τ.toShape.index S C r u.outerL (outside_of_previous_none _ _ hc)

theorem mass_clean {z : Step d m} (h : Clean z) (F G : Fin m→ Fin d→ℕ)
    (hF : ∀r a,(F r a:ℤ)=z.1.2.2 r a) (hG : ∀r a,(G r a:ℤ)=(secondaryTarget z).2.2 r a) :
    mass G=(d:ℝ)⁻¹^4*mass F := by
  let u := z.2
  let A := fun r => ∏a,weight d (F r a)
  let B := fun r => ∏a,weight d (G r a)
  have ha : A u.row=1 := by
    apply Finset.prod_eq_one
    intro a _
    have he : (F u.row a:ℤ)=0 := (hF _ _).trans (h.row a)
    simp [show F u.row a=0 by exact_mod_cast he,weight]
  have hb : B u.row=(d:ℝ)⁻¹^4 := by
    have he (a) : G u.row a=if a∈Set.range u.ports then 1 else 0 := by
      have hh := (hG u.row a).trans (output_row h a)
      by_cases hs : a∈Set.range u.ports <;> simp only [hs,ite_true,ite_false,u] at hh ⊢ <;> exact_mod_cast hh
    change (∏a,weight d (G u.row a))=_
    simp_rw [he]
    calc _ = ∏ _i : Fin 4, (d:ℝ)⁻¹ := by
              symm
              apply Fintype.prod_of_injective u.ports h.distinct
              · intro a hn
                simp [hn,weight]
              · intro i
                simp [weight]
      _ = _ := by simp
  have hs : ∏r∈Finset.univ.erase u.row,B r=∏r∈Finset.univ.erase u.row,A r := by
    apply Finset.prod_congr rfl
    intro r hr
    apply Finset.prod_congr rfl
    intro a _
    have hn := (Finset.mem_erase.mp hr).1
    have he := hG r a
    change (G r a:ℤ)=z.1.2.2 r a+z.2.delta r a at he
    rw [delta_clean h,ite_eq_right (fun e=>hn e.1),add_zero,←hF] at he
    exact congrArg (weight d) (Int.ofNat_inj.mp he)
  change (∏r,B r)=(d:ℝ)⁻¹^4*∏r,A r
  rw [←Finset.mul_prod_erase _ B (Finset.mem_univ u.row),←Finset.mul_prod_erase _ A (Finset.mem_univ u.row),ha,hb,hs,one_mul]

theorem fresh_normalized {ι : Type*} (τ : ι→ FramedShape) (w : ι→ℝ)
    (x : Raw (fun i=>(τ i).toShape) (d:=d) (m:=m))
    (hp : (x.2.1,x.2.2.1)∈fresh (τ x.1)) (hv : valid (fun i=>(τ i).toShape) x) :
    let σ := fun i=>(τ i).toShape
    |normalized σ w x| ≤ (d:ℝ)⁻¹^2*baseWeight σ w (base σ x) := by
  dsimp only
  let σ := fun i=>(τ i).toShape
  let z := encode σ x
  have h := clean_fresh (τ x.1) _ _ x.2.2.2.1 x.2.2.2.2 hp
  have hm : mass (output σ x).2=(d:ℝ)⁻¹^4*mass (baseOutput σ (base σ x)).2 :=
    mass_clean (z:=z) h _ _ (fun _ _=>rfl) (fun r a=>congrFun (congrFun (congrArg (fun y : PinnedTable d m=>y.2.2)
      (target_eq σ x hv).symm) r) a)
  have ht : x.2.2.1=fun _=>true := congrArg (fun y : Pattern (τ x.1).toShape × (Fin 4→ Bool)=>y.2) (Finset.mem_singleton.mp hp)
  have hA : scalar σ w x=w x.1 := by dsimp only [scalar];rw [ht,linCoeff_four_true,mul_one]
  change |normalized σ w x|≤(d:ℝ)⁻¹^2*baseWeight σ w (base σ x)
  rw [normalized,hA,baseWeight,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),hm,Real.sqrt_mul (by positivity)]
  rw [show (d:ℝ)⁻¹^4=((d:ℝ)⁻¹^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  change |w x.1| * (_*_)≤_* (|w x.1| * _)
  exact le_of_eq (by ring)

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end

/-! ## `masked_energy` -/

section

/-! # Positive Fourier energy dominates a subfamily of restricted physical placements -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open DerivativeFourier.Secondary BipartiteShape

theorem energy_domination {X Z I J : Type*} [DecidableEq I] [DecidableEq J] (D : Finset X) (U : Finset Z)
    (e : X ↪ Z) (t : I ↪ J) (i : X→ I) (j : Z→ J) (a : X→ℝ) (b : Z→ℝ) (C : ℝ) (hC : 0≤ C)
    (hu : ∀x∈D,e x∈U) (ht : ∀x∈D,j (e x)=t (i x))
    (hb : ∀z∈U,0≤ b z) (ha : ∀x∈D,|a x|≤ C*b (e x)) :
    energy D i a≤ C^2 * energy U j b := by
  have hsub : (D.image i).map t ⊆ U.image j := by
    rintro _ hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨e x,hu _ hx,ht _ hx⟩
  have H (v) : |∑x∈D.filter (fun x=>i x=v),a x| ≤ ∑z∈U.filter (fun z=>j z=t v),C*b z := by
    let s := D.filter (fun x=>i x=v)
    have hex : s.map e ⊆ U.filter (fun z=>j z=t v) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hx,hv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hu x hx,(ht x hx).trans (congrArg t hv)⟩
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (fun x hx=>ha x (Finset.mem_filter.mp hx).1)).trans
    calc _ = ∑z∈s.map e,C*b z := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hex fun z hz _ => mul_nonneg hC (hb z (Finset.mem_filter.mp hz).1)
  unfold energy
  rw [Finset.mul_sum]
  calc _ ≤ ∑v∈D.image i,C^2*(∑z∈U.filter (fun z=>j z=t v),b z)^2 := by
            apply Finset.sum_le_sum
            intro v _
            rw [←mul_pow,←sq_abs (∑x∈D.filter (fun x=>i x=v),a x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Finset.mul_sum] using H v) 2
    _ = ∑v∈(D.image i).map t,C^2*(∑z∈U.filter (fun z=>j z=v),b z)^2 := (Finset.sum_map (D.image i) t (fun v=>C^2*(∑z∈U.filter (fun z=>j z=v),b z)^2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

variable {d m n : ℕ} {ι : Type*} (σ : ι→ BipartiteShape)

noncomputable def liftBase (e : Fin n ↪ Fin m) : Base σ (d:=d) (m:=n) ↪ Base σ (d:=d) (m:=m) where
  toFun x := ⟨x.1,x.2.1.trans e,x.2.2⟩
  inj' := by
    rintro ⟨i,s,c⟩ ⟨i',s',c'⟩ he
    have hi : i=i' := congrArg Sigma.fst he
    subst i'
    have hh := eq_of_heq (Sigma.mk.inj he).2
    have hr : s=s' := by
      apply Function.Embedding.ext
      intro t
      exact e.injective (congrArg (fun z : (σ i).Labeling d m => z.1 t) hh)
    exact congrArg (Sigma.mk i) (Prod.ext hr (congrArg (fun z : (σ i).Labeling d m=>z.2) hh))

noncomputable def liftTable (e : Fin n ↪ Fin m) : PinnedTable d n ↪ PinnedTable d m where
  toFun v := (v.1,v.2.1,fun r=>Function.extend e v.2.2 (fun _ _=>0) r)
  inj' := by
    intro x y he
    refine Prod.ext (congrArg (fun v : PinnedTable d m=>v.1) he) (Prod.ext (congrArg (fun v : PinnedTable d m=>v.2.1) he) ?_)
    funext r c
    have H := congrArg (fun v : PinnedTable d m=>v.2.2 (e r) c) he
    simpa only [e.injective.extend_apply] using H

theorem lift_output (e : Fin n ↪ Fin m) (x : Base σ (d:=d) (m:=n)) :
    integerOutput (baseOutput σ (liftBase σ e x))=liftTable e (integerOutput (baseOutput σ x)) := by
  let s := x.2.1
  let c := x.2.2
  let I := (σ x.1).index
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext r a
  change (place I (s.trans e) c r a:ℤ)=Function.extend e (fun r a=>(place I s c r a:ℤ)) (fun _ _=>0) r a
  by_cases hr : r∈Set.range e
  · obtain ⟨i,rfl⟩ := hr
    rw [e.injective.extend_apply]
    by_cases hi : i∈Set.range s
    · obtain ⟨u,rfl⟩ := hi
      change (place I (s.trans e) c ((s.trans e) u) a : ℤ)=(place I s c (s u) a : ℤ)
      simp only [place,(s.trans e).injective.extend_apply,s.injective.extend_apply]
    · rw [place_away_row _ _ _ _ hi,place_away_row]
      rintro ⟨u,h⟩
      exact hi ⟨u,e.injective h⟩
  · rw [Function.extend_apply' _ _ _ hr,place_away_row]
    · rfl
    · rintro ⟨u,h⟩
      exact hr ⟨s u,h⟩

theorem mass_lift (e : Fin n ↪ Fin m) (x : Base σ (d:=d) (m:=n)) :
    mass (baseOutput σ (liftBase σ e x)).2 = mass (baseOutput σ x).2 := by
  change mass (place (σ x.1).index (x.2.1.trans e) x.2.2)=mass (place (σ x.1).index x.2.1 x.2.2)
  simp only [mass_place]

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end
