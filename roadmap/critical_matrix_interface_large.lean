import roadmap.critical_matrix_interface_prices
import roadmap.critical_quadratic_occupied
import roadmap.critical_linear_clipped

/-! # The squared Frobenius norm of the first collision at large interfaces -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal NNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof DerivativeFourier
open private T from roadmap.critical_nonback_geometry
open private mkCount mkCoeff mkMode visibleRows from roadmap.critical_diagonal_two_columns
open private naturals from roadmap.critical_occupied_leading_energy
open private outputColumns visible_names_at_mode inputMass_nonneg from roadmap.critical_interface_bin
open private TreeShape from roadmap.critical_interface_tree_mass
open private bins from roadmap.critical_occupied
open private marked_pair_parseval from roadmap.critical_linear_clipped
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

theorem calibrated_weighted_rooted_pin_mass_at_order {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1 ≤ A) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ), 2*r ≤ 3*h+k → ∀ (e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i₁ i₂ : Fin d),
      A^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
      (∑ P∈(Finset.univ : Finset (Fin (m d))).powersetCard h,
        ∑ Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i₁∉Q ∧ i₂∉Q),
          rootedPinMass f e₁ i₁ P Q*rootedPinMass f e₂ i₂ P Q) ≤ C*(1/16:ℝ)^(h+k)/(d:ℝ)^r := by
  obtain ⟨C,hC,hh⟩ := calibrated_interface_prices_at_order hε hu fam (4*A) (by linarith) r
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

private noncomputable def endpointTag (o : MarkedPair f d m) :=
  (visibleSharedRows o.1 (mkCount o.2),interiorInterfaceColumns o.1 (mkCount o.2))

private theorem endpoint_tags_card (f : DerivationTree →₀ ℝ) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (E : Finset (MarkedPair f d m)) {h k : ℕ} (F : Fin m → Fin d → Fin 5)
    (good : ∀o∈E,mkMode o.1 o.2=F ∧ (endpointTag o).1.card=h ∧ (endpointTag o).2.card=k) :
    (E.image endpointTag).card≤(4*S+2)^(h+k) := by
  classical
  by_cases he : E.Nonempty
  · obtain ⟨o,ho⟩ := he
    let R := (visibleRows F).powersetCard h
    let C := (outputColumns F).powersetCard k
    have sub : E.image endpointTag⊆R×ˢC := by
      rintro p hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hf,hr,hc⟩ := good w hw
      have eq : remainingOccupiedIndex w.1 (mkCount w.2)=F := hf
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        refine ⟨fun r h => ?_,hr⟩
        obtain ⟨j,hp,_⟩ := (Finset.mem_filter.mp h).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,eq ▸ hp⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨fun c h => ?_,hc⟩
        obtain ⟨s,hp,_⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.2.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,eq ▸ hp⟩
    have names := visible_names_at_mode f cut o
    rw [(good o ho).1] at names
    have a := Nat.choose_le_pow (visibleRows F).card h
    have b := Nat.choose_le_pow (outputColumns F).card k
    calc _≤ R.card*C.card := (Finset.card_le_card sub).trans_eq (Finset.card_product R C)
         _≤(4*S+2)^h*(4*S+2)^k := by
           simp only [R,C,Finset.card_powersetCard]
           exact Nat.mul_le_mul (a.trans (Nat.pow_le_pow_left (by omega) h)) (b.trans (Nat.pow_le_pow_left names.2 k))
         _=_ := (pow_add ..).symm
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem pin_mass_weaken_columns (f : DerivationTree →₀ ℝ) (e : (t : f.support) → Fin (T t.val).circles) (i : Fin d) (P : Finset (Fin m))
    {Q Q' : Finset (Fin d)} (inc : Q⊆Q') : rootedPinMass f e i P Q'≤ rootedPinMass f e i P Q := by
  apply Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun L _ => ?_
  by_cases h : L.2 (e t)=i ∧ (∀s∈P,s∈Set.range L.1) ∧ (∀c∈Q',c∈Set.range L.2)
  · have q : L.2 (e t)=i ∧ (∀s∈P,s∈Set.range L.1) ∧ (∀c∈Q,c∈Set.range L.2) := ⟨h.1,h.2.1,fun c hc => h.2.2 c (inc hc)⟩
    rw [if_pos h,if_pos q]
  · rw [if_neg h]
    split_ifs
    · exact inputMass_nonneg f ⟨t,L⟩
    · exact le_rfl

private theorem binned_endpoint_price (f : DerivationTree →₀ ℝ) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (i j : Fin d) (h k : ℕ) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ)
    (good : ∀o∈E,o.1.source=i ∧ o.1.target=j ∧ (endpointTag o).1.card=h ∧ (endpointTag o).2.card=k) (F : Fin m → Fin d → Fin 5) :
    (∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)≤
      (4*(S:ℝ)+2)^(h+k)*
        ∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        (∑o∈(E.filter (fun o => endpointTag o=(P,Q))).filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F) := by
  classical
  let B := E.filter (fun o => mkMode o.1 o.2=F)
  let D := B.image endpointTag
  let rows := (Finset.univ : Finset (Fin m)).powersetCard h
  let cols := ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q)
  let χ := fun p => ∑o∈B.filter (fun o => endpointTag o=p),a o*mkCoeff o.1 o.2
  let M := mass (naturals F)
  have hm : 0≤ M := by dsimp [M,mass,weight];positivity
  have count : (D.card:ℝ)≤(4*(S:ℝ)+2)^(h+k) := by
    exact_mod_cast endpoint_tags_card f cut B F (fun o ho => ⟨(Finset.mem_filter.mp ho).2,(good o (Finset.mem_filter.mp ho).1).2.2⟩)
  have sub : D⊆rows×ˢcols := by
    intro p hp
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hp
    have ⟨hi,hj,hr,hc⟩ := good o (Finset.mem_filter.mp ho).1
    have hnot : i∉(endpointTag o).2 := by
      intro hh
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hh).2).2.1 hi.symm
    have hnotj : j∉(endpointTag o).2 := fun h => (Finset.mem_erase.mp h).1 hj.symm
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,hnot,hnotj⟩⟩
  have regroup := Finset.sum_fiberwise_of_maps_to (s:=B) (t:=D) (g:=endpointTag) (fun _ hy => Finset.mem_image_of_mem _ hy) (fun o => a o*mkCoeff o.1 o.2)
  change (∑p∈D,χ p)=_ at regroup
  rw [←regroup]
  have cs := mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s:=D) (f:=χ)) hm
  rw [mul_assoc,Finset.sum_mul] at cs
  apply cs.trans
  have widen := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => (χ p)^2*M) sub (fun p _ _ => mul_nonneg (sq_nonneg _) hm)
  have swap (p) : B.filter (fun o => endpointTag o=p)=(E.filter (fun o => endpointTag o=p)).filter (fun o => mkMode o.1 o.2=F) := by ext; simp [B,and_assoc,and_comm,and_left_comm]
  apply (mul_le_mul count widen (Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) hm)) (by positivity)).trans_eq
  simp only [Finset.sum_product,χ,swap,rows,cols,M]

theorem fixed_boundary_endpoint_bin (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S)
    (i j : Fin d) (B : Finset (Fin d)) (hB : B.card≤2) (h k : ℕ) (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ) (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E, EndpointInterface o i j (mkMode o.1 o.2) (endpointTag o).1 ((endpointTag o).2∪B) ∧
      (endpointTag o).1.card=h ∧ (endpointTag o).2.card=k) :
    (∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F))≤
      ((9:ℝ)^841)^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
      ∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,
        ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) j P Q := by
  classical
  let rows := (Finset.univ : Finset (Fin m)).powersetCard h
  let cols := ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q)
  let E' := fun p : Finset (Fin m) × Finset (Fin d) => E.filter (fun o => endpointTag o=p)
  let v (F) p := (∑o∈(E' p).filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F)
  let w (p : Finset (Fin m) × Finset (Fin d)) := rootedPinMass f (fun t => (T t.val).left) i p.1 p.2*rootedPinMass f (fun t => (T t.val).right) j p.1 p.2
  have wp (p) : 0≤ w p := mul_nonneg (rootedPinMass_nonneg ..) (rootedPinMass_nonneg ..)
  have each (P) (hp : P∈rows) (Q) (hq : Q∈cols) : (∑F,v F (P,Q))≤9^(840*(1+h+k))*w (P,Q) := by
    have g (o) (ho : o∈E' (P,Q)) : EndpointInterface o i j (mkMode o.1 o.2) P (Q∪B) := by
      obtain ⟨hx,e⟩ := Finset.mem_filter.mp ho
      have r := (good o hx).1
      rwa [show (endpointTag o).1=P from congrArg Prod.fst e,show (endpointTag o).2=Q from congrArg Prod.snd e] at r
    have fixed := fixed_endpoint_second f hf i j P (Q∪B) (E' (P,Q)) a (fun o ho => ha o (Finset.mem_filter.mp ho).1) g
    have l := pin_mass_weaken_columns f (fun t => (T t.val).left) i P (show Q⊆Q∪B from fun _ hc => Finset.mem_union_left _ hc)
    have r := pin_mass_weaken_columns f (fun t => (T t.val).right) j P (show Q⊆Q∪B from fun _ hc => Finset.mem_union_left _ hc)
    have hc := Finset.card_union_le Q B
    have top : (9:ℝ)^(280*(1+P.card+(Q∪B).card))≤9^(840*(1+h+k)) := by
      apply pow_le_pow_right₀ (by norm_num)
      have ph := (Finset.mem_powersetCard.mp hp).2
      have qh := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
      omega
    rw [mul_assoc] at fixed
    exact fixed.trans (mul_le_mul top (mul_le_mul l r (rootedPinMass_nonneg ..) (rootedPinMass_nonneg ..))
      (mul_nonneg (rootedPinMass_nonneg ..) (rootedPinMass_nonneg ..)) (by positivity))
  have bin := Finset.sum_le_sum (s:=Finset.univ) (fun F _ => binned_endpoint_price f cut i j h k E a (fun o ho => ⟨(good o ho).1.source,(good o ho).1.target,(good o ho).2⟩) F)
  rw [←Finset.mul_sum] at bin
  have sw : (∑F,∑P∈rows,∑Q∈cols,v F (P,Q))=∑P∈rows,∑Q∈cols,∑F,v F (P,Q) := by rw [Finset.sum_comm];exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  change _≤(4*(S:ℝ)+2)^(h+k)*(∑F,∑P∈rows,∑Q∈cols,v F (P,Q)) at bin
  rw [sw] at bin
  have pt := Finset.sum_le_sum (fun P hp => Finset.sum_le_sum (fun Q hq => each P hp Q hq))
  simp only [←Finset.mul_sum] at pt
  apply (bin.trans (mul_le_mul_of_nonneg_left pt (by positivity))).trans
  have base : 4*(S:ℝ)+2≤9*(2*(S:ℝ)+2) := by linarith [(Nat.cast_nonneg S:0≤(S:ℝ))]
  have factor := pow_le_pow_left₀ (by positivity : 0≤4*(S:ℝ)+2) base (h+k)
  have pow' : (4*(S:ℝ)+2)^(h+k)*9^(840*(1+h+k))≤((9:ℝ)^841)^(h+k+1)*(2*(S:ℝ)+2)^(h+k) := by
    apply (mul_le_mul_of_nonneg_right factor (by positivity)).trans
    rw [mul_pow,←pow_mul]
    have eq : (9:ℝ)^(h+k)*(2*(S:ℝ)+2)^(h+k)*9^(840*(1+h+k))=9^(h+k+840*(1+h+k))*(2*(S:ℝ)+2)^(h+k) := by rw [pow_add];ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right pow' (Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun Q _ => wp (P,Q))))

private noncomputable def sharedEndpointSet (z : PairRecord f d m) : Finset (Fin d) :=
  {z.source,z.target}∩sharedCols z

/-- The two fixed exterior names can occur in at most four physical
intersection sets. Summing the signed coefficients in each of these four
sets retains all the labels of the original ordered pair. -/
theorem summable_two_endpoint_bin (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    {S : ℕ} (cut : ∀t∈f.support,t.cost≤ S) (i j : Fin d) (h k : ℕ)
    (E : Finset (MarkedPair f d m)) (a : MarkedPair f d m → ℝ) (ha : ∀o∈E,|a o|≤|f o.1.1.val| * |f o.1.2.1.val|)
    (good : ∀o∈E,o.1.source=i ∧ o.1.target=j ∧ ValidCellContractions o.1 (mkCount o.2) ∧
      (endpointTag o).1.card=h ∧ (endpointTag o).2.card=k) :
    (∑F,(∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)^2*mass (naturals F))≤
      16*((9:ℝ)^841)^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
      ∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,
        ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) j P Q := by
  classical
  let boundarySets := ({i,j} : Finset (Fin d)).powerset
  let G B := E.filter (fun o => sharedEndpointSet o.1=B)
  let M (F : Fin m → Fin d → Fin 5) := mass (naturals F)
  let χ F B := ∑o∈(G B).filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2
  let U := ((9:ℝ)^841)^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*
      ∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,
        ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        rootedPinMass f (fun t => (T t.val).left) i P Q*rootedPinMass f (fun t => (T t.val).right) j P Q
  have Upos : 0≤ U := by
    dsimp [U]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun Q _ => mul_nonneg (rootedPinMass_nonneg ..) (rootedPinMass_nonneg ..)
  have paircard : ({i,j} : Finset (Fin d)).card≤2 := Finset.card_le_two
  have card : (boundarySets.card:ℝ)≤4 := by
    have c : boundarySets.card≤4 := by change ({i,j} : Finset (Fin d)).powerset.card≤4;rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) paircard
    exact_mod_cast c
  have values {o} (ho : o∈E) : sharedEndpointSet o.1∈boundarySets := by
    apply Finset.mem_powerset.mpr
    have ⟨hi,hj,_⟩ := good o ho
    simpa only [←hi,←hj] using (show sharedEndpointSet o.1⊆{o.1.source,o.1.target} from fun _ h => (Finset.mem_inter.mp h).1)
  have split (F) : (∑o∈E.filter (fun o => mkMode o.1 o.2=F),a o*mkCoeff o.1 o.2)=∑B∈boundarySets,χ F B := by
    rw [←Finset.sum_fiberwise_of_maps_to (s:=E.filter (fun o => mkMode o.1 o.2=F)) (t:=boundarySets) (g:=fun o => sharedEndpointSet o.1)
      (fun _ hh => values (Finset.mem_filter.mp hh).1) (fun o => a o*mkCoeff o.1 o.2)]
    apply Finset.sum_congr rfl
    intro B _
    dsimp only [χ,G]
    congr 1
    ext
    simp [and_left_comm,and_comm,and_assoc]
  have fixed (B) (hB : B∈boundarySets) : (∑F,(χ F B)^2*M F)≤ U := by
    have hb := (Finset.card_le_card (Finset.mem_powerset.mp hB)).trans paircard
    apply fixed_boundary_endpoint_bin f hf cut i j B hb h k (G B) a (fun _ hh => ha _ (Finset.mem_filter.mp hh).1)
    intro o ho
    have ⟨he,hpin⟩ := Finset.mem_filter.mp ho
    have ⟨h₁,h₂,hK,rows,cols⟩ := good o he
    refine ⟨⟨h₁,h₂,hK,rfl,rfl,?_⟩,rows,cols⟩
    change (endpointTag o).2∪sharedEndpointSet o.1=_
    rw [hpin]
  have point (F) : (∑B∈boundarySets,χ F B)^2*M F≤4*∑B∈boundarySets,(χ F B)^2*M F := by
    have p := sq_sum_le_card_mul_sum_sq (s:=boundarySets) (f:=χ F)
    have mm : 0≤ M F := by dsimp [M,mass,weight];positivity
    rw [←Finset.sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.trans (mul_le_mul_of_nonneg_right card (Finset.sum_nonneg fun _ _ => sq_nonneg _))) mm
  simp_rw [split]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun F _ => point F)).trans
  rw [←Finset.mul_sum,Finset.sum_comm]
  have u := (Finset.sum_le_sum fixed).trans_eq (by simp only [Finset.sum_const,nsmul_eq_mul] : (∑_∈boundarySets,U)=boundarySets.card*U)
  have hbound := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right card Upos)) (by norm_num : (0:ℝ)≤4)
  exact hbound.trans_eq (by dsimp [U];ring)

private theorem second_of_endpoint_bins {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d m : ℕ} (D : ℝ) (hD : 0≤ D)
    (Y : Ω → ℝ) (X : ℕ × ℕ → Ω → ℝ) (hI : ∀w,Integrable (fun v => (X w v)^2) μ)
    (hS : ∀v,Y v=∑w∈bins d m,X w v)
    (hb : ∀w,(∫v,(X w v)^2 ∂μ)≤ D*(1/16:ℝ)^(w.1+w.2)) : (∫v,(Y v)^2 ∂μ)≤16*D := by
  let T := bins d m
  have point (v) : (Y v)^2≤4*∑w∈T,(geometric w)⁻¹*(X w v)^2 := by
    rw [hS]
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun w=>Real.sqrt (geometric w)) (fun w=>X w v/Real.sqrt (geometric w))
    simp_rw [show ∀w,Real.sqrt (geometric w)*(X w v/Real.sqrt (geometric w))=X w v by intro w;field_simp [(Real.sqrt_pos.mpr (geometric_pos w)).ne'],
      div_pow,Real.sq_sqrt (geometric_pos _).le,div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (geometric_sum d m) (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (geometric_pos _).le) (sq_nonneg _)))
  have int w : Integrable (fun v => (geometric w)⁻¹*(X w v)^2) μ := (hI w).const_mul _
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) ((integrable_finsetSum T (fun w _ => int w)).const_mul 4) (ae_of_all μ point)).trans
  rw [integral_const_mul,integral_finsetSum T (fun w _ => int w)]
  simp_rw [integral_const_mul]
  have term (w) : (geometric w)⁻¹*(∫v,(X w v)^2 ∂μ)≤ D*geometric w := by
    have hp : (1/16:ℝ)^(w.1+w.2)≤ geometric w^2 := by
      rw [geometric,←pow_mul,mul_comm (w.1+w.2) 2,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    apply (mul_le_mul_of_nonneg_left (hb w) (inv_nonneg.mpr (geometric_pos w).le)).trans
    calc _ ≤ (geometric w)⁻¹*(D*(geometric w)^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hD) (inv_nonneg.mpr (geometric_pos w).le)
         _ = _ := by field_simp [(geometric_pos w).ne']
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => term w)) (by norm_num : (0:ℝ)≤4)).trans
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geometric_sum d m) hD) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

private noncomputable def endpointCounts (o : MarkedPair f d m) := ((endpointTag o).1.card,(endpointTag o).2.card)

private theorem endpointCounts_mem (o : MarkedPair f d m) : endpointCounts o∈bins d m := by
  have r := Finset.card_le_univ (endpointTag o).1
  have c := Finset.card_le_univ (endpointTag o).2
  simp only [Fintype.card_fin] at r c
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le r),Finset.mem_range.mpr (Nat.lt_succ_of_le c)⟩

/-- All signed two-tree Wick bins with 3h+k ≥ 2r gain r inverse powers
of the ambient dimension in each matrix-entry second moment. -/
theorem calibrated_endpoint_entry_second {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (r : ℕ) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (keep : PairRecord f d (m d) → (Fin (m d) → Fin d → ℕ) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z K,P z → ValidCellContractions z K → keep z K → 2*r≤3*(visibleSharedRows z K).card+(interiorInterfaceColumns z K).card) →
      ∀i j,(∫v,(matrixContractionSector f a P keep v i j)^2 ∂gaussianSample d (m d))≤ C/(d:ℝ)^r := by
  classical
  obtain ⟨C,hC,H⟩ := calibrated_weighted_rooted_pin_mass_at_order hε hu hs fam ((9:ℝ)^841) (one_le_pow₀ (by norm_num)) r
  refine ⟨256*C,by positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d bound ⟨_,_,hb,_⟩ f a P keep ha hp i j
  let S := (witness hε hu).size d
  have proper : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  have cut : ∀t∈f.support,t.cost≤ S := retained_support_cost _ _ _ _
  let E := Finset.univ.filter (fun o : MarkedPair f d (m d) =>
    ((P o.1 ∧ o.1.source=i ∧ o.1.target=j) ∧ ValidCellContractions o.1 (mkCount o.2)) ∧ keep o.1 (mkCount o.2))
  let D (w : ℕ×ℕ) := E.filter (fun o => endpointCounts o=w)
  let A (o : MarkedPair f d (m d)) := a o.1.1 o.1.2.1
  let X (w : ℕ×ℕ) (v : Fin (m d) → Fin d → ℝ) := ∑o∈D w,A o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v
  let Y v := matrixContractionSector f a P keep v i j
  have hI w : Integrable (fun v => (X w v)^2) (gaussianSample d (m d)) :=
    ((IsPolyFn.sum (D w) (fun o _ => (basis_poly _).smul _)).pow 2).integrable
  have sum v : Y v=∑w∈bins d (m d),X w v := by
    exact (Finset.sum_fiberwise_of_maps_to (s:=E) (t:=bins d (m d)) (g:=endpointCounts) (fun o _ => endpointCounts_mem o)
      (fun o => A o*mkCoeff o.1 o.2*basis (naturals (mkMode o.1 o.2)) v)).symm
  have info {w} {o : MarkedPair f d (m d)} (ho : o∈D w) :
      (o.1.source=i ∧ o.1.target=j ∧ ValidCellContractions o.1 (mkCount o.2) ∧ (endpointTag o).1.card=w.1 ∧ (endpointTag o).2.card=w.2) ∧
        2*r≤3*w.1+w.2 := by
    have ⟨he,hbin⟩ := Finset.mem_filter.mp ho
    have ⟨⟨⟨p,h₁,h₂⟩,valid⟩,use⟩ := (Finset.mem_filter.mp he).2
    have low := hp o.1 (mkCount o.2) p valid use
    have hr : (endpointTag o).1.card=w.1 := congrArg Prod.fst hbin
    have hc : (endpointTag o).2.card=w.2 := congrArg Prod.snd hbin
    refine ⟨⟨h₁,h₂,valid,hr,hc⟩,?_⟩
    change 2*r≤3*(endpointTag o).1.card+(endpointTag o).2.card at low
    rwa [hr,hc] at low
  have bin (w) : (∫v,(X w v)^2 ∂gaussianSample d (m d))≤(16*C/(d:ℝ)^r)*(1/16:ℝ)^(w.1+w.2) := by
    by_cases he : (D w).Nonempty
    · obtain ⟨o,ho⟩ := he
      have mask (z) (_ : z∈D w) : |A z|≤|f z.1.1.val| * |f z.1.2.1.val| := by
        rw [←abs_mul,←sq_le_sq]
        exact ha ..
      have geom := summable_two_endpoint_bin f proper cut i j w.1 w.2 (D w) A mask (fun _ h => (info h).1)
      have mass := mul_le_mul_of_nonneg_left (bound w.1 w.2 (info ho).2 (fun t => (T t.val).left) (fun t => (T t.val).right) i j) (by norm_num : (0:ℝ)≤16)
      simp only [←mul_assoc] at mass
      exact (marked_pair_parseval (D w) A).le.trans (geom.trans (mass.trans_eq (by ring)))
    · simp [X,Finset.not_nonempty_iff_eq_empty.mp he];positivity
  exact (second_of_endpoint_bins (gaussianSample d (m d)) _ (by positivity) Y X hI sum bin).trans_eq (by ring)

/-- The squared Frobenius norm of the complete six-weight sector is O(1/d).
This gives the same operator radius d^(-1/2+η) as the critical theorem. -/
theorem calibrated_endpoint_frobenius_second {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (keep : PairRecord f d (m d) → (Fin (m d) → Fin d → ℕ) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z K,P z → ValidCellContractions z K → keep z K → 6≤3*(visibleSharedRows z K).card+(interiorInterfaceColumns z K).card) →
      let A := matrixContractionSector f a P keep
      (∫v,frobInner (A v) (A v) ∂gaussianSample d (m d))≤ C/d := by
  obtain ⟨C,hC,HC⟩ := calibrated_endpoint_entry_second hε hu hs fam 3
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,eventually_ge_atTop 1] with d he hd f a P keep ha hp A
  have pos : (0:ℝ)< d := by exact_mod_cast hd
  have iI (i j) : Integrable (fun v => (A v i j)^2) (gaussianSample d (m d)) := ((matrixContractionSector_poly f a P keep i j).pow 2).integrable
  simp only [frobInner_eq_sum,←sq]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => iI i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => iI _ j)]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he a P keep ha hp i j))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end EllipsoidFitting.Roadmap.FirstFluctuation
