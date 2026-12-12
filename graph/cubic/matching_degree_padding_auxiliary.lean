import graph.cubic.matching
import graph.alternating.matching
import graph.cubic.matching_scalar_alphabet_bound

/-!
# Matching degree padding auxiliary

This module collects the following parts, each in its own section:

- `matching_word_alphabet`: Finite sharp alphabet for a cubic component word
- `matching_component_count`: Component-sensitive count of genuine cubic original matchings
- `matching_physical_row_count`: Cubic component count on literal physical root-port fibers
- `matching_degree_padding_ports`: Literal ports for deterministic cubic degree padding
- `matching_degree_padding_auxiliary`: Fixed auxiliary mates for cubic degree padding
-/

/-! ## `matching_word_alphabet` -/

section

/-! # Finite sharp alphabet for a cubic component word

Discoveries use original physical row addresses. Closures use only a
bounded rank in the component. Their chronology is one binary word; the
original event list is recovered from these three literal queues.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
open AlternatingSlots.Canonical
variable {R : Type*} [Fintype R]

def eventFlags : List (Event R)→ List Bool
  | []=>[]
  | Event.discover _ _::L=> true::eventFlags L
  | Event.close _ _::L=> false::eventFlags L

def discoveryQueue : List (Event R)→ List (R×Fin 3)
  | []=>[]
  | Event.discover r u::L=>(r,u)::discoveryQueue L
  | Event.close _ _::L=> discoveryQueue L

def closureQueue : List (Event R)→ List (ℕ×Fin 3)
  | []=>[]
  | Event.discover _ _::L=> closureQueue L
  | Event.close j u::L=>(j,u)::closureQueue L

omit [Fintype R] in
def eventQueuesDecode : List Bool→ List (R×Fin 3)→ List (ℕ×Fin 3)→ Option (List (Event R))
  | [],[],[]=> some []
  | true::F,(r,u)::D,C=>(eventQueuesDecode F D C).map (Event.discover r u::·)
  | false::F,D,(j,u)::C=>(eventQueuesDecode F D C).map (Event.close j u::·)
  | _,_,_=> none

 omit [Fintype R] in
 theorem eventQueuesDecode_actual (L : List (Event R)) :
    eventQueuesDecode (eventFlags L) (discoveryQueue L) (closureQueue L)=some L:=by
  induction L with
  | nil=> rfl
  | cons e L ih=> cases e <;> simp only [eventFlags,discoveryQueue,closureQueue,eventQueuesDecode,ih,Option.map_some]

 omit [Fintype R] in
 theorem event_queues_injective (L M : List (Event R))
    (hF : eventFlags L=eventFlags M) (hD : discoveryQueue L=discoveryQueue M)
    (hC : closureQueue L=closureQueue M) : L=M:=by
  apply Option.some.inj
  rw [←eventQueuesDecode_actual L,←eventQueuesDecode_actual M,hF,hD,hC]

 omit [Fintype R] in
 theorem eventFlags_length (L : List (Event R)) : (eventFlags L).length=L.length:=by
  induction L with
  | nil=> rfl
  | cons e L ih=> cases e <;> simp only [eventFlags,List.length_cons,ih]

 omit [Fintype R] in
 theorem discoveryQueue_length (L : List (Event R)) : (discoveryQueue L).length=discoveries L:=by
  induction L with
  | nil=> rfl
  | cons e L ih=> cases e <;> simp only [discoveryQueue,discoveries,List.length_cons,ih]

 omit [Fintype R] in
 theorem closureQueue_length (L : List (Event R)) : (closureQueue L).length=closures L:=by
  induction L with
  | nil=> rfl
  | cons e L ih=> cases e <;> simp only [closureQueue,closures,List.length_cons,ih]

omit [Fintype R] in
noncomputable def boundedClosureQueue (m : ℕ) (L : List (Event R))
    (h : ∀j u,Event.close j u∈L→ j< m) : List (Fin m×Fin 3):=
  match L with
  | []=>[]
  | Event.discover _r _u::L=> boundedClosureQueue m L (fun j v hv=> h j v (List.mem_cons_of_mem _ hv))
  | Event.close j u::L=>(⟨j,h j u (List.mem_cons_self)⟩,u)::
      boundedClosureQueue m L (fun j v hv=> h j v (List.mem_cons_of_mem _ hv))

 omit [Fintype R] in
 theorem boundedClosureQueue_forget (m : ℕ) (L : List (Event R))
    (h : ∀j u,Event.close j u∈L→ j< m) :
    (boundedClosureQueue m L h).map (fun a=>(a.1.val,a.2))=closureQueue L:=by
  induction L with
  | nil=> rfl
  | cons e L ih=> cases e <;> simp only [boundedClosureQueue,closureQueue,List.map_cons,ih]

 omit [Fintype R] in
 theorem boundedClosureQueue_length (m : ℕ) (L : List (Event R))
    (h : ∀j u,Event.close j u∈L→ j< m) :
    (boundedClosureQueue m L h).length=closures L:=by
  have he:=congrArg List.length (boundedClosureQueue_forget m L h)
  simpa only [List.length_map,closureQueue_length] using he

abbrev ComponentWord (R : Type*) (m : ℕ):=
  {L : List (Event R)//discoveries L=m-1 ∧ closures L=m/2 ∧
    (∀j u,Event.close j u∈L→ j< m)}

abbrev ComponentWordCode (R : Type*) (m : ℕ):=
  FixedList Bool ((m-1)+m/2) ×
    (FixedList (R×Fin 3) (m-1) × FixedList (Fin m×Fin 3) (m/2))

noncomputable def componentWordCode (m : ℕ) (L : ComponentWord R m) : ComponentWordCode R m:=
  (⟨eventFlags L.val,by rw [eventFlags_length,←event_counts_add,L.property.1,L.property.2.1]⟩,
    ⟨discoveryQueue L.val,by rw [discoveryQueue_length,L.property.1]⟩,
    ⟨boundedClosureQueue m L.val L.property.2.2,by rw [boundedClosureQueue_length,L.property.2.1]⟩)

 omit [Fintype R] in
 theorem componentWordCode_injective (m : ℕ) : Function.Injective (componentWordCode (R:=R) m):=by
  intro L M he
  have hF:=congrArg (fun z : ComponentWordCode R m=> z.1.val) he
  have hD:=congrArg (fun z : ComponentWordCode R m=> z.2.1.val) he
  have hB:=congrArg (fun z : ComponentWordCode R m=> z.2.2.val) he
  change eventFlags L.val=eventFlags M.val at hF
  change discoveryQueue L.val=discoveryQueue M.val at hD
  change boundedClosureQueue m L.val L.property.2.2=boundedClosureQueue m M.val M.property.2.2 at hB
  have hC:=congrArg (List.map (fun a : Fin m×Fin 3=>(a.1.val,a.2))) hB
  rw [boundedClosureQueue_forget,boundedClosureQueue_forget] at hC
  exact Subtype.ext (event_queues_injective L.val M.val hF hD hC)

noncomputable instance componentWordFinite (m : ℕ) : Finite (ComponentWord R m):=
  Finite.of_injective (componentWordCode m) (componentWordCode_injective m)

 theorem componentWord_card_le (m : ℕ) :
    Nat.card (ComponentWord R m)≤
      2^((m-1)+m/2)*(3*Fintype.card R)^(m-1)*(3*m)^(m/2):=by
  have h:=Nat.card_le_card_of_injective (componentWordCode (R:=R) m) (componentWordCode_injective m)
  have hc : Nat.card (ComponentWordCode R m)=
      2^((m-1)+m/2)*(3*Fintype.card R)^(m-1)*(3*m)^(m/2):=by
    rw [Nat.card_prod,Nat.card_prod,fixedList_card,fixedList_card,fixedList_card,
      Nat.card_prod,Nat.card_prod]
    simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_fin]
    ring
  exact h.trans_eq hc

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_component_count` -/

section

/-! # Component-sensitive count of genuine cubic original matchings

The independent code contains only the actual ordered component sizes and
the three finite event queues in each component. Roots are computed from
previously recovered rows. Hence no component permutation, extra root
address, or independently supplied connectivity certificate is counted.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
universe u
open AlternatingSlots.Canonical
variable {R : Type*} [Fintype R]

abbrev CubicSizeProfile (K c : ℕ):=
  {L : ListLengthProfile c K//∀m∈L.val,2≤ m ∧ Even m}

noncomputable instance cubicSizeProfileFinite (K c : ℕ) : Finite (CubicSizeProfile K c):=inferInstance

def PacketWords (R : Type u) : List ℕ→ Type u
  | []=> PUnit
  | m::L=> ComponentWord R m×PacketWords R L

noncomputable instance packetWordsFinite (L : List ℕ) : Finite (PacketWords R L):=by
  induction L with
  | nil=> unfold PacketWords;infer_instance
  | cons m L ih=> unfold PacketWords;infer_instance

def packetWordsDecode : (L : List ℕ)→ PacketWords R L→ List (ComponentPacket R)
  | [],_=>[]
  | m::L,W=>⟨m,W.1.val⟩::packetWordsDecode L W.2

omit [Fintype R] in
noncomputable def packetWordsOfRecord : (L : List (ComponentPacket R))→
    (∀C∈L,PacketProfile C)→ PacketWords R (L.map ComponentPacket.size)
  | [],_=> PUnit.unit
  | C::L,h=>(⟨C.word,(h C (List.mem_cons_self)).2.2⟩,
      packetWordsOfRecord L (fun D hD=> h D (List.mem_cons_of_mem _ hD)))

 omit [Fintype R] in
 theorem packetWordsDecode_actual (L : List (ComponentPacket R)) (h : ∀C∈L,PacketProfile C) :
    packetWordsDecode (L.map ComponentPacket.size) (packetWordsOfRecord L h)=L:=by
  induction L with
  | nil=> rfl
  | cons C L ih=>
    cases C with
    | mk m w=>
      change (⟨m,w⟩ : ComponentPacket R)::
          packetWordsDecode (L.map ComponentPacket.size)
            (packetWordsOfRecord L (fun D hD=>h D (List.mem_cons_of_mem _ hD)))=
        (⟨m,w⟩ : ComponentPacket R)::L
      exact congrArg (List.cons (⟨m,w⟩ : ComponentPacket R)) (ih _)

abbrev CubicCode (R : Type*) (K c : ℕ):=ΣL : CubicSizeProfile K c,PacketWords R L.val.val
noncomputable instance cubicCodeFinite (K c : ℕ) : Finite (CubicCode R K c):=inferInstance

abbrev CubicFamily (R : Type*) (c : ℕ):=
  {P : Pairing R//Nat.card (Quotient (MatchingFiber.imageSetoid P Prod.fst))=c}

noncomputable def cubicCode (c : ℕ) (P : CubicFamily R c) : CubicCode R (Fintype.card R) c:=by
  let L:=globalRecord P.val
  have hp : ∀C∈L,PacketProfile C:=globalRecord_profiles P.val
  let S : CubicSizeProfile (Fintype.card R) c:=⟨
    ⟨L.map ComponentPacket.size,by
      constructor
      · simpa only [List.length_map] using ((globalRecord_length P.val).trans P.property)
      · exact globalRecord_size_sum P.val⟩,by
    intro m hm
    obtain ⟨C,hC,he⟩:=List.mem_map.mp hm
    subst m
    exact ⟨(hp C hC).1,(hp C hC).2.1⟩⟩
  exact ⟨S,packetWordsOfRecord L hp⟩

 theorem cubicCode_injective (c : ℕ) : Function.Injective (cubicCode (R:=R) c):=by
  intro P G he
  have hrecord:=congrArg (fun Z : CubicCode R (Fintype.card R) c=> packetWordsDecode Z.1.val.val Z.2) he
  change packetWordsDecode ((globalRecord P.val).map ComponentPacket.size)
      (packetWordsOfRecord (globalRecord P.val) (globalRecord_profiles P.val))=
    packetWordsDecode ((globalRecord G.val).map ComponentPacket.size)
      (packetWordsOfRecord (globalRecord G.val) (globalRecord_profiles G.val)) at hrecord
  rw [packetWordsDecode_actual,packetWordsDecode_actual] at hrecord
  exact Subtype.ext (globalRecord_injective hrecord)

noncomputable instance cubicFamilyFinite (c : ℕ) : Finite (CubicFamily R c):=
  Finite.of_injective (cubicCode c) (cubicCode_injective c)

 theorem packetWords_card_le (L : List ℕ) :
    Nat.card (PacketWords R L)≤
      (L.map (fun m=>2^((m-1)+m/2)*(3*Fintype.card R)^(m-1)*(3*m)^(m/2))).prod:=by
  induction L with
  | nil=> simp [PacketWords]
  | cons m L ih=>
    rw [PacketWords,Nat.card_prod,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (componentWord_card_le m) ih

private theorem size_length_charge (L : List ℕ) (h : ∀m∈L,2≤ m) : 2*L.length≤ L.sum:=by
  induction L with
  | nil=> simp
  | cons m L ih=>
    have hm:=h m (List.mem_cons_self)
    have ht:=ih (fun n hn=> h n (List.mem_cons_of_mem _ hn))
    simp only [List.length_cons,List.sum_cons]
    omega

 theorem cubicSizeProfile_card_le (K c : ℕ) : Nat.card (CubicSizeProfile K c)≤4^K:=by
  by_cases hc : c≤ K
  · have h:=Nat.card_le_card_of_injective
      (fun L : CubicSizeProfile K c=> L.val) (fun _ _ he=> Subtype.ext he)
    calc
      _≤(c+K-1).choose K:=h.trans (listLengthProfile_card_le c K)
      _≤2^(c+K-1):=Nat.choose_le_two_pow _ _
      _≤2^(2*K):=Nat.pow_le_pow_right (by omega) (by omega)
      _=4^K:=by rw [pow_mul];rfl
  · let : IsEmpty (CubicSizeProfile K c):=⟨fun L=> by
      have h:=size_length_charge L.val.val (fun m hm=>(L.property m hm).1)
      rw [L.val.property.1,L.val.property.2] at h
      omega⟩
    simp

 theorem cubicCode_card_le (K c : ℕ) (hR : Fintype.card R=K) :
    Nat.card (CubicCode R K c)≤512^K*K^(3*K/2-2*c):=by
  let : Fintype (CubicSizeProfile K c):=Fintype.ofFinite _
  have hlocal (L : CubicSizeProfile K c) :
      Nat.card (PacketWords R L.val.val)≤128^K*K^(3*K/2-2*c):=by
    have h:=packetWords_card_le (R:=R) L.val.val
    rw [hR] at h
    have hb:=CubicMatchingScalar.component_queue_alphabet_list_le L.val.val K
      (fun m hm=>(L.property m hm).1) (fun m hm=>(L.property m hm).2) L.val.property.2
    rw [L.val.property.1] at hb
    exact h.trans hb
  calc
    _=∑L : CubicSizeProfile K c,Nat.card (PacketWords R L.val.val):=Nat.card_sigma
    _≤∑_L : CubicSizeProfile K c,128^K*K^(3*K/2-2*c):=Finset.sum_le_sum (fun L _=> hlocal L)
    _=Nat.card (CubicSizeProfile K c)*(128^K*K^(3*K/2-2*c)):=by
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    _≤4^K*(128^K*K^(3*K/2-2*c)):=Nat.mul_le_mul_right _ (cubicSizeProfile_card_le K c)
    _=512^K*K^(3*K/2-2*c):=by rw [show (512 : ℕ)=4*128 by norm_num,mul_pow];ring

/-- The exponent depends on the TRUE original matching component count. -/
 theorem cubicFamily_card_le (c : ℕ) :
    Nat.card (CubicFamily R c)≤512^(Fintype.card R)*(Fintype.card R)^(3*Fintype.card R/2-2*c):=by
  exact (Nat.card_le_card_of_injective (cubicCode c) (cubicCode_injective c)).trans
    (cubicCode_card_le (Fintype.card R) c rfl)

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_physical_row_count` -/

section

/-! # Cubic component count on literal physical root-port fibers

The three ports are constructed from the original physical row fibers.
Conjugating the original matching preserves its actual mate-generated row
setoid exactly. This applies the cubic code without choosing an independent
terminal component relation.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]

noncomputable def cubicFiberChart (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3) (r : R) :
    {x : X//f x=r}≃Fin 3:=
  Fintype.equivOfCardEq (by rw [←Nat.card_eq_fintype_card,h,Fintype.card_fin])

omit [Fintype R] in
noncomputable def physicalCubicChart (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3) : X≃Port R:=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv (cubicFiberChart f h))

 omit [Fintype R] in
 theorem physicalCubicChart_row (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3) (x : X) :
    (physicalCubicChart f h x).1=f x:=rfl

omit [Fintype R] in
noncomputable def physicalCubicMatching (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3)
    (P : Wick.Pairing (id : X→ X)) : Pairing R:=plainMatchingEquiv (physicalCubicChart f h) P

 omit [Fintype R] in
 theorem physicalCubicMatching_mate (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3)
    (P : Wick.Pairing (id : X→ X)) (x : X) :
    (physicalCubicMatching f h P).val (physicalCubicChart f h x)=physicalCubicChart f h (P.val x):=
  plainMatchingEquiv_apply (physicalCubicChart f h) P x

 omit [Fintype R] in
 theorem physicalCubicMatching_setoid (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3)
    (P : Wick.Pairing (id : X→ X)) :
    imageSetoid (physicalCubicMatching f h P) Prod.fst=imageSetoid P f:=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge z=>
      obtain ⟨x,rfl⟩:=(physicalCubicChart f h).surjective z
      change (imageSetoid P f).r
        ((physicalCubicMatching f h P).val (physicalCubicChart f h x)).1 (physicalCubicChart f h x).1
      rw [physicalCubicMatching_mate,physicalCubicChart_row,physicalCubicChart_row]
      exact Relation.EqvGen.rel _ _ (EdgeStep.edge x)
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      have hz : (imageSetoid (physicalCubicMatching f h P) Prod.fst).r
          ((physicalCubicMatching f h P).val (physicalCubicChart f h x)).1 (physicalCubicChart f h x).1:=
        Relation.EqvGen.rel _ _ (EdgeStep.edge (physicalCubicChart f h x))
      rw [physicalCubicMatching_mate,physicalCubicChart_row,physicalCubicChart_row] at hz
      exact hz

abbrev PhysicalCubicFamily (f : X→ R) (c : ℕ):=
  {P : Wick.Pairing (id : X→ X)//Nat.card (Quotient (imageSetoid P f))=c}

noncomputable def physicalCubicFamilyCode (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3)
    (c : ℕ) (P : PhysicalCubicFamily f c) : CubicFamily R c:=
  ⟨physicalCubicMatching f h P.val,by rw [physicalCubicMatching_setoid];exact P.property⟩

 omit [Fintype R] in
 theorem physicalCubicFamilyCode_injective (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3)
    (c : ℕ) : Function.Injective (physicalCubicFamilyCode f h c):=by
  intro P G he
  apply Subtype.ext
  exact (plainMatchingEquiv (physicalCubicChart f h)).injective (congrArg Subtype.val he)

 theorem physicalCubicFamily_card_le (f : X→ R) (h : ∀r,Nat.card {x : X//f x=r}=3) (c : ℕ) :
    Nat.card (PhysicalCubicFamily f c)≤
      512^(Fintype.card R)*(Fintype.card R)^(3*Fintype.card R/2-2*c):=by
  exact (Nat.card_le_card_of_injective (physicalCubicFamilyCode f h c)
    (physicalCubicFamilyCode_injective f h c)).trans (cubicFamily_card_le c)

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_degree_padding_ports` -/

section

/-! # Literal ports for deterministic cubic degree padding

Each original terminal port retains its own address. Degrees zero and
four split into two cubic row labels; an odd deficiency set receives one
fixed dummy row. All added labels inject into the actual noncubic rows,
so no extra baseline row choice is introduced.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.DegreePadding
variable {R : Type} [Fintype R]
abbrev Original (d : R→ Fin 5):=Σr : R,Fin (d r).val
abbrev SplitRow (d : R→ Fin 5):={r : R//d r=0 ∨ d r=4}
abbrev TwoRow (d : R→ Fin 5):={r : R//d r=2}
abbrev OddRow (d : R→ Fin 5):={_u : Unit//Odd (Fintype.card (TwoRow d))}
abbrev NoncubicRow (d : R→ Fin 5):={r : R//d r≠3}
abbrev Row (d : R→ Fin 5):=R⊕(SplitRow d⊕OddRow d)
abbrev Port (d : R→ Fin 5):=Row d×Fin 3

noncomputable def underlying (d : R→ Fin 5) : Row d→ Option R
  | Sum.inl r=> some r
  | Sum.inr (Sum.inl r)=> some r.val
  | Sum.inr (Sum.inr _)=> none

noncomputable def original (d : R→ Fin 5) (x : Original d) : Port d:=
  if hd : d x.1=4 then
    if hx : x.2.val<2 then (Sum.inl x.1,⟨x.2.val,by omega⟩)
    else (Sum.inr (Sum.inl ⟨x.1,Or.inr hd⟩),⟨x.2.val-2,by
      have hh:=x.2.isLt
      have h4 : (d x.1).val=4:=congrArg Fin.val hd
      omega⟩)
  else (Sum.inl x.1,⟨x.2.val,by
    have hh:=x.2.isLt
    have hbound:=(d x.1).isLt
    have h4 : (d x.1).val≠4:=fun he=> hd (Fin.ext he)
    omega⟩)

 theorem original_underlying (d : R→ Fin 5) (x : Original d) :
    underlying d (original d x).1=some x.1:=by
  by_cases hd : d x.1=4
  · by_cases hx : x.2.val<2
    · simp only [original,dite_eq_left hd,dite_eq_left hx,underlying]
    · simp only [original,dite_eq_left hd,dite_eq_right hx,underlying]
  · simp only [original,dite_eq_right hd,underlying]

 theorem original_injective (d : R→ Fin 5) : Function.Injective (original d):=by
  intro x y he
  have hr:=congrArg (fun z : Port d=> underlying d z.1) he
  rw [original_underlying,original_underlying] at hr
  have heq:=Option.some.inj hr
  rcases x with ⟨r,u⟩
  rcases y with ⟨s,v⟩
  dsimp only at heq
  subst s
  apply congrArg (Sigma.mk r)
  apply Fin.ext
  by_cases hd : d r=4
  · by_cases hu : u.val<2
    · by_cases hv : v.val<2
      · have h:=congrArg (fun z : Port d=> z.2.val) he
        simpa only [original,dite_eq_left hd,dite_eq_left hu,dite_eq_left hv] using h
      · have h:=congrArg Prod.fst he
        simp only [original,dite_eq_left hd,dite_eq_left hu,dite_eq_right hv] at h
        cases h
    · by_cases hv : v.val<2
      · have h:=congrArg Prod.fst he
        simp only [original,dite_eq_left hd,dite_eq_right hu,dite_eq_left hv] at h
        cases h
      · have h:=congrArg (fun z : Port d=> z.2.val) he
        simp only [original,dite_eq_left hd,dite_eq_right hu,dite_eq_right hv] at h
        have hu4:=u.isLt
        have hv4:=v.isLt
        have hd4 : (d r).val=4:=congrArg Fin.val hd
        omega
  · have h:=congrArg (fun z : Port d=> z.2.val) he
    simpa only [original,dite_eq_right hd] using h

 theorem original_range_old (d : R→ Fin 5) (r : R) (u : Fin 3) :
    (Sum.inl r,u)∈Set.range (original d) ↔ u.val<(if d r=4 then 2 else (d r).val):=by
  constructor
  · rintro ⟨⟨s,v⟩,he⟩
    have hr:=congrArg (fun z : Port d=> underlying d z.1) he
    rw [original_underlying] at hr
    change some s=some r at hr
    have hsr:=Option.some.inj hr
    subst s
    by_cases hd : d r=4
    · by_cases hv : v.val<2
      · have h:=congrArg (fun z : Port d=> z.2.val) he
        simp only [original,dite_eq_left hd,dite_eq_left hv] at h
        rw [ite_eq_left hd]
        omega
      · have h:=congrArg Prod.fst he
        simp only [original,dite_eq_left hd,dite_eq_right hv] at h
        cases h
    · have h:=congrArg (fun z : Port d=> z.2.val) he
      simp only [original,dite_eq_right hd] at h
      rw [ite_eq_right hd]
      exact h ▸ v.isLt
  · intro hu
    by_cases hd : d r=4
    · rw [ite_eq_left hd] at hu
      let v : Fin (d r).val:=⟨u.val,by have h:=congrArg Fin.val hd;omega⟩
      refine ⟨⟨r,v⟩,?_⟩
      have hv : v.val<2:=hu
      apply Prod.ext
      · simp only [original,dite_eq_left hd,dite_eq_left hv]
      · apply Fin.ext
        simp only [original,dite_eq_left hd,dite_eq_left hv,v]
    · rw [ite_eq_right hd] at hu
      refine ⟨⟨r,⟨u.val,hu⟩⟩,?_⟩
      apply Prod.ext
      · simp only [original,dite_eq_right hd]
      · apply Fin.ext
        simp only [original,dite_eq_right hd]

 theorem original_range_split (d : R→ Fin 5) (r : SplitRow d) (u : Fin 3) :
    (Sum.inr (Sum.inl r),u)∈Set.range (original d) ↔ d r.val=4 ∧ u.val<2:=by
  constructor
  · rintro ⟨⟨s,v⟩,he⟩
    have hr:=congrArg (fun z : Port d=> underlying d z.1) he
    rw [original_underlying] at hr
    change some s=some r.val at hr
    have hsr:=Option.some.inj hr
    subst s
    by_cases hd : d r.val=4
    · by_cases hv : v.val<2
      · have h:=congrArg Prod.fst he
        simp only [original,dite_eq_left hd,dite_eq_left hv] at h
        cases h
      · have h:=congrArg (fun z : Port d=> z.2.val) he
        simp only [original,dite_eq_left hd,dite_eq_right hv] at h
        have hv4:=v.isLt
        have hd4 : (d r.val).val=4:=congrArg Fin.val hd
        exact ⟨hd,by omega⟩
    · have h:=congrArg Prod.fst he
      simp only [original,dite_eq_right hd] at h
      cases h
  · rintro ⟨hd,hu⟩
    let v : Fin (d r.val).val:=⟨u.val+2,by have h:=congrArg Fin.val hd;omega⟩
    have hv : ¬v.val<2:=by dsimp only [v];omega
    refine ⟨⟨r.val,v⟩,?_⟩
    apply Prod.ext
    · simp only [original,dite_eq_left hd,dite_eq_right hv]
    · apply Fin.ext
      simp only [original,dite_eq_left hd,dite_eq_right hv,v]
      omega

 theorem original_not_range_dummy (d : R→ Fin 5) (r : OddRow d) (u : Fin 3) :
    (Sum.inr (Sum.inr r),u)∉Set.range (original d):=by
  rintro ⟨x,he⟩
  have h:=congrArg (fun z : Port d=> underlying d z.1) he
  rw [original_underlying] at h
  change some x.1=none at h
  cases h

private noncomputable def oddReceiver (d : R→ Fin 5) (u : OddRow d) : TwoRow d:=by
  have hn : 0< Fintype.card (TwoRow d):=by
    have h:=u.property
    rcases h with ⟨n,hn⟩
    omega
  exact Classical.choice (Fintype.card_pos_iff.mp hn)

noncomputable def addedRowCode (d : R→ Fin 5) : SplitRow d⊕OddRow d→ NoncubicRow d
  | Sum.inl r=>⟨r.val,by
      rcases r.property with h|h
      · rw [h];decide
      · rw [h];decide⟩
  | Sum.inr u=>⟨(oddReceiver d u).val,by rw [(oddReceiver d u).property];decide⟩

 theorem addedRowCode_injective (d : R→ Fin 5) : Function.Injective (addedRowCode d):=by
  intro a b he
  have hv:=congrArg Subtype.val he
  cases a with
  | inl a=>
    cases b with
    | inl b=> exact congrArg Sum.inl (Subtype.ext hv)
    | inr b=>
      have hd : d a.val=2:=hv ▸ (oddReceiver d b).property
      rcases a.property with h|h
      · rw [h] at hd;cases hd
      · rw [h] at hd;cases hd
  | inr a=>
    cases b with
    | inl b=>
      have hd : d b.val=2:=hv.symm ▸ (oddReceiver d a).property
      rcases b.property with h|h
      · rw [h] at hd;cases hd
      · rw [h] at hd;cases hd
    | inr b=> exact congrArg Sum.inr (Subsingleton.elim a b)

 theorem row_card_le_original_add_noncubic (d : R→ Fin 5) :
    Nat.card (Row d)≤ Fintype.card R+Nat.card (NoncubicRow d):=by
  have h:=Nat.card_le_card_of_injective (addedRowCode d) (addedRowCode_injective d)
  change Nat.card (R⊕(SplitRow d⊕OddRow d))≤ _
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=R)]
  exact Nat.add_le_add_left h _

end EllipsoidFitting.Graph.MatchingEdges.DegreePadding

end

/-! ## `matching_degree_padding_auxiliary` -/

section

/-! # Fixed auxiliary mates for cubic degree padding

The deficiency pairing is a fixed finite-rank pairing on the actual
computed degree-two rows, with a single dummy when needed. Every other
auxiliary edge is local to one original row. There is no auxiliary
matching alphabet and no input component-count premise.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.DegreePadding
variable {R : Type} [Fintype R]

private theorem rev_two_ne (u : Fin 2) : u.rev≠u:=by fin_cases u <;> decide

noncomputable def fixedEvenMatching (X : Type) [Fintype X] (h : Even (Nat.card X)) :
    Wick.Pairing (id : X→ X):=by
  let n:=Nat.card X/2
  have hn : Nat.card X=2*n:=by rcases h with ⟨a,ha⟩;dsimp only [n];omega
  let E : X≃ Fin n×Fin 2:=Fintype.equivOfCardEq (by
    rw [←Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega)
  let F : X→ X:=fun x=> E.symm ((E x).1,(E x).2.rev)
  have hi : Function.Involutive F:=by
    intro x
    dsimp only [F]
    rw [E.apply_symm_apply,Fin.rev_rev,E.symm_apply_apply]
  refine ⟨hi.toPerm F,hi,?_⟩
  intro x hx
  have hh:=congrArg E hx
  change E (E.symm ((E x).1,(E x).2.rev))=E x at hh
  rw [E.apply_symm_apply] at hh
  exact rev_two_ne (E x).2 (congrArg Prod.snd hh)

 theorem oddRow_card (d : R→ Fin 5) :
    Nat.card (OddRow d)=if Odd (Fintype.card (TwoRow d)) then 1 else 0:=by
  by_cases ho : Odd (Fintype.card (TwoRow d))
  · let E : OddRow d≃ Unit:=
      {toFun:=Subtype.val,invFun:=fun u=>⟨u,ho⟩,
       left_inv:=by intro u;apply Subtype.ext;rfl,right_inv:=by intro u;rfl}
    rw [Nat.card_congr E,ite_eq_left ho]
    simp
  · let : IsEmpty (OddRow d):=⟨fun u=> ho u.property⟩
    rw [ite_eq_right ho]
    simp

 theorem deficiency_card_even (d : R→ Fin 5) : Even (Nat.card (TwoRow d⊕OddRow d)):=by
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=TwoRow d),oddRow_card]
  by_cases ho : Odd (Fintype.card (TwoRow d))
  · rw [ite_eq_left ho]
    rcases ho with ⟨a,ha⟩
    exact ⟨a+1,by omega⟩
  · rw [ite_eq_right ho,Nat.add_zero]
    exact (Nat.even_or_odd (Fintype.card (TwoRow d))).resolve_right ho

noncomputable def deficiencyMatching (d : R→ Fin 5) :
    Wick.Pairing (id : (TwoRow d⊕OddRow d)→(TwoRow d⊕OddRow d)):=
  fixedEvenMatching _ (deficiency_card_even d)

abbrev ZeroRow (d : R→ Fin 5):={r : R//d r=0}
abbrev OneRow (d : R→ Fin 5):={r : R//d r=1}
abbrev FourRow (d : R→ Fin 5):={r : R//d r=4}
abbrev Auxiliary (d : R→ Fin 5):=
  (ZeroRow d×Fin 3×Fin 2)⊕((OneRow d×Fin 2)⊕((FourRow d×Fin 2)⊕
    ((TwoRow d⊕OddRow d)⊕(OddRow d×Fin 2))))

noncomputable def auxiliaryMate (d : R→ Fin 5) : Auxiliary d→ Auxiliary d
  | Sum.inl (r,u,v)=> Sum.inl (r,u,v.rev)
  | Sum.inr (Sum.inl (r,v))=> Sum.inr (Sum.inl (r,v.rev))
  | Sum.inr (Sum.inr (Sum.inl (r,v)))=> Sum.inr (Sum.inr (Sum.inl (r,v.rev)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))=> Sum.inr (Sum.inr (Sum.inr (Sum.inl ((deficiencyMatching d).val z))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (r,v))))=> Sum.inr (Sum.inr (Sum.inr (Sum.inr (r,v.rev))))

 theorem auxiliaryMate_involutive (d : R→ Fin 5) : Function.Involutive (auxiliaryMate d):=by
  intro x
  rcases x with a|a
  · rcases a with ⟨r,u,v⟩
    simp only [auxiliaryMate,Fin.rev_rev]
  · rcases a with a|a
    · rcases a with ⟨r,v⟩
      simp only [auxiliaryMate,Fin.rev_rev]
    · rcases a with a|a
      · rcases a with ⟨r,v⟩
        simp only [auxiliaryMate,Fin.rev_rev]
      · rcases a with a|a
        · exact congrArg (fun z=> Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) ((deficiencyMatching d).property.1 a)
        · rcases a with ⟨r,v⟩
          simp only [auxiliaryMate,Fin.rev_rev]

 theorem auxiliaryMate_ne (d : R→ Fin 5) (x : Auxiliary d) : auxiliaryMate d x≠x:=by
  intro hx
  rcases x with a|a
  · exact rev_two_ne a.2.2 (congrArg (fun z=> z.2.2) (Sum.inl.inj hx))
  · rcases a with a|a
    · exact rev_two_ne a.2 (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hx)))
    · rcases a with a|a
      · exact rev_two_ne a.2 (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hx))))
      · rcases a with a|a
        · exact (deficiencyMatching d).property.2 a
            (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hx))))
        · exact rev_two_ne a.2
            (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hx)))))

noncomputable def auxiliaryMatching (d : R→ Fin 5) : Wick.Pairing (id : Auxiliary d→ Auxiliary d):=
  ⟨(auxiliaryMate_involutive d).toPerm (auxiliaryMate d),auxiliaryMate_involutive d,auxiliaryMate_ne d⟩

noncomputable def deficiencyPort (d : R→ Fin 5) : TwoRow d⊕OddRow d→ Port d
  | Sum.inl r=>(Sum.inl r.val,2)
  | Sum.inr r=>(Sum.inr (Sum.inr r),0)

noncomputable def auxiliary (d : R→ Fin 5) : Auxiliary d→ Port d
  | Sum.inl (r,u,v)=>
    (if v=0 then Sum.inl r.val else Sum.inr (Sum.inl ⟨r.val,Or.inl r.property⟩),u)
  | Sum.inr (Sum.inl (r,v))=>(Sum.inl r.val,if v=0 then 1 else 2)
  | Sum.inr (Sum.inr (Sum.inl (r,v)))=>
    (if v=0 then Sum.inl r.val else Sum.inr (Sum.inl ⟨r.val,Or.inr r.property⟩),2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))=> deficiencyPort d z
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (r,v))))=>(Sum.inr (Sum.inr r),if v=0 then 1 else 2)

 theorem auxiliary_not_original (d : R→ Fin 5) (x : Auxiliary d) :
    auxiliary d x∉Set.range (original d):=by
  rcases x with a|a
  · rcases a with ⟨r,u,v⟩
    fin_cases v
    · change (Sum.inl r.val,u)∉Set.range (original d)
      rw [original_range_old]
      simp [r.property]
    · change (Sum.inr (Sum.inl (⟨r.val,Or.inl r.property⟩ : SplitRow d)),u)∉Set.range (original d)
      rw [original_range_split]
      simp [r.property]
  · rcases a with a|a
    · rcases a with ⟨r,v⟩
      fin_cases v
      · change (Sum.inl r.val,(1 : Fin 3))∉Set.range (original d)
        rw [original_range_old]
        simp [r.property]
      · change (Sum.inl r.val,(2 : Fin 3))∉Set.range (original d)
        rw [original_range_old]
        simp [r.property]
    · rcases a with a|a
      · rcases a with ⟨r,v⟩
        fin_cases v
        · change (Sum.inl r.val,(2 : Fin 3))∉Set.range (original d)
          rw [original_range_old]
          simp [r.property]
        · change (Sum.inr (Sum.inl (⟨r.val,Or.inr r.property⟩ : SplitRow d)),(2 : Fin 3))∉Set.range (original d)
          rw [original_range_split]
          simp
      · rcases a with a|a
        · cases a with
          | inl r=>
            change (Sum.inl r.val,(2 : Fin 3))∉Set.range (original d)
            rw [original_range_old]
            simp [r.property]
          | inr r=>exact original_not_range_dummy d r 0
        · rcases a with ⟨r,v⟩
          exact original_not_range_dummy d r _

end EllipsoidFitting.Graph.MatchingEdges.DegreePadding

end
