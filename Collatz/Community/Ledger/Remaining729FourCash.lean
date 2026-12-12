import Collatz.Community.Ledger.Remaining729FourChains
import Collatz.Community.Ledger.Remaining729BinaryCofactors
import Collatz.Community.Ledger.Remaining729ThreeCash
import Collatz.Community.Ledger.Remaining729LabelCash
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Remaining729FourCash
open Function TriplingNineStackedThree EvenCoverActualParent
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

private theorem merge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have a:=lab inv i x
  rw [hit] at a
  exact a.trans (lab inv j y).symm

private theorem namedEdge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (s d1 d2 : ℕ)
    (orient : (d1=16 ∧ d2=8) ∨ (d1=8 ∧ d2=32))
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*s)))
    (edge : P (2^(MixedNamedEvenHelper.a (9*s))/d1-1) ↔ P (2^(MixedNamedEvenHelper.a (9*s))/d2-1)) :
    P (MixedNamedEvenHelper.c (9*s)) ↔ P (9*MixedNamedEvenHelper.c (9*s)-1) := by
  let e:=MixedNamedEvenHelper.a (9*s)
  have big : 770≤e := by unfold e MixedNamedEvenHelper.a;omega
  have scale (k : ℕ) (hk : k≤e) : 2^e/2^k=2^(e-k) := by
    have h : (2:ℕ)^e=2^(e-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel hk]
    rw [h,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  apply (MersenneAdjacentPrice.source inv s below).mpr
  change P (2^(e-4)-1) ↔ P (2^(e-3)-1)
  change P (2^e/d1-1) ↔ P (2^e/d2-1) at edge
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [show 16=2^4 by decide,show 8=2^3 by decide,scale 4 (by omega),scale 3 (by omega)] using edge
  · have odd:=TriplingProfile214MersennePurchase.odd_mersenne_successor
        (TriplingProfile214LowFive.ordinary_of_hp inv) (e-5) (by unfold e MixedNamedEvenHelper.a;omega)
    rw [show e-5+1=e-4 by omega] at odd
    have eq:=edge.symm
    rw [show 32=2^5 by decide,show 8=2^3 by decide,scale 5 (by omega),scale 3 (by omega)] at eq
    exact odd.symm.trans eq

open Remaining729FourChains (A C E B N paths powers)
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) (below : TriplingAgreementBelowWith W P (N q-12)) : P (N q/8-1) ↔ P (N q/32-1) := by
  have price : W (N q-12)=81000*(N q-12) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold N;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have fA : W (A q)=81000*(A q) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold A;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pA:=below (A q) (by unfold A;omega) (by unfold A;omega) (by rw [fA,price];unfold A N;omega)
  have fC : W (C q)=81000*(C q) := by
    apply MersenneAdjacentPrice.exact_fee
    left;unfold C;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pC:=below (C q) (by unfold C;omega) (by unfold C;omega) (by rw [fC,price];unfold C N;omega)
  have fE : W (E q)=81000*(E q) := by
    apply MersenneAdjacentPrice.exact_fee
    right;unfold E;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pE:=below (E q) (by unfold E;omega) (by unfold E;omega) (by rw [fE,price];unfold E N;omega)
  have fB : W (B q)=81000*(B q) := by
    apply MersenneAdjacentPrice.exact_fee
    right;unfold B;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,h⟩;omega
  have pB:=below (B q) (by unfold B;omega) (by unfold B;omega) (by rw [fB,price];unfold B N;omega)
  obtain ⟨a,c,e,m,b⟩:=paths q
  exact (merge inv b).symm.trans (pB.trans ((merge inv m).symm.trans (pE.trans ((merge inv e).symm.trans (pC.symm.trans ((merge inv c).symm.trans (pA.symm.trans (merge inv a))))))))
theorem named {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(5103+6561*u)))) :
    let j:=9*(5103+6561*u)
    P (MixedNamedEvenHelper.c j) ↔ P (9*MixedNamedEvenHelper.c j-1) := by
  let s:=5103+6561*u
  obtain ⟨q,h⟩:=powers u
  have eq : 2^(MixedNamedEvenHelper.a (9*s))=N q := by
    rw [show MixedNamedEvenHelper.a (9*s)=770+54*s by unfold MixedNamedEvenHelper.a;omega]
    exact h
  apply namedEdge inv s 8 32 (by decide) below
  rw [eq]
  apply original inv q
  have hbl:=below
  change TriplingAgreementBelowWith W P (2^(MixedNamedEvenHelper.a (9*s))-12) at hbl
  rwa [eq] at hbl


def covers (t : ℕ) : Prop :=
  t%9=6 ∨ t%81=12 ∨ t%81=16 ∨ t%27=18 ∨ t%243=77 ∨ t%243=158 ∨ t%9=7

instance (t : ℕ) : Decidable (covers t) := by unfold covers;infer_instance

theorem count : ((List.range 243).filter fun t=>decide (covers t)).length=68 := by decide +kernel

theorem combined {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) (hit : covers t) :
    TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(729*t))) →
      (P (MixedNamedEvenHelper.c (9*(729*t))) ↔ P (9*MixedNamedEvenHelper.c (9*(729*t))-1)) := by
  rcases hit with h|h|h|h|h|h|h
  · have part:=Nat.mod_add_div t 9
    rw [show 729*t=4374+6561*(t/9) by omega]
    exact Remaining729ThreeCash.named0 inv _
  · have part:=Nat.mod_add_div t 81
    rw [show 729*t=8748+59049*(t/81) by omega]
    exact Remaining729ThreeCash.named1 inv _
  · have part:=Nat.mod_add_div t 81
    rw [show 729*t=11664+59049*(t/81) by omega]
    exact Remaining729ThreeCash.named2 inv _
  · have part:=Nat.mod_add_div t 27
    rw [show 729*t=13122+19683*(t/27) by omega]
    exact Remaining729ThreeCash.named3 inv _
  · have part:=Nat.mod_add_div t 243
    rw [show 729*t=56133+177147*(t/243) by omega]
    exact Remaining729ThreeCash.named4 inv _
  · have part:=Nat.mod_add_div t 243
    rw [show 729*t=115182+177147*(t/243) by omega]
    exact Remaining729ThreeCash.named5 inv _
  · have part:=Nat.mod_add_div t 9
    rw [show 729*t=5103+6561*(t/9) by omega]
    exact named inv _
#print axioms count
#print axioms combined


def completeCover (t : ℕ) : Prop := covers t ∨ t%3=0 ∨ t%81=77
instance (t : ℕ) : Decidable (completeCover t) := by unfold completeCover;infer_instance

theorem count111 : ((List.range 243).filter fun t=>decide (completeCover t)).length=111 := by decide +kernel

theorem paid111 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) (h : completeCover t) :
    TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(729*t))) →
      (P (MixedNamedEvenHelper.c (9*(729*t))) ↔ P (9*MixedNamedEvenHelper.c (9*(729*t))-1)) := by
  rcases h with basic|zero|last
  · exact combined inv t basic
  · have part:=Nat.mod_add_div t 3
    rw [show 729*t=0+2187*(t/3) by omega]
    exact Remaining729LabelCash.named1 inv _
  · have part:=Nat.mod_add_div t 81
    rw [show 729*t=56133+59049*(t/81) by omega]
    exact Remaining729LabelCash.named3 inv _

set_option linter.constructorNameAsVariable false

open Finset in
def greenRows := (range 243).filter completeCover

open Finset in
def otherRows := (range 243).filter fun r=>¬completeCover r

open Finset in
def binaryCells : Finset (ℕ×ℕ) :=
  (AdjacentEighteen.book.toFinset ×ˢ range 32768) ∪
  (({0} : Finset ℕ) ×ˢ Remaining729HardBinary.book.toFinset)

open Finset in
def cells : Finset (ℕ×(ℕ×ℕ)) :=
  (greenRows ×ˢ (range 32768 ×ˢ range 32768)) ∪ (otherRows ×ˢ binaryCells)

theorem binary_count : binaryCells.card=125468903 := by
  have zero : 0∉AdjacentEighteen.book := Remaining729HardBinary.old_book_missed 0
  have disj : Disjoint (AdjacentEighteen.book.toFinset ×ˢ Finset.range 32768)
      (({0} : Finset ℕ) ×ˢ Remaining729HardBinary.book.toFinset) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨l,h⟩ a b
    simp only [Finset.mem_product,List.mem_toFinset,Finset.mem_singleton] at a b
    exact zero (b.1 ▸ a.1)
  unfold binaryCells
  rw [Finset.card_union_of_disjoint disj, Finset.card_product,Finset.card_product,
    AdjacentEighteen.count,Remaining729HardBinary.count,Finset.card_range,Finset.card_singleton]

theorem cell_count : cells.card=135747237660 := by
  have disj : Disjoint (greenRows ×ˢ (Finset.range 32768 ×ˢ Finset.range 32768))
      (otherRows ×ˢ binaryCells) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨r,l,h⟩ a b
    simp only [Finset.mem_product,greenRows,otherRows,Finset.mem_filter] at a b
    exact b.1.2 a.1.2
  have a : greenRows.card=111 := by decide +kernel
  have b : otherRows.card=132 := by decide +kernel
  unfold cells
  rw [Finset.card_union_of_disjoint disj,Finset.card_product,Finset.card_product,Finset.card_product,
    a,b,binary_count,Finset.card_range]

def address (t : ℕ) := (t%243,(729*t%32768,(729*t/32768)%32768))

theorem at_address {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) (h : address t∈cells)
    (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(729*t)))) :
    P (MixedNamedEvenHelper.c (9*(729*t))) ↔ P (9*MixedNamedEvenHelper.c (9*(729*t))-1) := by
  simp only [address,cells,Finset.mem_union,Finset.mem_product,greenRows,otherRows,Finset.mem_filter,
    binaryCells,Finset.mem_singleton,List.mem_toFinset] at h
  rcases h with yes|other
  · have c:=yes.1.2
    change completeCover (t%243) at c
    have a (d : ℕ) (div : d∣243) : (t%243)%d=t%d := Nat.mod_mod_of_dvd t div
    apply paid111 inv t _ below
    simpa only [completeCover,covers,a 9 (by decide),a 81 (by decide),a 27 (by decide),
      Nat.mod_mod,a 3 (by decide)] using c
  · rcases other.2 with old|fresh
    · have ok:=old.1
      apply (MersenneAdjacentPrice.source inv (729*t) below).mpr
      exact AdjacentEighteen.reduced inv _ ok
    · obtain ⟨l,r⟩:=fresh
      have eq : 729*t%32768=0 := l
      have hit : (729*t/32768)%32768∈Remaining729HardBinary.book := r
      have decomp:=Nat.mod_add_div (729*t) 32768
      have e : 729*t=32768*(729*t/32768) := by omega
      apply (MersenneAdjacentPrice.source inv (729*t) below).mpr
      simpa only [←e] using Remaining729HardBinary.literal inv _ hit

def realize (r l h q : ℕ) : ℕ :=
  184683593728*r+66318654825*(l+32768*h)+260919263232*q

theorem realize_address {r l h : ℕ} (hr : r<243) (hl : l<32768) (hh : h<32768) (q : ℕ) :
    address (realize r l h q)=(r,(l,h)) := by
  let K:=125388*r+45026*(l+32768*h)+177147*q
  have eq : 729*realize r l h q=l+32768*(h+32768*K) := by unfold realize K;ring
  have lo : 729*realize r l h q%32768=l := by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  have hi : 729*realize r l h q/32768=h+32768*K := by
    rw [eq,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hl,Nat.zero_add]
  unfold address
  rw [lo,hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  have tern : realize r l h q%243=r := by unfold realize;omega
  rw [tern]

private theorem bounded (d : ℕ) (tree : AdjacentPhaseTree.Tree) {x : ℕ} (mem : x∈AdjacentPhaseTree.codes d tree) :
    x<2^d := by
  induction d generalizing tree x with
  | zero=>
    cases tree <;> simp_all [AdjacentPhaseTree.codes]
  | succ d ih=>
    cases tree with
    | miss=>simp [AdjacentPhaseTree.codes] at mem
    | hit a b=>simpa only [AdjacentPhaseTree.codes,List.mem_range] using mem
    | fork l r=>
      rcases List.mem_append.mp mem with p|p <;> obtain ⟨y,hy,rfl⟩:=List.mem_map.mp p
      · have small:=ih l hy
        rw [pow_succ];omega
      · have small:=ih r hy
        rw [pow_succ];omega

theorem realized (r l h : ℕ) (mem : (r,(l,h))∈cells) (q : ℕ) :
    q≤realize r l h q ∧ address (realize r l h q)=(r,(l,h)) := by
  refine ⟨by unfold realize;omega,?_⟩
  simp only [cells,Finset.mem_union,Finset.mem_product,greenRows,otherRows,Finset.mem_filter,
    binaryCells,Finset.mem_range,Finset.mem_singleton,List.mem_toFinset] at mem
  rcases mem with a|a
  · exact realize_address a.1.1 a.2.1 a.2.2 q
  · rcases a.2 with old|fresh
    · exact realize_address a.1.1 (bounded 15 AdjacentEighteen.chart old.1) old.2 q
    · exact realize_address a.1.1 (by have :=fresh.1;omega) (bounded 15 Remaining729HardBinary.chart fresh.2) q

attribute [local irreducible] cells

theorem every_period (t q : ℕ) : address (t+260919263232*q)=address t := by
  have a : (t+260919263232*q)%243=t%243 := by
    rw [show 260919263232*q=243*(1073741824*q) by ring,Nat.add_mul_mod_self_left]
  have d : 729*(t+260919263232*q)=729*t+32768*(32768*(177147*q)) := by ring
  unfold address
  rw [a,d,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_mod_self_left]

theorem reduced_address (t : ℕ) : address (t%260919263232)=address t := by
  have p:=every_period (t%260919263232) (t/260919263232)
  rw [Nat.mod_add_div] at p
  exact p.symm

def representative (x : ℕ×(ℕ×ℕ)) := realize x.1 x.2.1 x.2.2 0 % 260919263232
def indices := cells.image representative

private theorem returns_address {x : ℕ×(ℕ×ℕ)} (good : x∈cells) : address (representative x)=x := by
  rcases x with ⟨r,l,h⟩
  change address (realize r l h 0 % 260919263232)=(r,(l,h))
  rw [reduced_address]
  exact (realized r l h good 0).2

theorem index_count : indices.card=135747237660 := by
  have unique : Set.InjOn representative (↑cells) := by
    intro x hx y hy e
    exact (returns_address (x:=x) hx).symm.trans ((congrArg address e).trans (returns_address (x:=y) hy))
  exact (Finset.card_image_of_injOn (s:=cells) (f:=representative) unique).trans cell_count

theorem paid_index {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (yes : t%260919263232∈indices) (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(729*t)))) :
    P (MixedNamedEvenHelper.c (9*(729*t))) ↔ P (9*MixedNamedEvenHelper.c (9*(729*t))-1) := by
  simp only [indices,Finset.mem_image] at yes
  obtain ⟨x,good,eq⟩:=yes
  apply at_address inv t _ below
  have e:=(reduced_address t).symm.trans ((congrArg address eq).symm.trans (returns_address (x:=x) good))
  rwa [e]

private theorem address_unique {t u : ℕ} (ha : address t=address u) :
    t%260919263232=u%260919263232 := by
  have eq0 : t%243=u%243 := congrArg Prod.fst ha
  have eq1 : 729*t%32768=729*u%32768 := congrArg (fun a:ℕ×(ℕ×ℕ)=>a.2.1) ha
  have eq2 : (729*t/32768)%32768=(729*u/32768)%32768 := congrArg (fun a:ℕ×(ℕ×ℕ)=>a.2.2) ha
  have split (n : ℕ) : n%(32768*32768)=n%32768+32768*(n/32768%32768) := by
    have e:=Nat.mod_add_div (n%(32768*32768)) 32768
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
    exact e.symm
  have b : 729*t ≡ 729*u [MOD 1073741824] := by
    change (729*t)%(32768*32768)=(729*u)%(32768*32768)
    rw [split,split,eq1,eq2]
  have reduced:=Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.gcd 1073741824 729=1) b
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 243 1073741824)).mp ⟨eq0,reduced⟩

theorem indices_iff (t : ℕ) : t%260919263232∈indices ↔ address t∈cells := by
  constructor
  · intro h
    simp only [indices,Finset.mem_image] at h
    obtain ⟨x,good,e⟩:=h
    have eq:=(reduced_address t).symm.trans ((congrArg address e).symm.trans (returns_address (x:=x) good))
    rwa [eq]
  · intro good
    simp only [indices,Finset.mem_image]
    refine ⟨address t,good,?_⟩
    have e:=address_unique (t:=representative (address t)) (u:=t) (returns_address (x:=address t) good)
    simpa only [representative,Nat.mod_mod] using e

def fastTest (t : ℕ) : Bool :=
  let s:=729*t
  decide (completeCover (t%243)) || decide (s%32768∈AdjacentEighteen.book) ||
    (s%32768==0 && decide ((s/32768)%32768∈Remaining729HardBinary.book))

theorem fast_spec (t : ℕ) : fastTest t=true ↔ t%260919263232∈indices := by
  rw [indices_iff]
  simp only [fastTest,cells,address,greenRows,otherRows,binaryCells,Finset.mem_union,Finset.mem_product,
    Finset.mem_filter,Finset.mem_range,Finset.mem_singleton,List.mem_toFinset,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.mod_lt _ (by decide : 0<243),
    Nat.mod_lt _ (by decide : 0<32768),true_and,and_true]
  tauto

def freshRay (q : ℕ) := 7340032+260919263232*(1+11*q)

theorem strict_test (q : ℕ) :
    let t:=freshRay q
    let s:=729*t
    t%243=217 ∧ ¬completeCover (t%243) ∧ s%32768∉AdjacentEighteen.book ∧
      (s/32768)%32768∈Remaining729HardBinary.book ∧ fastTest t=true ∧ s%11=2 := by
  let t:=freshRay q
  have id : address t=(217,(0,32224)) :=
    (every_period 7340032 (1+11*q)).trans (by decide +kernel)
  have a : t%243=217 := congrArg Prod.fst id
  have b : 729*t%32768=0 := congrArg (fun x:ℕ×(ℕ×ℕ)=>x.2.1) id
  have c : (729*t/32768)%32768=32224 := congrArg (fun x:ℕ×(ℕ×ℕ)=>x.2.2) id
  have miss : ¬completeCover (t%243) := by rw [a];decide +kernel
  have old : 729*t%32768∉AdjacentEighteen.book := by rw [b];exact Remaining729HardBinary.old_book_missed 0
  have hit : (729*t/32768)%32768∈Remaining729HardBinary.book := by rw [c];decide +kernel
  have fast : fastTest t=true := by simp [fastTest, b, hit]
  exact ⟨a,miss,old,hit,fast,by simp only [freshRay];omega⟩

theorem right_label {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (yes : fastTest t=true) (below : TriplingAgreementBelowWith W P (MixedNamedEvenHelper.B (9*(729*t)))) :
    P (2^(MixedNamedEvenHelper.a (9*(729*t))-3)-1) ↔ P 1 :=
  (Remaining729LabelCash.residual inv t below).mp (paid_index inv t ((fast_spec t).mp yes) below)

#print axioms right_label

#print axioms strict_test

#print axioms fast_spec

#print axioms index_count
#print axioms paid_index

#print axioms binary_count
#print axioms cell_count
#print axioms at_address
#print axioms realized

#print axioms count111
#print axioms paid111

#print axioms original
#print axioms named
end CollatzConjecture.Remaining729FourCash

namespace CollatzConjecture.Remaining729OddCofactors
open Function
set_option maxHeartbeats 2000000
def unitCofactor (j r q : ℕ) := 4096+32769*r*2731^j+36864*q

theorem unit_phase (j r q : ℕ) (hr : r<4096) :
    0<unitCofactor j r q ∧ unitCofactor j r q%9=1 ∧
    (3^j*unitCofactor j r q)%4096=r := by
  refine ⟨by unfold unitCofactor;omega,?_,?_⟩
  · unfold unitCofactor
    rw [show 32769*r*2731^j=9*(3641*(r*2731^j)) by ring]
    omega
  have base : (3*2731:ℕ) ≡ 1 [MOD 4096] := by decide +kernel
  have pw : (3*2731:ℕ)^j ≡ 1 [MOD 4096] := by simpa using base.pow j
  have eq : 3^j*unitCofactor j r q=(3*2731)^j*r+
      4096*(3^j+8*(3*2731)^j*r+9*3^j*q) := by unfold unitCofactor;rw [mul_pow];ring
  rw [eq,Nat.add_mul_mod_self_left]
  have h:=pw.mul_right r
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using h

theorem height_three (s w : ℕ) (hu : w%9=1) : ∃ k,2^(770+54*s)*w=256+576*k := by
  have main (t : ℕ) : (2:ℕ)^(770+54*t) ≡ 256 [MOD 576] := by
    induction t with
    | zero=>decide +kernel
    | succ t ih=>
      rw [Nat.mul_succ,←Nat.add_assoc,pow_add]
      exact (ih.mul_right _).trans (by decide +kernel : 256*2^54 ≡ 256 [MOD 576])
  have h:=(main s).mul_right w
  have d:=Nat.mod_add_div w 9
  have endmod : 256*w%576=256 := by omega
  change (2^(770+54*s)*w)%576=256*w%576 at h
  rw [endmod] at h
  refine ⟨(2^(770+54*s)*w)/576,?_⟩
  have p:=Nat.mod_add_div (2^(770+54*s)*w) 576
  omega

theorem all_cofactors (s r q : ℕ) (small : r<4096) (pos : 0<r) (safe : accepts 12 r=true) :
    let j:=766+54*s
    let w:=unitCofactor j r q
    (∃ k,2^(770+54*s)*w=256+576*k) ∧
    shortcutStep^[j+12] (2^j*w-1)=shortcutStep^[(j+1)+12] (2^(j+1)*w-1) := by
  dsimp only
  obtain ⟨wp,unit,ph⟩:=unit_phase (766+54*s) r q small
  exact ⟨height_three s _ unit,cofactor 12 _ _ wp r pos ph safe⟩

#print axioms all_cofactors

end CollatzConjecture.Remaining729OddCofactors
