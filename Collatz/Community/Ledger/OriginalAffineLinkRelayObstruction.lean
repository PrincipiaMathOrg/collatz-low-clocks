import Collatz.Community.Ledger.ForwardLinkOnEG
import Collatz.Community.Ledger.OriginalTerminatingPairSlope

/-! # An offset obstruction for finite affine adjacent-link relays

A contact at fixed clocks on two affine rays determines the difference of
the clocks from the powers of two in the two strides. At a helper link
the high stride contains exactly one additional factor of two. Consequently
offset-one meetings propagate through any finite relay made of ordinary
class-wide contacts and directed helper calls.
-/
namespace CollatzConjecture.OriginalAffineLinkRelayObstruction

open Function
open ForwardLinkOnEG (G EG)
open private vtwo from Collatz.Community.Ledger.OriginalTerminatingPairSlope
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000

structure Ray where
  base : ℕ
  stride : ℕ
  base_pos : 0 < base
  stride_pos : 0 < stride

def Ray.value (x : Ray) (t : ℕ) := x.base + x.stride*t
def Ray.stamp (x : Ray) := x.stride.factorization 2

theorem Ray.positive (x : Ray) (t : ℕ) : 0<x.value t :=
  x.base_pos.trans_le (Nat.le_add_right ..)

def Ray.low (v : Ray) : Ray :=
  ⟨4*v.base-1, 4*v.stride, by have :=v.base_pos; omega, by have :=v.stride_pos; omega⟩

def Ray.high (v : Ray) : Ray :=
  ⟨8*v.base-1, 8*v.stride, by have :=v.base_pos; omega, by have :=v.stride_pos; omega⟩

theorem Ray.low_value (v : Ray) (t : ℕ) : v.low.value t=4*v.value t-1 := by
  have := v.base_pos
  dsimp only [Ray.low,Ray.value]
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem Ray.high_value (v : Ray) (t : ℕ) : v.high.value t=8*v.value t-1 := by
  have := v.base_pos
  dsimp only [Ray.high,Ray.value]
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem Ray.high_stamp (v : Ray) : v.high.stamp=v.low.stamp+1 := by
  change (8*v.stride).factorization 2=(4*v.stride).factorization 2+1
  rw [Nat.factorization_mul (by decide : (8:ℕ)≠0) v.stride_pos.ne',
    Nat.factorization_mul (by decide : (4:ℕ)≠0) v.stride_pos.ne',
    Finsupp.add_apply,Finsupp.add_apply,
    show (8:ℕ).factorization 2=3 from Nat.factorization_pow_self (n:=3) Nat.prime_two,
    show (4:ℕ).factorization 2=2 from Nat.factorization_pow_self (n:=2) Nat.prime_two]
  omega

private theorem scale (j o : ℕ) (x : Ray) :
    (2^j*3^o*x.stride).factorization 2=j+x.stamp := by
  rw [Nat.factorization_mul (by positivity) x.stride_pos.ne',Finsupp.add_apply,vtwo]
  rfl

/-- The intercept and one farther parameter suffice to force the clock difference. -/
theorem clock_of_two {x y : Ray} {i j : ℕ}
    (zero : T^[i] x.base=T^[j] y.base)
    (far : T^[i] (x.value (2^(i+j)))=T^[j] (y.value (2^(i+j)))) :
    j+x.stamp=i+y.stamp := by
  unfold Ray.value at far
  rw [show x.stride*2^(i+j)=2^i*(2^j*x.stride) by rw [pow_add];ring,
      show y.stride*2^(i+j)=2^j*(2^i*y.stride) by rw [pow_add];ring,
      shortcutIterate_add_pow,shortcutIterate_add_pow,zero] at far
  have coeff:=Nat.add_left_cancel far
  simp only [shortcutSlope_eq_three_pow] at coeff
  have same : 2^j*3^(shortcutOddCount i x.base)*x.stride=
      2^i*3^(shortcutOddCount j y.base)*y.stride := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using coeff
  exact (scale j _ x).symm.trans ((congrArg (fun n : ℕ => n.factorization 2) same).trans (scale i _ y))

theorem clock_of_uniform {x y : Ray} {i j : ℕ}
    (hit : ∀ t, T^[i] (x.value t)=T^[j] (y.value t)) : j+x.stamp=i+y.stamp :=
  clock_of_two (by simpa [Ray.value] using hit 0) (hit _)

/-- At a fixed parameter, compare the two orbits after their stride valuations. -/
def Stamped (t : ℕ) (x y : Ray) : Prop :=
  ∃ k, T^[k+x.stamp] (x.value t)=T^[k+y.stamp] (y.value t)

private theorem pad {a b k x y : ℕ} (n : ℕ) (h : T^[k+a] x=T^[k+b] y) :
    T^[(n+k)+a] x=T^[(n+k)+b] y := by
  rw [Nat.add_assoc,Nat.add_assoc,iterate_add_apply T n (k+a),iterate_add_apply T n (k+b)]
  exact congrArg (T^[n]) h

theorem Stamped.trans {t : ℕ} {x y z : Ray} (a : Stamped t x y) (b : Stamped t y z) :
    Stamped t x z := by
  obtain ⟨i,hi⟩:=a
  obtain ⟨j,hj⟩:=b
  refine ⟨j+i,(pad j hi).trans ?_⟩
  simpa only [Nat.add_comm i j] using pad i hj

theorem stamped_equivalence (t : ℕ) : Equivalence (Stamped t) :=
  ⟨fun _ => ⟨0,rfl⟩, fun ⟨k,h⟩ => ⟨k,h.symm⟩, fun h g => h.trans g⟩

private theorem stamped_of_hit {t i j : ℕ} {x y : Ray} (balance : j+x.stamp=i+y.stamp)
    (hit : T^[i] (x.value t)=T^[j] (y.value t)) : Stamped t x y := by
  refine ⟨i,?_⟩
  rw [←balance,Nat.add_comm i x.stamp,Nat.add_comm j x.stamp,
    iterate_add_apply T x.stamp i,iterate_add_apply T x.stamp j]
  exact congrArg (T^[x.stamp]) hit

def Offset (w : ℕ) : Prop := ∃ i, T^[i] (4*w-1)=T^[i+1] (8*w-1)

theorem stamped_adjacent_iff (t : ℕ) (v : Ray) :
    Stamped t v.low v.high ↔ Offset (v.value t) := by
  constructor
  · rintro ⟨k,hit⟩
    refine ⟨k+v.low.stamp,?_⟩
    simpa only [Ray.low_value,Ray.high_value,Ray.high_stamp,Nat.add_assoc] using hit
  · rintro ⟨i,hit⟩
    apply stamped_of_hit (i:=i) (j:=i+1)
    · rw [Ray.high_stamp]; omega
    · simpa only [Ray.low_value,Ray.high_value] using hit

/-- The list records exactly the helper calls made by the finite directed chain.
A contact can run in either direction, with two independent fixed clocks. -/
inductive Relay : List Ray → Ray → Ray → Prop where
  | contact (x y : Ray) (i j : ℕ) (hit : ∀ t, T^[i] (x.value t)=T^[j] (y.value t)) :
      Relay [] x y
  | call (v : Ray) : Relay [v] v.low v.high
  | append {us vs : List Ray} {x y z : Ray} (left : Relay us x y) (right : Relay vs y z) :
      Relay (us++vs) x z

/-- These chains give ordinary label implications from exactly the listed helper links. -/
theorem Relay.transfer {ws : List Ray} {x y : Ray} (path : Relay ws x y) (t : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) :
    (∀ v∈ws, G P (v.value t)) → P (x.value t) → P (y.value t) := by
  induction path with
  | contact x y i j hit =>
    intro _ px
    have h : P (T^[i] (x.value t)) := (OneFamilyChainEndToEnd.label_iterate inv _ _).mp px
    rw [hit t] at h
    exact (OneFamilyChainEndToEnd.label_iterate inv _ _).mpr h
  | call v =>
    intro paid
    simpa only [Ray.low_value,Ray.high_value,G] using paid v (by simp)
  | append left right ihl ihr =>
    intro paid
    exact fun px => ihr (fun v hv => paid v (List.mem_append_right _ hv))
      (ihl (fun v hv => paid v (List.mem_append_left _ hv)) px)

theorem Relay.stamped {ws : List Ray} {x y : Ray} (path : Relay ws x y) (t : ℕ) :
    (∀ v∈ws, Offset (v.value t)) → Stamped t x y := by
  induction path with
  | contact x y i j hit => exact fun _ => stamped_of_hit (clock_of_uniform hit) (hit t)
  | call v => exact fun free => (stamped_adjacent_iff t v).mpr (free v (by simp))
  | append left right ihl ihr =>
    intro free
    exact (ihl (fun v hv => free v (List.mem_append_left _ hv))).trans
      (ihr (fun v hv => free v (List.mem_append_right _ hv)))

theorem Relay.exceptional_helper {ws : List Ray} {p : Ray} (path : Relay ws p.low p.high)
    {t : ℕ} (exceptional : ¬ Offset (p.value t)) : ∃ v∈ws, ¬Offset (v.value t) := by
  by_contra! all
  exact exceptional ((stamped_adjacent_iff t p).mp (path.stamped t all))

/-- For positive three-free indices, absence of offset-one meeting is precisely `EG`. -/
theorem eg_iff {w : ℕ} (wp : 0<w) (unit : ¬3∣w) : EG w ↔ ¬Offset w := by
  constructor
  · exact fun h ⟨i,hit⟩ => h.2.2.2 i hit
  · intro apart
    obtain ⟨a,m,odd,eqn⟩:=Nat.exists_eq_two_pow_mul_odd (n:=w) wp.ne'
    have phase : (3^a*m)%2=1 := Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul odd)
    refine ⟨wp,unit,⟨a,m,Nat.odd_iff.mp odd,?_,eqn⟩,fun i hit => apart ⟨i,hit⟩⟩
    by_contra bad
    have free : (3^a*m)%4=3 := by omega
    apply apart
    rw [eqn]
    exact ⟨a+4,ForwardLinkOnEG.link_free_orbit (Nat.odd_iff.mp odd) free⟩

theorem Relay.eg_helper {ws : List Ray} {p : Ray} (path : Relay ws p.low p.high)
    {t : ℕ} (parent : EG (p.value t)) (eligible : ∀ v∈ws, ¬3∣v.value t ∧ 4∣v.value t) :
    ∃ v∈ws, EG (v.value t) ∧ 4∣v.value t := by
  obtain ⟨v,hv,apart⟩:=path.exceptional_helper ((eg_iff (p.positive _) parent.2.1).mp parent)
  exact ⟨v,hv,(eg_iff (v.positive _) (eligible v hv).1).mpr apart,(eligible v hv).2⟩

private theorem cycle (i : ℕ) : T^[i] 1 ≠ T^[i] 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [iterate_succ_apply T i 1,iterate_succ_apply T i 2,show T 1=2 by decide,show T 2=1 by decide]
    exact Ne.symm ih

theorem twenty_hits : T^[36] (4*20-1)=1 ∧ T^[36] (8*20-1)=1 := by decide +kernel

theorem twenty_apart : ¬Offset 20 := by
  rintro ⟨i,hit⟩
  have past:=congrArg (T^[36]) hit
  rw [←iterate_add_apply T 36 i,←iterate_add_apply T 36 (i+1),Nat.add_comm 36 i,
    show 36+(i+1)=i+37 by omega,iterate_add_apply T i 36,iterate_add_apply T i 37,
    twenty_hits.1,show T^[37] (8*20-1)=2 by decide +kernel] at past
  exact cycle i past

theorem twenty_link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) : G P 20 := by
  intro p
  have y : P (T^[36] (4*20-1)) := (OneFamilyChainEndToEnd.label_iterate inv _ _).mp p
  rw [twenty_hits.1,←twenty_hits.2] at y
  exact (OneFamilyChainEndToEnd.label_iterate inv _ _).mpr y

theorem twenty_eg : EG 20 ∧ 4∣20 :=
  ⟨(eg_iff (by decide) (by decide)).mpr twenty_apart,by decide⟩

theorem smaller_offset {w : ℕ} (wp : 0<w) (four : 4∣w) (less : w<20) : Offset w := by
  rcases (show w=4 ∨ w=8 ∨ w=12 ∨ w=16 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨65,by decide +kernel⟩
  · exact ⟨7,by decide +kernel⟩
  · exact ⟨6,by decide +kernel⟩
  · exact ⟨67,by decide +kernel⟩

theorem least : IsLeast {w : ℕ | 0<w ∧ 4∣w ∧ ¬Offset w} 20 := by
  refine ⟨⟨by decide,by decide,twenty_apart⟩,?_⟩
  intro w h
  exact le_of_not_gt (fun small => h.2.2 (smaller_offset h.1 h.2.1 small))

/-- The first exceptional positive multiple of four cannot be discharged by
a uniform affine relay using only smaller positive multiples of four. -/
theorem no_smaller_chart {ws : List Ray} {p : Ray} {t : ℕ} (atTwenty : p.value t=20)
    (smaller : ∀ v∈ws, v.value t<20 ∧ 4∣v.value t) : ¬Relay ws p.low p.high := by
  intro path
  obtain ⟨v,hv,apart⟩:=path.exceptional_helper (t:=t) (atTwenty ▸ twenty_apart)
  exact apart (smaller_offset (v.positive _) (smaller v hv).2 (smaller v hv).1)

#print axioms clock_of_two
#print axioms Relay.exceptional_helper
#print axioms Relay.eg_helper
#print axioms twenty_link
#print axioms least
#print axioms no_smaller_chart
end CollatzConjecture.OriginalAffineLinkRelayObstruction
