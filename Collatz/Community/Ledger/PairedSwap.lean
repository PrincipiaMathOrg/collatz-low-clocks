import Collatz.Community.Ledger.PairedGapTransfer

/-!
# A reversal in the class where B is isolated

At the later index the same earlier B visitor pays ordinary H on A
and ordinary J on C. The converse contacts with the later B visitor
are also ordinary meetings, without a claimed price in that direction.
-/
namespace CollatzConjecture.PairedSwap
open PairedOrbitCover (A B C Same Hit)
local notation "T" => shortcutStep
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

def v (u : ℕ) := 2^11*u+1591
def z (u : ℕ) := 2295073982481629108663+3^45*u
def r : ℕ := 149390981058375529769994267
def s : ℕ := 189468182265924574026066952

theorem clocks (u : ℕ) :
    T^[51] (A (v u)) = z u ∧ T^[78] (C (v u)) = z u ∧
    T^[74] (B (v u)) = 3*z u-1 := by
  unfold v A B C z
  have a : T^[51] (2^40*(2^11*u+1591)-1) = 2295073982481629108663+3^45*u := by
    rw [show 2^40*(2^11*u+1591)-1=2^40*1591-1+2^51*u by omega,shortcutIterate_add_pow,
        show T^[51] (2^40*1591-1)=2295073982481629108663 by decide +kernel,
        show shortcutSlope 51 (2^40*1591-1)=3^45 by decide +kernel]
  refine ⟨a,?_,?_⟩
  · rw [show 2^67*(2^11*u+1591)-17=2^67*1591-17+2^78*u by omega,shortcutIterate_add_pow,
        show T^[78] (2^67*1591-17)=2295073982481629108663 by decide +kernel,
        show shortcutSlope 78 (2^67*1591-17)=3^45 by decide +kernel]
  rw [show 2^63*(2^11*u+1591)-5=2^63*1591-5+2^74*u by omega,shortcutIterate_add_pow,
      show T^[74] (2^63*1591-5)=3*2295073982481629108663-1 by decide +kernel,
      show shortcutSlope 74 (2^63*1591-5)=3^46 by decide +kernel]
  omega

theorem triple (u : ℕ) :
    Same (A (v u)) (z u) ∧ Same (C (v u)) (z u) ∧ Same (B (v u)) (3*z u-1) := by
  obtain ⟨a,c,b⟩ := clocks u
  exact ⟨⟨51,0,a⟩,⟨78,0,c⟩,⟨74,0,b⟩⟩

/-- The lower input takes 58 odd steps and the upper input takes 56. -/
theorem swap (u : ℕ) :
    T^[90] (z (r+2^90*u)) = 3*z (s+3^57*u)-1 ∧
    T^[90] (3*z (r+2^90*u)-1) = z (s+3^57*u) := by
  constructor
  · rw [show z (r+2^90*u) = z r+2^90*(3^45*u) by unfold z; ring,
        shortcutIterate_add_pow,
        show T^[90] (z r) = 3*z s-1 by decide +kernel,
        show shortcutSlope 90 (z r) = 3^58 by decide +kernel]
    unfold z
    omega
  rw [show 3*z (r+2^90*u)-1 = 3*z r-1+2^90*(3^46*u) by unfold z; omega,
      shortcutIterate_add_pow,
      show T^[90] (3*z r-1) = z s by decide +kernel,
      show shortcutSlope 90 (3*z r-1) = 3^56 by decide +kernel]
  unfold z
  omega

theorem price (u : ℕ) : r+2^90*u < s+3^57*u := by
  unfold r s
  omega

/-- Both crossed contacts. The price below is for the visitor with index v p. -/
theorem crossed (p q : ℕ) (a : Same (z p) (3*z q-1)) (b : Same (3*z p-1) (z q)) :
    Same (A (v p)) (B (v q)) ∧ Same (C (v p)) (B (v q)) ∧
    Same (A (v q)) (B (v p)) ∧ Same (C (v q)) (B (v p)) := by
  obtain ⟨ap,cp,bp⟩ := triple p
  obtain ⟨aq,cq,bq⟩ := triple q
  have x := ShortcutMeets.trans a (ShortcutMeets.symm bq)
  have y := ShortcutMeets.symm (ShortcutMeets.trans bp b)
  exact ⟨ShortcutMeets.trans ap x, ShortcutMeets.trans cp x,
         ShortcutMeets.trans aq y, ShortcutMeets.trans cq y⟩

theorem witness (p q : ℕ) (hp : p < q) (a : Same (z p) (3*z q-1)) (b : Same (3*z p-1) (z q)) :
    0 < v p ∧ 2^40*v p ≤ A (v q) ∧ v p < PairedGapTransfer.threshold (v q) ∧
    Same (A (v q)) (B (v p)) ∧ Same (C (v q)) (B (v p)) := by
  have eq := (crossed p q a b).2.2
  have h := PairedGapTransfer.wide (v q) (by unfold v; omega)
  exact ⟨by unfold v; omega, by unfold A v; omega,
    lt_trans (by unfold v; omega) h, eq⟩

theorem pair (p q : ℕ) (hp : p < q) (a : Same (z p) (3*z q-1)) (b : Same (3*z p-1) (z q)) :
    Hit (A (v q)) (A (v q) / 2^40 + 1) ∧
    Hit (C (v q)) (PairedGapTransfer.threshold (v q)) := by
  obtain ⟨o,lo,hi,x,y⟩ := witness p q hp a b
  exact ⟨.inr ⟨v p,o,by omega,x⟩, .inr ⟨v p,o,hi,y⟩⟩

/-- One earlier B visitor reaches both targets at clock 74+90. -/
theorem paid_clocks (u : ℕ) :
    let p := r+2^90*u
    let q := s+3^57*u
    0 < v p ∧ 2^40*v p ≤ A (v q) ∧ v p < PairedGapTransfer.threshold (v q) ∧
    T^[51] (A (v q)) = T^[164] (B (v p)) ∧
    T^[78] (C (v q)) = T^[164] (B (v p)) := by
  obtain ⟨a,b⟩ := swap u
  obtain ⟨o,lo,hi,_⟩ := witness _ _ (price u) ⟨90,0,a⟩ ⟨90,0,b⟩
  have e : T^[164] (B (v (r+2^90*u))) = z (s+3^57*u) := by
    rw [show 164=90+74 by decide, Function.iterate_add_apply, (clocks _).2.2, b]
  obtain ⟨x,y,_⟩ := clocks (s+3^57*u)
  exact ⟨o,lo,hi,x.trans e.symm,y.trans e.symm⟩

/-- Both covers on the entire later progression. -/
theorem paid (u : ℕ) :
    let q := s+3^57*u
    Hit (A (v q)) (A (v q) / 2^40 + 1) ∧
    Hit (C (v q)) (PairedGapTransfer.threshold (v q)) := by
  obtain ⟨a,b⟩ := swap u
  exact pair _ _ (price u) ⟨90,0,a⟩ ⟨90,0,b⟩

#print axioms triple
#print axioms swap
#print axioms price
#print axioms witness
#print axioms pair
#print axioms paid_clocks
#print axioms paid
end CollatzConjecture.PairedSwap

namespace CollatzConjecture.PairedSwap
open PairedOrbitCover (A B C Same Hit Stable)
local notation "T" => shortcutStep
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

variable {P : ℕ → Prop} {m N p q x y : ℕ}

def Diff (P : ℕ → Prop) (q : ℕ) := ¬(P (z q) ↔ P (3*z q-1))

structure Mark (P : ℕ → Prop) (q : ℕ) : Prop where
  ordinary : Same (A (v q)) (C (v q))
  apart : ¬(P (A (v q)) ↔ P (B (v q)))

structure Link (p q : ℕ) : Prop where
  rise : p < q
  low : T^[90] (z p) = 3*z q-1
  high : T^[90] (3*z p-1) = z q
  equation : 2^90*v q = 3^57*v p + 11663361147

theorem link (u : ℕ) : Link (r+2^90*u) (s+3^57*u) :=
  ⟨price u,(swap u).1,(swap u).2,by unfold v r s;omega⟩

theorem Link.joint (e : Link p q) :
    0 < v p ∧ 2^40*v p ≤ A (v q) ∧ v p < PairedGapTransfer.threshold (v q) ∧
    Same (A (v q)) (B (v p)) ∧ Same (C (v q)) (B (v p)) :=
  witness p q e.rise ⟨90,0,e.low⟩ ⟨90,0,e.high⟩

theorem Link.buys (e : Link p q) :
    Hit (A (v q)) (A (v q) / 2^40 + 1) ∧
    Hit (C (v q)) (PairedGapTransfer.threshold (v q)) :=
  pair p q e.rise ⟨90,0,e.low⟩ ⟨90,0,e.high⟩

theorem mark_of_diff (i : Stable P) (d : Diff P q) : Mark P q := by
  obtain ⟨a,c,b⟩ := triple q
  obtain ⟨aa,_,bb⟩ := clocks q
  exact ⟨ShortcutMeets.trans a (ShortcutMeets.symm c),
    fun e => d ((invariantLabel_of_iterate_eq i aa).symm.trans (e.trans (invariantLabel_of_iterate_eq i bb)))⟩

theorem Link.back (e : Link p q) (i : Stable P) (d : Diff P q) : Diff P p :=
  fun h => d ((invariantLabel_of_iterate_eq i e.high).symm.trans
    (h.symm.trans (invariantLabel_of_iterate_eq i e.low)))

/-- Every later mark carries a joint purchase at that mark from its
immediate predecessor via Link.joint. The predicate P stays fixed. -/
inductive Tour (P : ℕ → Prop) (N : ℕ) : ℕ → ℕ → Prop
  | first {q : ℕ} (gt : N < v q) (mark : Mark P q) : Tour P N 0 q
  | next {m p q : ℕ} (earlier : Tour P N m p) (e : Link p q)
      (mark : Mark P q) : Tour P N (m+1) q

private theorem crt (c k : ℕ) : ∃ a b : ℕ, c+3^k*a=r+2^90*b := by
  obtain ⟨u,h,g⟩ := Nat.chineseRemainder (Nat.Coprime.pow k 90
    (by decide : Nat.Coprime 3 2)) c r
  let w := u+3^k*2^90*(c+r)
  have o : c+r ≤ 3^k*2^90*(c+r) := Nat.le_mul_of_pos_left _ (by positivity)
  have f : c ≡ w [MOD 3^k] := by
    unfold w
    rw [mul_assoc]
    simpa [Nat.ModEq] using h.symm
  have t : r ≡ w [MOD 2^90] := by
    unfold w
    rw [mul_comm (3^k) (2^90),mul_assoc]
    simpa [Nat.ModEq] using g.symm
  obtain ⟨a,ea⟩ := (Nat.modEq_iff_exists_eq_add (by unfold w;omega : c ≤ w)).mp f
  obtain ⟨b,eb⟩ := (Nat.modEq_iff_exists_eq_add (by unfold w;omega : r ≤ w)).mp t
  exact ⟨a,b,ea.symm.trans eb⟩

theorem terminal (i : Stable P) (m N : ℕ) :
    ∃ c, ∀ u, let q := c+3^(57*m)*u
              Diff P q → Tour P N m q := by
  induction m with
  | zero =>
    refine ⟨N,fun u d => .first ?_ (mark_of_diff i d)⟩
    unfold v
    omega
  | succ m ih =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨a,b,k⟩ := crt c (57*m)
    refine ⟨s+3^57*b,fun u => ?_⟩
    have l:=link (b+3^(57*m)*u)
    rw [show r+2^90*(b+3^(57*m)*u)=c+3^(57*m)*(a+2^90*u) by
          rw [mul_add (2^90),←add_assoc,←k];ring,
        show s+3^57*(b+3^(57*m)*u)=s+3^57*b+3^(57*(m+1))*u by
          rw [Nat.mul_succ,pow_add];ring] at l
    dsimp only
    intro d
    exact .next (h _ (l.back i d)) l (mark_of_diff i d)

theorem final_price (t : Tour P N (m+1) q) :
    ∃ p, 0 < p ∧ 2^40*p ≤ A (v q) ∧ p < PairedGapTransfer.threshold (v q) ∧
      Same (A (v q)) (B p) ∧ Same (C (v q)) (B p) := by
  cases t with
  | next _ l _ => exact ⟨_,l.joint⟩

#print axioms terminal
#print axioms final_price
end CollatzConjecture.PairedSwap

namespace CollatzConjecture.PairedSwap
open PairedOrbitCover (A B C Same Hit Stable)
local notation "T" => shortcutStep
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

variable {P : ℕ → Prop} {m N p q x y : ℕ}

def D (u : ℕ) := (3^57-2^90)*v u+11663361147

theorem scaled (l : Link p q) : 2^90*D q = 3^57*D p := by
  let a : ℕ := 3^57
  let b : ℕ := 2^90
  let c : ℕ := 11663361147
  have t : b+(a-b)=a := by decide +kernel
  have h : b*v q=a*v p+c := l.equation
  change b*((a-b)*v q+c)=a*((a-b)*v p+c)
  calc
    _ = (a-b)*(b*v q)+b*c := by ring
    _ = (a-b)*(a*v p+c)+b*c := by rw [h]
    _ = a*((a-b)*v p)+(b+(a-b))*c := by ring
    _ = _ := by rw [t,mul_add a]

theorem cheaper (l : Link p q) : 5*v p < 4*v q := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^90)
  calc
    _ = 2^90*5*v p := by ring
    _ ≤ 4*3^57*v p := Nat.mul_le_mul_right _ (by decide +kernel)
    _ < 4*(3^57*v p+11663361147) := by rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    _ = _ := by rw [←l.equation];ring

theorem pred_iff : (∃ p, Link p q) ↔ 3^57 ∣ D q := by
  constructor
  · rintro ⟨p,l⟩
    have c:=Nat.Coprime.pow 57 90 (show Nat.Coprime 3 2 by decide)
    exact c.dvd_of_dvd_mul_left ⟨D p,scaled l⟩
  intro h
  have a : D q ≡ D s [MOD 3^57] := Eq.trans (Nat.mod_eq_zero_of_dvd h)
    (show D s % 3^57=0 by decide +kernel).symm
  unfold D at a
  have f : v q ≡ v s [MOD 3^57] := Nat.ModEq.cancel_left_of_coprime
    (by decide +kernel) (Nat.ModEq.add_right_cancel' 11663361147 a)
  unfold v at f
  have g : q ≡ s [MOD 3^57] := Nat.ModEq.cancel_left_of_coprime
    (by decide +kernel) (Nat.ModEq.add_right_cancel' 1591 f)
  have pos : s ≤ q := by
    have l : q%3^57=s := Eq.trans g (by decide +kernel)
    exact l ▸ Nat.mod_le _ _
  obtain ⟨u,e⟩ := (Nat.modEq_iff_exists_eq_add pos).mp g.symm
  rw [e]
  exact ⟨_,link u⟩

inductive Path : ℕ → ℕ → ℕ → Prop
 | nil (a : ℕ) : Path 0 a a
 | snoc {k a b c : ℕ} (prev : Path k a b) (endLink : Link b c) : Path (k+1) a c

theorem Path.balance (g : Path m p q) :
    2^(90*m)*D q = 3^(57*m)*D p ∧ 5^m*v p ≤ 4^m*v q := by
  induction g with
  | nil => simp
  | @snoc k a b c prev l ih =>
    constructor
    · rw [Nat.mul_succ,Nat.mul_succ 57,pow_add,pow_add,mul_assoc,scaled l,
        mul_left_comm,ih.1]
      ring
    rw [pow_succ,pow_succ,mul_right_comm _ 5,mul_right_comm _ 4]
    calc
      _ ≤ 4^k*v b*5 := Nat.mul_le_mul_right 5 ih.2
      _ ≤ _ := by
        rw [mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left _ (by have:=cheaper l;omega)

theorem paths : (∃ p, Path m p q) ↔ 3^(57*m) ∣ D q := by
  constructor
  · rintro ⟨p,g⟩
    have c:=Nat.Coprime.pow (57*m) (90*m) (show Nat.Coprime 3 2 by decide)
    exact c.dvd_of_dvd_mul_left ⟨D p,g.balance.1⟩
  intro h
  induction m generalizing q with
  | zero => exact ⟨_,.nil _⟩
  | succ m ih =>
    rw [Nat.mul_succ,add_comm,pow_add] at h
    obtain ⟨b,l⟩:=pred_iff.mpr (dvd_trans (dvd_mul_right _ _) h)
    have a : 3^57*3^(57*m) ∣ 3^57*D b := by
      rw [←scaled l]
      exact dvd_mul_of_dvd_right h _
    obtain ⟨p,g⟩:=ih (Nat.dvd_of_mul_dvd_mul_left (by positivity) a)
    exact ⟨p,.snoc g l⟩

theorem Path.endpoints (g : Path m p q) :
    (m%2=0 → Same (z p) (z q) ∧ Same (3*z p-1) (3*z q-1)) ∧
    (m%2=1 → Same (z p) (3*z q-1) ∧ Same (3*z p-1) (z q)) := by
  induction g with
  | nil => exact ⟨fun _ => ⟨⟨0,0,rfl⟩,⟨0,0,rfl⟩⟩,by omega⟩
  | @snoc k a b c prev l ih =>
    have f : Same (z b) (3*z c-1) := ⟨90,0,l.low⟩
    have e : Same (3*z b-1) (z c) := ⟨90,0,l.high⟩
    constructor
    · intro o
      obtain ⟨u,vv⟩:=ih.2 (by omega)
      exact ⟨ShortcutMeets.trans u e,ShortcutMeets.trans vv f⟩
    intro o
    obtain ⟨u,vv⟩:=ih.1 (by omega)
    exact ⟨ShortcutMeets.trans u f,ShortcutMeets.trans vv e⟩

theorem Path.mono (g : Path m p q) : p ≤ q ∧ (0 < m → p < q) := by
  induction g with
  | nil => omega
  | snoc prev l ih => have:=l.rise;omega

/-- A single strict purchase from a scalar congruence, arbitrarily
discounted for increasing odd depth. No predicate assumptions. -/
theorem joint_discount (odd : m%2=1) (d : 3^(57*m) ∣ D q) :
    ∃ b, 0 < b ∧ 5^m*b ≤ 4^m*v q ∧ 2^40*b ≤ A (v q) ∧
      b < PairedGapTransfer.threshold (v q) ∧ Same (A (v q)) (B b) ∧ Same (C (v q)) (B b) := by
  obtain ⟨p,g⟩:=paths.mpr d
  obtain ⟨a,b⟩:=g.endpoints.2 odd
  obtain ⟨o,h⟩:=witness p q (g.mono.2 (by omega)) a b
  exact ⟨_,o,g.balance.2,h⟩

theorem Path.initial (g : Path m p q) : 2^(90*m) ≤ D p := by
  have c:=Nat.Coprime.pow (90*m) (57*m) (show Nat.Coprime 2 3 by decide)
  exact Nat.le_of_dvd (by unfold D;omega)
    (c.dvd_of_dvd_mul_left ⟨D q,g.balance.1.symm⟩)

theorem Path.tour (g : Path m p q) (i : Stable P) (d : Diff P q) : Tour P 0 m q := by
  induction g with
  | nil => exact .first (by unfold v;omega) (mark_of_diff i d)
  | snoc prev l ih => exact .next (ih (l.back i d)) l (mark_of_diff i d)

theorem depth_iff (i : Stable P) (d : Diff P q) :
    Tour P 0 m q ↔ 3^(57*m) ∣ D q := by
  constructor
  · intro t
    apply paths.mp
    clear d
    induction t with
    | first => exact ⟨_,.nil _⟩
    | next h l _ ih =>
      obtain ⟨a,g⟩:=ih
      exact ⟨a,.snoc g l⟩
  intro f
  obtain ⟨p,g⟩:=paths.mpr f
  exact g.tour i d

#print axioms paths
#print axioms joint_discount
#print axioms Path.initial
#print axioms depth_iff
end CollatzConjecture.PairedSwap


namespace CollatzConjecture.PairedSwap
open PairedOrbitCover (A B C Same Hit Stable)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

theorem chains (m N : ℕ) : ∃ p q, N < v p ∧ Path m p q := by
  suffices w : ∃ c, ∀ u, ∃ p, N < v p ∧ Path m p (c+3^(57*m)*u) by
    obtain ⟨c,f⟩:=w
    obtain ⟨p,hp,g⟩:=f 0
    exact ⟨p,_,hp,g⟩
  induction m with
  | zero => exact ⟨N,fun u => ⟨_,by unfold v;omega,.nil _⟩⟩
  | succ m ih =>
    obtain ⟨c,h⟩:=ih
    obtain ⟨a,b,k⟩:=crt c (57*m)
    refine ⟨s+3^57*b,fun u => ?_⟩
    have l:=link (b+3^(57*m)*u)
    rw [show r+2^90*(b+3^(57*m)*u)=c+3^(57*m)*(a+2^90*u) by
          rw [mul_add (2^90),←add_assoc,←k];ring,
        show s+3^57*(b+3^(57*m)*u)=s+3^57*b+3^(57*(m+1))*u by
          rw [Nat.mul_succ,pow_add];ring] at l
    obtain ⟨p,hp,g⟩:=h (a+2^90*u)
    exact ⟨p,hp,.snoc g l⟩

theorem cofinal (N m : ℕ) (odd : m%2=1) :
    ∃ q b, N < b ∧ 5^m*b ≤ 4^m*v q ∧ 2^40*b ≤ A (v q) ∧
      b < PairedGapTransfer.threshold (v q) ∧ Same (A (v q)) (B b) ∧ Same (C (v q)) (B b) := by
  obtain ⟨p,q,h,g⟩ := chains m N
  obtain ⟨a,b⟩:=g.endpoints.2 odd
  obtain ⟨_,t⟩:=witness p q (g.mono.2 (by omega)) a b
  exact ⟨q,_,h,g.balance.2,t⟩

#print axioms chains
#print axioms cofinal
end CollatzConjecture.PairedSwap
