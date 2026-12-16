import Collatz.Community.Ledger.TowerDescentPlacement
import Collatz.Community.Ledger.IteratedTowerMeetings

/-!
# Two distinct affordable endpoints after a variable number of ordinary steps

A seven-step entrance with one odd step is followed by k+9 six-step
entrances. The endpoints remain distinct at the time both are affordable.
The prescribed terminal residue rules out every terminating relay list.
-/
namespace CollatzConjecture.TowerDescentDynamics

open Function
open TriplingProfile214ThickOriginalS (T worst_halvings)
open RelayTowerWords (Head Hop Accept)
open TowerDescentPlacement (Chain)
open private exponents quotient_odd from Collatz.Community.Ledger.RelayTowerWords

def crest (k w : ℕ) := 3^(4*k+2)*w
def clock (k : ℕ) := 8+6*(k+9)

abbrev Trail := TowerDescentPlacement.Witness

private theorem residue {h : Hop} {c v : ℕ} (eqn : h.head.left*c+h.head.bias=2^h.clock*v) :
    c%16=match h.head with | .six => 9 | .seven => 13 := by
  obtain ⟨hd,n⟩:=h
  cases hd <;> dsimp only [Hop.clock,Head.left,Head.bias,Head.width] at eqn ⊢
  · rw [pow_add,show (2:ℕ)^6=64 by decide,show 2^n*64*v=64*(2^n*v) by ring] at eqn
    omega
  · rw [pow_add,show (2:ℕ)^7=128 by decide,show 2^n*128*v=128*(2^n*v) by ring] at eqn
    omega

private theorem closed_dead {c : ℕ} (fixed : c%16=1) (xs : List Hop) : ¬Accept xs c := by
  cases xs with
  | nil => change ¬c%4=3;omega
  | cons h hs =>
    rintro ⟨v,_,eqn,_⟩
    have src:=residue (h:=h) eqn
    cases hd:h.head with
    | six => rw [hd] at src;change c%16=9 at src;omega
    | seven => rw [hd] at src;change c%16=13 at src;omega

private theorem prepend_dead {h : Hop} {c v : ℕ} (odd : v%2=1)
    (eqn : h.head.left*c+h.head.bias=2^h.clock*v)
    (later : ∀ xs : List Hop, ¬Accept xs (h.output*v)) (xs : List Hop) : ¬Accept xs c := by
  have here:=residue (h:=h) eqn
  cases xs with
  | nil =>
    change ¬c%4=3
    cases hd:h.head with
    | six => rw [hd] at here;change c%16=9 at here;omega
    | seven => rw [hd] at here;change c%16=13 at here;omega
  | cons b bs =>
    rintro ⟨u,_,eu,tail⟩
    have there:=residue (h:=b) eu
    have same : h.head=b.head := by cases eh:h.head <;> cases eb:b.head <;> simp_all
    have e : 2^h.clock*v=2^b.clock*u := by rw [←eqn,←eu,same]
    have times:=exponents odd (quotient_odd tail) e
    have heads : h=b := by
      obtain ⟨ha,n⟩:=h
      obtain ⟨hb,m⟩:=b
      dsimp only at same;subst hb
      dsimp only [Hop.clock] at times
      have eq : n=m := by omega
      subst m;rfl
    subst b
    have vu:=Nat.eq_of_mul_eq_mul_left (by positivity) e
    subst u
    exact later bs tail

private theorem chain_odd {r y z : ℕ} (path : Chain r y z) (endphase : z%16=9) : y%2=1 := by
  cases path with
  | nil => omega
  | cons eqn _ => omega

private theorem chain_dead {r y z : ℕ} (path : Chain r y z) (endphase : z%16=9) :
    ∀ xs : List Hop, ¬Accept xs (9*y) := by
  induction path with
  | nil => apply closed_dead;omega
  | cons eqn rest ih =>
    apply prepend_dead (h:=⟨.six,0⟩) (chain_odd rest endphase)
    · simpa only [Head.left,Head.bias,Hop.clock,Head.width,Nat.one_mul,show (2:ℕ)^(0+6)=64 by decide] using eqn
    · exact ih endphase

private theorem first_eq {k w y z : ℕ} (h : Trail k w y z) : 9*crest k w+43=2^(1+7)*y := by
  have e : 9*crest k w=81*(3^(4*k)*w) := by dsimp only [crest];ring
  rw [e];exact h.head

theorem Trail.phase {k w y z : ℕ} (h : Trail k w y z) : (crest k w)%16=13 :=
  residue (h:=⟨.seven,1⟩) (first_eq h)

/-- This physical input is outside every finite terminating list,
including lists of arbitrarily large length and clock. -/
theorem Trail.dead {k w y z : ℕ} (h : Trail k w y z) (xs : List Hop) : ¬Accept xs (crest k w) :=
  prepend_dead (h:=⟨.seven,1⟩) (chain_odd h.chain h.terminal) (first_eq h)
    (chain_dead h.chain h.terminal) xs

private def Swap (a b x y : ℕ) : Prop := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

private theorem follow {r y z : ℕ} (path : Chain r y z) (endphase : z%16=9) :
    Swap (T^[6*r] (9*y-1)) (T^[6*r] (27*y-1)) (9*z-1) (27*z-1) := by
  induction path with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @cons r y u z eqn rest ih =>
    have op:=chain_odd rest endphase
    have step:=ShortCanonicalTowerChart.relay (c:=9*y) (n:=0) (v:=u) (by omega) eqn
    change T^[6] (9*y-1)=27*u-1 ∧ T^[6] (3*(9*y)-1)=9*u-1 ∧ _ at step
    have go (x : ℕ) : T^[6*(r+1)] x=T^[6*r] (T^[6] x) := by
      rw [Nat.mul_succ,iterate_add_apply]
    rw [go,go,step.1,show 27*y-1=3*(9*y)-1 by omega,step.2.1]
    exact (ih endphase).elim (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩) (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩)

private theorem last_pair {k w y z : ℕ} (h : Trail k w y z) :
    Swap (T^[clock k] (crest k w-1)) (T^[clock k] (3*crest k w-1)) (9*z-1) (27*z-1) ∧
      T^[clock k] (9*crest k w-1)=T^[clock k] (3*crest k w-1) := by
  have op:=chain_odd h.chain h.terminal
  have st:=ShortSevenTowerChart.relay_values (n:=1) (v:=y) (by omega) (first_eq h)
  change T^[8] (crest k w-1)=27*y-1 ∧ T^[8] (3*crest k w-1)=9*y-1 ∧
    T^[8] (9*crest k w-1)=9*y-1 at st
  have go (x : ℕ) : T^[clock k] x=T^[6*(k+9)] (T^[8] x) := by
    rw [clock,Nat.add_comm 8,iterate_add_apply]
  simp only [go,st.1,st.2.1,st.2.2,and_true]
  exact (follow h.chain h.terminal).elim (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩) (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩)

/-- At the displayed, grade-dependent clock every ordinary endpoint
is positive and is at most 27 times the terminal cofactor. -/
theorem Trail.endpoints {k w y z : ℕ} (h : Trail k w y z) (K : ℕ) (mem : K∈({1,3,9}:Finset ℕ)) :
    ∃ n, 0<n ∧ n≤27*z ∧ shortcutStep^[clock k] (K*crest k w-1)=n := by
  have pos : 0<z := by have p:=h.terminal;omega
  obtain ⟨swap,same⟩:=last_pair h
  have choose (x : ℕ) (two : x=9*z-1 ∨ x=27*z-1) :
      ∃ n, 0<n ∧ n≤27*z ∧ x=n := ⟨x,by omega,by omega,rfl⟩
  have lower := swap.elim (fun ⟨a,_⟩ => Or.inl a) (fun ⟨a,_⟩ => Or.inr a)
  have upper := swap.elim (fun ⟨_,b⟩ => Or.inr b) (fun ⟨_,b⟩ => Or.inl b)
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · rw [one_mul];exact choose _ lower
  · exact choose _ upper
  · exact choose _ (upper.elim (fun e => Or.inl (same.trans e)) (fun e => Or.inr (same.trans e)))

/-- The two lower/upper comparisons stay distinct through the paid endpoints. -/
theorem Trail.apart {k w y z : ℕ} (h : Trail k w y z) (K : ℕ) (mem : K=3 ∨ K=9) :
    T^[clock k] (crest k w-1)≠T^[clock k] (K*crest k w-1) := by
  have pos : 0<z := by have p:=h.terminal;omega
  obtain ⟨swap,same⟩:=last_pair h
  rcases mem with rfl|rfl <;> rcases swap with ⟨a,b⟩|⟨a,b⟩ <;> omega

private theorem clock_fits {B k w : ℕ} (room : 2^(11*k+110)≤B) (above : B<8*(2^(4*k)*w)) :
    3^(clock k)≤crest k w := by
  have budget : 8*(2^(4*k)*2^(4*k+96))≤B := by
    have eq : 8*(2^(4*k)*2^(4*k+96))=2^(8*k+99) := by
      rw [show 8*k+99=3+((4*k)+(4*k+96)) by omega,pow_add (2:ℕ) 3 ((4*k)+(4*k+96)),
        pow_add (2:ℕ) (4*k) (4*k+96)]
      rfl
    rw [eq]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 8*k+99≤11*k+110)).trans room
  have high : 2^(4*k+96)<w := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (budget.trans_lt above))
  have tall : 3^(2*k+60)≤2^(4*k+96) := by
    rw [pow_add (3:ℕ) (2*k) 60,pow_add (2:ℕ) (4*k) 96,show 4*k=2*(2*k) by omega,
      pow_mul (2:ℕ) 2 (2*k)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) _) (by decide +kernel)
  rw [clock,show 8+6*(k+9)=(4*k+2)+(2*k+60) by omega,pow_add (3:ℕ) (4*k+2)]
  exact Nat.mul_le_mul_left _ (tall.trans high.le)

theorem Trail.no_meeting {k w y z B : ℕ} (h : Trail k w y z) (room : 2^(11*k+110)≤B)
    (above : B<8*(2^(4*k)*w)) (K : ℕ) (mem : K=3 ∨ K=9) {i j : ℕ}
    (li : i≤clock k) (lj : j≤clock k) :
    shortcutStep^[i] (crest k w-1)≠shortcutStep^[j] (K*crest k w-1) := by
  have odd : Odd K := by rcases mem with rfl|rfl <;> decide
  exact OrdinaryAffineMeetingClocks.tower_no_early odd (clock_fits room above) (h.apart K mem) li lj

/-- The price of the starting tower alone forces every forward value
strictly above the physical parent through clock 2k. -/
theorem early_floor {B k w : ℕ} (above : B<8*(2^(4*k)*w)) (K : ℕ) (kp : 0<K) {i : ℕ}
    (li : i≤2*k) : B<shortcutStep^[i] (K*crest k w-1) := by
  have power : 2^(2*k)*2^(4*k)≤3^(4*k) := by
    rw [←pow_add,show 2*k+4*k=6*k by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have scaled:=Nat.mul_lt_mul_of_pos_left above (by positivity : 0<(2:ℕ)^(2*k))
  have e : 2^(2*k)*B<8*((2^(2*k)*2^(4*k))*w) := by convert scaled using 1;ring
  have wide:=e.trans_le (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right w power))
  have base : 2^(2*k)*B<crest k w-1 := by
    rw [crest,show 3^(4*k+2)*w=9*(3^(4*k)*w) by ring];omega
  have lifted:=base.trans_le (Nat.sub_le_sub_right (Nat.le_mul_of_pos_left (crest k w) kp) 1)
  have bound:=(worst_halvings (K*crest k w-1) i).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) li))
  exact Nat.lt_of_mul_lt_mul_left (lifted.trans_le bound)

#print axioms Trail.dead
#print axioms Trail.endpoints
#print axioms Trail.no_meeting
#print axioms early_floor
end CollatzConjecture.TowerDescentDynamics
