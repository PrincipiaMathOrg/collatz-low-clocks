import Collatz.Community.Ledger.Ray40RowTenNecessity
import Collatz.Community.Ledger.Ray40ShortReturnCandidate
import Collatz.Community.Ledger.Row314AnchorAsymmetry
import Collatz.Community.Ledger.Row314OriginalAnchorGap

namespace CollatzConjecture.Ray40NegativeFiveCycle
open Function
set_option maxHeartbeats 6000000

private theorem first_step {u : ℕ} (large : 5 ≤ u) : shortcutStep (2*u-5)=3*u-7 := by
  have odd : (2*u-5)%2≠0 := by omega
  simp only [shortcutStep,Nat.even_iff,ite_eq_right odd]
  omega

private theorem second_step {u : ℕ} (large : 5 ≤ u) : shortcutStep (6*u-7)=9*u-10 := by
  have odd : (6*u-7)%2≠0 := by omega
  simp only [shortcutStep,Nat.even_iff,ite_eq_right odd]
  omega

/-- The positive affine realization of the three negative shortcut germs. -/
theorem three_steps {u : ℕ} (large : 5 ≤ u) :
    shortcutStep (8*u-5)=12*u-7 ∧
    shortcutStep^[2] (8*u-5)=18*u-10 ∧
    shortcutStep^[3] (8*u-5)=9*u-5 := by
  have first : shortcutStep (8*u-5)=12*u-7 := by
    simpa only [←Nat.mul_assoc,show (2:ℕ)*4=8 by decide,show (3:ℕ)*4=12 by decide] using
      first_step (u:=4*u) (by omega)
  have mid : shortcutStep (12*u-7)=18*u-10 := by
    simpa only [←Nat.mul_assoc,show (6:ℕ)*2=12 by decide,show (9:ℕ)*2=18 by decide] using
      second_step (u:=2*u) (by omega)
  have next : shortcutStep (18*u-10)=9*u-5 := by
    have even : (18*u-10)%2=0 := by omega
    simp only [shortcutStep,Nat.even_iff,ite_eq_left even]
    omega
  have two : shortcutStep^[2] (8*u-5)=18*u-10 := by
    change shortcutStep (shortcutStep (8*u-5))=18*u-10
    rw [first,mid]
  have three : shortcutStep^[3] (8*u-5)=9*u-5 := by
    rw [show 3=2+1 by decide,iterate_succ_apply',two,next]
  exact ⟨first,two,three⟩

/-- Up to any clock fixed by this cylinder, the lower represented q arm
never goes below its initial value. A full turn replaces 8*u-5 by 9*u-5. -/
theorem no_drop {n J z : ℕ} (clock : n ≤ J) (large : 5 ≤ z) :
    2^J*z-5 ≤ shortcutStep^[n] (2^J*z-5) := by
  induction n using Nat.strong_induction_on generalizing J z with
  | ind n ih =>
    rcases n with _|(_|(_|r))
    · simp
    · let u := 2^(J-1)*z
      have addr : 2^J*z=2*u := by
        have pow : (2:ℕ)^J=2*2^(J-1) := by rw [←pow_succ',Nat.sub_add_cancel clock]
        rw [pow]; dsimp only [u]; ring
      have hu : 5 ≤ u := large.trans (Nat.le_mul_of_pos_left z (Nat.two_pow_pos _))
      rw [addr,iterate_one,first_step hu]
      omega
    · let u := 2^(J-2)*z
      have addr : 2^J*z=4*u := by
        have pow : (2:ℕ)^J=2^2*2^(J-2) := by rw [←pow_add,Nat.add_sub_of_le clock]
        rw [pow]; dsimp only [u]; ring
      have hu : 5 ≤ u := large.trans (Nat.le_mul_of_pos_left z (Nat.two_pow_pos _))
      have start : shortcutStep (4*u-5)=6*u-7 := by
        simpa only [←Nat.mul_assoc,show (2:ℕ)*2=4 by decide,show (3:ℕ)*2=6 by decide] using
          first_step (u:=2*u) (by omega)
      rw [addr]
      change 4*u-5 ≤ shortcutStep (shortcutStep (4*u-5))
      rw [start,second_step hu]
      omega
    · let u := 2^(J-3)*z
      have e : 3 ≤ J := by omega
      have addr : 2^J*z=8*u := by
        have pow : (2:ℕ)^J=2^3*2^(J-3) := by rw [←pow_add,Nat.add_sub_of_le e]
        rw [pow]; dsimp only [u]; ring
      have hu : 5 ≤ u := large.trans (Nat.le_mul_of_pos_left z (Nat.two_pow_pos _))
      have turn : shortcutStep^[3] (2^J*z-5)=2^(J-3)*(9*z)-5 := by
        rw [addr,(three_steps hu).2.2]
        dsimp only [u]
        rw [show 9*(2^(J-3)*z)=2^(J-3)*(9*z) by ring]
      have step_lower : 2^J*z-5 ≤ shortcutStep^[3] (2^J*z-5) := by
        rw [addr,(three_steps hu).2.2]
        omega
      have next := ih r (by omega) (J:=J-3) (z:=9*z) (by omega) (by omega)
      rw [show r+1+1+1=r+3 by omega,iterate_add_apply shortcutStep r 3,turn]
      exact (step_lower.trans_eq turn).trans next

#print axioms three_steps
#print axioms no_drop
end CollatzConjecture.Ray40NegativeFiveCycle

namespace CollatzConjecture.Ray40NegativeFiveInterval
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A row_fee)
open Row314CostedPointed (K)
open Row314FundedBasin (Path)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (Live rank)
open Row314ExternalBudget (previous)
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate
open private rowIndex rowAddress request_bounds from Collatz.Community.Ledger.Ray40RowTenNecessity
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 30000

private theorem buyer_upper (v : ℕ) : buyer v < 5388*terminal v := by
  change 48158230212370+169075682574336*v < 5388*(8938342108+31381059609*v)
  calc
    _ < 5388*8938342108+169075682574336*v :=
      Nat.add_lt_add_right (by decide : 48158230212370 < 5388*8938342108) _
    _ ≤ 5388*8938342108+(5388*31381059609)*v :=
      Nat.add_le_add_left (Nat.mul_le_mul_right v (by decide)) _
    _ = _ := by ring

/-- A strict upper bound for the actual original wallet, scaled by the
full row-10 interval price. The denominator slack is included. -/
theorem buyer_fraction {v w : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4239*w) :
    1000*old (buyer v) < 786*(K*A*196609*(3^4239*w)) := by
  have step := buyer_upper v
  rw [addr] at step
  have compare : 1+4^4239*w ≤ (4^4239+1)*w := calc
    _ ≤ w+4^4239*w := Nat.add_le_add_right wp _
    _ = _ := by ring
  have buyerLt : buyer v < 5388*((4^4239+1)*w) :=
    step.trans_le (Nat.mul_le_mul_left _ compare)
  have cap : 1000*2^30*5388*(4^4239+1)<786*A*196609*3^4239 := by decide +kernel
  rw [old_buyer]
  calc
    _ = (K*(1000*2^30))*buyer v := by ring
    _ < (K*(1000*2^30))*(5388*((4^4239+1)*w)) :=
      Nat.mul_lt_mul_of_pos_left buyerLt (by positivity)
    _ = K*((1000*2^30*5388*(4^4239+1))*w) := by ring
    _ < K*((786*A*196609*3^4239)*w) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right cap wp) (Nat.succ_pos _)
    _ = _ := by ring

/-- At or above the uncontracted q, one actual row of the full interval
is already too expensive for the original buyer wallet. -/
theorem required_row_exceeds {v w N : ℕ} (wp : 0 < w) (addr : terminal v=1+4^4239*w)
    (large : 3^4239*w ≤ N) : ∃ j, 10+288*j < 196609*N ∧ old (buyer v)<old (10+288*j) := by
  let q : ℕ := 3^4239*w
  have qp : 0 < q := Nat.mul_pos (by positivity) wp
  have Np : 0 < N := qp.trans_le large
  have ⟨fee_lower,inside⟩ := request_bounds Np
  have upper := buyer_fraction wp addr
  have reduce : 786*(K*A*196609*q) ≤ 1000*(K*A*196000*q) := calc
    _ = (K*A*q)*(786*196609) := by ring
    _ ≤ (K*A*q)*(1000*196000) := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring
  have buyer_fee : old (buyer v)<K*A*196000*q :=
    Nat.lt_of_mul_lt_mul_left (upper.trans_le reduce)
  refine ⟨rowIndex N,inside,?_⟩
  rw [row_fee]
  have under : 196000*q ≤ rowAddress N := (Nat.mul_le_mul_left _ large).trans fee_lower
  exact buyer_fee.trans_le ((Nat.mul_assoc (K*A) 196000 q).le.trans (Nat.mul_le_mul_left _ under))

private theorem terminal_ge_v (v : ℕ) : v ≤ terminal v := by
  change v ≤ 8938342108+31381059609*v
  exact (Nat.le_mul_of_pos_left v (by decide)).trans (Nat.le_add_left _ _)

private theorem w_grows {k v w Q : ℕ} (addr : terminal v=1+4^k*w)
    (big : 1+4^k*Q ≤ v) : Q ≤ w := by
  have comparison := big.trans (terminal_ge_v v)
  rw [addr] at comparison
  have positive : 0 < (4:ℕ)^k := by positivity
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left comparison) positive

private theorem chart_phase {q J : ℕ} (large : 4 ≤ J) (big : 5*(2^J) ≤ q)
    (modulus : Nat.ModEq (2^J) q (2^J-5)) :
    q%16=11 ∧ ∃ z : ℕ, 5 ≤ z ∧ q=2^J*z-5 := by
  let M : ℕ := 2^J
  have M16 : 16 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) large
  have Mpos : 0 < M := by dsimp only [M]; positivity
  have div16 : 16∣M := Nat.pow_dvd_pow 2 large
  have target : (M-5)%16=11 := by
    have zero := Nat.mod_eq_zero_of_dvd div16
    omega
  have reduce : q%16=(M-5)%16 := modulus.of_dvd div16
  have remainder : q%M=M-5 := by
    change q%M=(M-5)%M at modulus
    exact modulus.trans (Nat.mod_eq_of_lt (by omega))
  have quot : 5 ≤ q/M := (Nat.le_div_iff_mul_le Mpos).mpr big
  refine ⟨reduce.trans target, q/M+1,by omega,?_⟩
  calc
    q = q%M+M*(q/M) := (Nat.mod_add_div _ _).symm
    _ = (M-5)+M*(q/M) := by rw [remainder]
    _ = _ := by
      change (M-5)+M*(q/M)=M*(q/M+1)-5
      rw [Nat.mul_add,Nat.mul_one]
      omega

/-- For every purported common clock bound and every size threshold there
is an original exact depth-8478 buyer where all lower-arm interval contacts
through that clock bound require an unaffordable row-10 request. -/
theorem cofinal_obstruction (clock floor : ℕ) :
    ∃ v w J z : ℕ, floor ≤ v ∧ 0 < w ∧ terminal v=1+4^4239*w ∧ w%2=1 ∧
      J=max 4 clock ∧ 5 ≤ z ∧ 3^4239*w=2^J*z-5 ∧ (3^4239*w)%16=11 ∧
      ∀ n ≤ clock, ∀ N : ℕ, shortcutStep^[n] (3^4239*w) ≤ N →
        ∃ j, 10+288*j < 196609*N ∧ old (buyer v)<old (10+288*j) := by
  let J := max 4 clock
  let M : ℕ := 2^J
  let bound : ℕ := max floor (1+4^4239*(5*M))
  have e : 4 ≤ J := le_max_left _ _
  have Jpos : 0 < J := (by decide : 0 < 4).trans_le e
  have first : 16 ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e
  have even : M%2=0 := by
    have div : 2∣M := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ J from Jpos)
    exact Nat.mod_eq_zero_of_dvd div
  have odd : (M-5)%2=1 := by omega
  obtain ⟨v,w,ranked,wp,addr,wodd,modulus⟩ :=
    cofinal_dyadic (k:=4239) (m:=J) Jpos odd bound
  have wLarge : 5*M ≤ w := w_grows addr ((le_max_right _ _).trans ranked)
  have positive : 0 < (3:ℕ)^4239 := by positivity
  have qLarge : 5*M ≤ 3^4239*w := wLarge.trans (Nat.le_mul_of_pos_left w positive)
  obtain ⟨phase,z,zLarge,q⟩ := chart_phase e qLarge modulus
  refine ⟨v,w,J,z,(le_max_left _ _).trans ranked,wp,addr,wodd,rfl,zLarge,q,phase,?_⟩
  intro n clockBound N atMost
  have nJ : n ≤ J := clockBound.trans (le_max_right _ _)
  have stays := Ray40NegativeFiveCycle.no_drop nJ zLarge
  rw [←q] at stays
  exact required_row_exceeds wp addr (stays.trans atMost)

/-- In the selector-three phase the original upper arm has the ordinary
label of q itself. This holds for every invariant predicate. -/
theorem represented_labels {k v w : ℕ} (kp : 0 < k) (addr : terminal v=1+4^k*w)
    (rest : (3^k*w)%16=11) {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n)) :
    (P (buyer v)↔P (1+3^k*w)) ∧ (P (9*buyer v-1)↔P (3^k*w)) := by
  let q := 3^k*w
  let a := 1+q
  let m := 3+4*(q/16)
  have qeq : q=11+16*(q/16) := (Nat.mod_add_div q 16).symm.trans (by rw [rest])
  have aeq : a=2^2*m := by dsimp only [a,m]; omega
  have mp : 0 < m := by dsimp only [m]; omega
  have selector : (3^2*m)%4=3 := by dsimp only [m]; omega
  have aLower : a-1=q := by dsimp only [a]; omega
  have aUpper : 3*a-1=2+3*q := by dsimp only [a]; omega
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints kp addr
  have hiEq : shortcutStep^[33+2*k] (9*buyer v-1)=3*a-1 := by
    rw [hi,aUpper,pow_succ' (3:ℕ) k, Nat.mul_assoc]
  have fork := Ray40PricedSelectorFork.fork_mod_three aeq mp selector
  rw [aLower] at fork
  exact ⟨labels_of_meet inv (j:=0) lo,
    (labels_of_meet inv (j:=0) hiEq).trans (labels_of_meet inv fork)⟩

/-- Only the exact retained-rank induction context identifies anchor
membership with these two ordinary reachability labels. -/
theorem retained_anchors {v w : ℕ} (addr : terminal v=1+4^4239*w)
    (rest : (3^4239*w)%16=11) (live : Live (buyer v)) (same : previous (buyer v)=old (buyer v))
    (below : Below rank ReachesOne (buyer v)) :
    (Path old (old (buyer v)) (buyer v) 1 ↔ ReachesOne (1+3^4239*w)) ∧
    (Path old (old (buyer v)) (9*buyer v-1) 1 ↔ ReachesOne (3^4239*w)) := by
  obtain ⟨lo,hi⟩ := represented_labels (by decide) addr rest invariant
  exact ⟨(Row314AnchorAsymmetry.anchor_iff_reaches live same below).trans lo,
    (Row314AnchorAsymmetry.anchor_iff_reaches live same below).trans hi⟩

/-- The anchor-gap guard already rules out ordinary reaching for both
labels together. An argument using it cannot assume the opposite. -/
theorem anchor_guard_not_both {v w : ℕ} (addr : terminal v=1+4^4239*w)
    (rest : (3^4239*w)%16=11) (gap : Row314OriginalAnchorGap.AnchorGap (buyer v)) :
    ¬(ReachesOne (1+3^4239*w) ∧ ReachesOne (3^4239*w)) := by
  obtain ⟨lo,hi⟩ := represented_labels (by decide) addr rest invariant
  rintro ⟨l,r⟩
  exact (Row314OriginalAnchorGap.anchor_misses_ordinary gap).elim
    (fun bad => bad (lo.mpr l)) (fun bad => bad (hi.mpr r))

#print axioms buyer_fraction
#print axioms required_row_exceeds
#print axioms cofinal_obstruction
#print axioms represented_labels
#print axioms retained_anchors
#print axioms anchor_guard_not_both
end CollatzConjecture.Ray40NegativeFiveInterval
