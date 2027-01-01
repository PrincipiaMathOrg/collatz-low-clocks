import Collatz.Community.Ledger.DeepTowerJumpTwo
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.TriplingRationalFiveCycle
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient signed witness for the strength of a fixed binary gap

A single pair of signed traces landing at minus one produces another
binary period above an explicit height. Coprimality with the assumed
gap forces the two-way append-one comparison at every height at least
two. The final concrete instance is the binary gap of six.
-/
namespace CollatzConjecture.FixedBinaryGapSigned

open Function

/-- The two-way comparison between binary heights two and `d+2`,
uniformly over every positive input. -/
def BinaryGap (P : ℕ → Prop) (d : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → (P (4*u-1) ↔ P (2^(d+2)*u-1))

private def distance (a b : ℕ) : ℕ := (a-b)+(b-a)

/-- One pair of signed shortcut traces with coprime binary height gap. -/
structure Witness (d : ℕ) where
  precision : ℕ
  shift : ℕ
  leftClock : ℕ
  rightClock : ℕ
  leftOdds : ℕ
  rightOdds : ℕ
  positive : shift < 2^precision
  leftFits : leftClock ≤ precision+2
  rightFits : rightClock ≤ precision+d+2
  leftLands : (shortcutRationalNumeratorStep 1)^[leftClock] (-4*(shift:ℤ)-1) = -1
  rightLands : (shortcutRationalNumeratorStep 1)^[rightClock]
      (-(2:ℤ)^(d+2)*(shift:ℤ)-1) = -1
  leftCount : shortcutRationalOddCount 1 leftClock (-4*(shift:ℤ)-1) = leftOdds
  rightCount : shortcutRationalOddCount 1 rightClock
      (-(2:ℤ)^(d+2)*(shift:ℤ)-1) = rightOdds
  coprime : Nat.Coprime d (distance (precision+2-leftClock+leftOdds)
      (precision+d+2-rightClock+rightOdds))

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

private theorem positive_shift {M k u : ℕ} (small : k < 2^M) (up : 0 < u) :
    0 < 2^M*u-k := by
  have hg : k < 2^M*u := small.trans_le (Nat.le_mul_of_pos_right _ up)
  omega

private theorem lift_endpoint {g M k l o u : ℕ} (small : k < 2^M)
    (up : 0 < u) (fits : l ≤ M+g)
    (land : (shortcutRationalNumeratorStep 1)^[l] (-(2:ℤ)^g*(k:ℤ)-1) = -1)
    (count : shortcutRationalOddCount 1 l (-(2:ℤ)^g*(k:ℤ)-1) = o) :
    shortcutStep^[l] (2^g*(2^M*u-k)-1)=2^(M+g-l)*(3^o*u)-1 := by
  let v := 2^M*u-k
  have vp : 0 < v := positive_shift small up
  have hg : k ≤ 2^M*u := (small.trans_le (Nat.le_mul_of_pos_right _ up)).le
  have ip : 0 < 2^g*v := by positivity
  have ep : 0 < 2^(M+g-l)*(3^o*u) := by positivity
  have castv : (v:ℤ)=2^M*(u:ℤ)-(k:ℤ) := by
    dsimp only [v]
    rw [Nat.cast_sub hg]
    push_cast
    rfl
  have start : (1:ℤ)*((2^g*v-1:ℕ):ℤ)=-(2:ℤ)^g*(k:ℤ)-1+
      2^(l+(M+g-l))*(u:ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2^g*v),Nat.add_sub_of_le fits,pow_add 2 M g]
    push_cast
    rw [castv]
    ring
  have eq := shortcutRational_lift_numerator (by decide : (1:ℤ)%2=1) start land count
  have castEnd : ((2^(M+g-l)*(3^o*u)-1:ℕ):ℤ) =
      -1+2^(M+g-l)*(3^o*(u:ℤ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2^(M+g-l)*(3^o*u))]
    push_cast
    ring
  rw [←castEnd,one_mul] at eq
  exact_mod_cast eq

private theorem exchanged {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a o u : ℕ) (up : 0 < u) :
    P (2^a*(3^o*u)-1) ↔ P (2^(a+o)*u-1) := by
  have pos : 0 < 2^a*u := by positivity
  have eqn := label_iterate inv o (2^o*(2^a*u)-1)
  rw [adaptive_odd_shift o (2^a*u) pos,
    show 2^o*(2^a*u)=2^(a+o)*u by rw [pow_add]; ring,
    show 3^o*(2^a*u)=2^a*(3^o*u) by ring] at eqn
  exact eqn.symm

/-- A witness supplies the exact second binary height comparison for all
positive cofactors. -/
theorem comparison_of_witness {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d : ℕ} (w : Witness d) (gap : BinaryGap P d) {u : ℕ} (up : 0 < u) :
    P (2^(w.precision+2-w.leftClock+w.leftOdds)*u-1) ↔
      P (2^(w.precision+d+2-w.rightClock+w.rightOdds)*u-1) := by
  let v := 2^w.precision*u-w.shift
  have vp : 0 < v := positive_shift w.positive up
  have left := lift_endpoint (g:=2) w.positive up w.leftFits w.leftLands w.leftCount
  have rightFits : w.rightClock ≤ w.precision+(d+2) := by
    have := w.rightFits
    omega
  have right := lift_endpoint (g:=d+2) w.positive up rightFits w.rightLands w.rightCount
  rw [show w.precision+(d+2)=w.precision+d+2 by omega] at right
  have lo := label_iterate inv w.leftClock (4*v-1)
  have hi := label_iterate inv w.rightClock (2^(d+2)*v-1)
  change shortcutStep^[w.leftClock] (4*v-1)=2^(w.precision+2-w.leftClock)*(3^w.leftOdds*u)-1 at left
  change shortcutStep^[w.rightClock] (2^(d+2)*v-1)=
    2^(w.precision+d+2-w.rightClock)*(3^w.rightOdds*u)-1 at right
  rw [left] at lo
  rw [right] at hi
  exact (exchanged inv _ _ _ up).symm.trans (lo.symm.trans
    ((gap v vp).trans (hi.trans (exchanged inv _ _ _ up))))

private def Period (A : ℕ → Prop) (p : ℕ) : Prop := ∀ n, A n ↔ A (n+p)

private theorem period_mul {A : ℕ → Prop} {p : ℕ} (h : Period A p) (m : ℕ) :
    Period A (p*m) := by
  intro n
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (h _)

private theorem period_sub {A : ℕ → Prop} {a b : ℕ} (ha : Period A a) (hb : Period A b)
    (le : b≤a) : Period A (a-b) := by
  intro n
  have h := hb (n+(a-b))
  rw [show n+(a-b)+b=n+a by omega] at h
  exact (ha n).trans h.symm

private theorem period_gcd {A : ℕ → Prop} (a b : ℕ) (ha : Period A a) (hb : Period A b) :
    Period A (Nat.gcd a b) := by
  by_cases az : a=0
  · subst a
    simpa only [Nat.gcd_zero_left] using hb
  · have rem : Period A (b%a) := by
      rw [Nat.mod_eq_sub_mul_div]
      exact period_sub hb (period_mul ha _) (Nat.mul_div_le ..)
    rw [Nat.gcd_rec]
    exact period_gcd (b%a) a rem ha
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero az)

private theorem period_of_tail {A : ℕ → Prop} {d a b : ℕ}
    (pos : 0 < d) (hd : Period A d) (tail : ∀ n, A (n+a) ↔ A (n+b)) :
    Period A (distance a b) := by
  have lift {p q : ℕ} (pq : p≤q) (hq : ∀ n, A (n+p) ↔ A (n+q)) :
      Period A (q-p) := by
    intro n
    have thick : p ≤ n+d*p :=
      (Nat.le_mul_of_pos_left p pos).trans (Nat.le_add_left ..)
    have moved := hq (n+d*p-p)
    rw [show n+d*p-p+p=n+d*p by omega,
        show n+d*p-p+q=(n+(q-p))+d*p by omega] at moved
    have iter := period_mul hd p
    exact (iter n).trans (moved.trans (iter (n+(q-p))).symm)
  rcases le_total a b with le|le
  · simpa only [distance,Nat.sub_eq_zero_of_le le,zero_add] using lift le tail
  · simpa only [distance,Nat.sub_eq_zero_of_le le,add_zero] using lift le (fun n => (tail n).symm)

/-- One coprime signed witness converts the fixed binary gap into
adjacency at every binary height at least two. -/
theorem adjacent_of_witness {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d : ℕ} (pos : 0 < d) (w : Witness d) (gap : BinaryGap P d)
    {u : ℕ} (up : 0 < u) (n : ℕ) :
    P (2^(n+2)*u-1) ↔ P (2^(n+3)*u-1) := by
  let A : ℕ → Prop := fun n => P (2^(n+2)*u-1)
  let a := w.precision+2-w.leftClock+w.leftOdds
  let b := w.precision+d+2-w.rightClock+w.rightOdds
  have pd : Period A d := by
    intro n
    have h := gap (2^n*u) (by positivity)
    rw [show 4*(2^n*u)=2^(n+2)*u by rw [pow_add]; ring,
        show 2^(d+2)*(2^n*u)=2^(n+d+2)*u by
          rw [show n+d+2=n+(d+2) by omega,pow_add]; ring] at h
    exact h
  have tail (n : ℕ) : A (n+a) ↔ A (n+b) := by
    have j := comparison_of_witness inv w gap (u:=2^(n+2)*u) (by positivity)
    change P (2^a*(2^(n+2)*u)-1) ↔ P (2^b*(2^(n+2)*u)-1) at j
    dsimp only [A]
    rw [show 2^a*(2^(n+2)*u)=2^(n+a+2)*u by
          rw [show n+a+2=a+(n+2) by omega,pow_add]; ring,
        show 2^b*(2^(n+2)*u)=2^(n+b+2)*u by
          rw [show n+b+2=b+(n+2) by omega,pow_add]; ring] at j
    exact j
  have one := period_gcd d (distance a b) pd (period_of_tail pos pd tail)
  have cop : Nat.gcd d (distance a b)=1 := w.coprime
  rw [cop] at one
  exact one n

private theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- A positive binary gap with a certified coprime signed witness is
equivalent to the Collatz conjecture. -/
theorem collatz_iff_binary_gap {d : ℕ} (pos : 0 < d) (w : Witness d) :
    (∀ n, 0 < n → ReachesOne n) ↔ BinaryGap ReachesOne d := by
  constructor
  · intro all u up
    have hn : 2 ≤ (2:ℕ)^(d+2) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1≤d+2)
    have hm : 2 ≤ 2^(d+2)*u := hn.trans (Nat.le_mul_of_pos_right _ up)
    exact iff_of_true (all _ (by omega)) (all _ (by omega))
  · intro gap
    refine DeepTowerJumpTwo.collatz_iff_append_one.mpr (fun u up => ?_)
    exact (adjacent_of_witness reaches_invariant pos w gap up 0).mp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private def witnessSix : Witness 6 :=
  ⟨36,7,8,44,2,21,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- The two-way binary gap of six is equivalent to Collatz. The two
signed traces start at `-29` and `-1793`, and their induced heights
are `32` and `21`. -/
theorem collatz_iff_binary_six :
    (∀ n, 0 < n → ReachesOne n) ↔ BinaryGap ReachesOne 6 :=
  collatz_iff_binary_gap (by decide) witnessSix

#print axioms comparison_of_witness
#print axioms adjacent_of_witness
#print axioms collatz_iff_binary_gap
#print axioms collatz_iff_binary_six

end CollatzConjecture.FixedBinaryGapSigned
