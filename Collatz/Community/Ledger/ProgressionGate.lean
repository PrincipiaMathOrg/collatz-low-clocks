import Collatz.Community.Ledger.CommonOrbitTests
import Collatz.Community.Ledger.ShortcutBasics

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# A first return at 8 mod 9 and a finite signed-list input

At inputs x other than 1,2,4, the shortcut T reaches 8 mod 9.
first_gate gives a deadline of 6 steps per bit. A first return
from a marked x>8 exists by next_gate. Its only increases are

  x odd       -> (3x+1)/2 in one step
  x = 6 mod 8 -> (9x+10)/8 in three steps.

Every other first return ends at most at 15x/16. See
GateReturn.odd, GateReturn.three and GateReturn.fall.

finite_mark_test and exact_first_mark: for any finite radius R,
checking all positive starts up to R is equivalent to checking
9i+8 for just the indices 4i+3 <= R. The least failure on the
two lists has the same index.

laneTest_sound packs an arithmetic progression in base 2^64. Each
of 320 shortcut updates uses a bit test, arithmetic and division.
Two high bits are checked clear before each step and the individual
trajectories are recovered in laneRun_strip. Twelve batches use
kernel reduction, for 187500 marks in total. first_marks and
batch_home prove a finite input for the density inequalities.
No claim of a verification record or of either open step.
-/

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

/-- First date strictly below H, capped at L, including date zero. -/
def lag (H : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L+1, x => if x < H then 0 else lag H L (T x)+1

def endAt (H L x : ℕ) := T^[lag H L x] x

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

lemma one_short (x : ℕ) : One x ↔ ∃ i, T^[i] x = 1 := reachesOne_iff_shortcut x

lemma one_after (x t : ℕ) : One x ↔ One (T^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (one_stable.short _)

lemma avoids_bottom (v : 0 < x) (q : ¬ One x) : 15 < x := by
  by_contra! h
  have e : ∀ x ≤ 15, 0 < x → endAt 2 32 x = 1 := by decide +kernel
  exact q ((one_short x).mpr ⟨lag 2 32 x,e x h v⟩)

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-!
## First return to the same progression, retaining the home point 8

The evens 2 and 4 and the odd 1 lie downstream of 8. Every other
positive start stays out of these three points until its first mark.
-/

def Gate8 (x : ℕ) := x%9=8

def Above8 (x : ℕ) := x=3 ∨ 5 ≤ x

lemma even_line (l : x%2=0) : 2*T x=x := by
  have g : Even x := Nat.even_iff.mpr l
  simp only [T,ite_eq_left g];omega

lemma step_cases (x : ℕ) :
    (x%2=0 ∧ 2*T x=x) ∨ (x%2=1 ∧ 2*T x=3*x+1) := by
  rcases Nat.even_or_odd x with l|l
  · exact Or.inl ⟨Nat.even_iff.mp l,even_line (Nat.even_iff.mp l)⟩
  exact Or.inr ⟨Nat.odd_iff.mp l,T_odd l⟩

lemma gate_pair (f : ¬ Gate8 (T (T x))) : 4*T (T x) ≤ 3*x+2 := by
  have r := step_cases x
  have s := step_cases (T x)
  unfold Gate8 at f
  omega

lemma above8_step (g : Above8 x) (q : ¬ Gate8 x) : Above8 (T x) := by
  have r := step_cases x
  unfold Gate8 at q
  unfold Above8 at *
  omega

lemma above_pair (g : Above8 x) (q : ¬ Gate8 x) (e : ¬ Gate8 (T x)) :
    Above8 (T (T x)) := above8_step (above8_step g q) e

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

lemma gate_six (g : Above8 x) (q : ∀ i ≤ 6, ¬ Gate8 (T^[i] x)) :
    Above8 (T^[6] x) ∧ 2*T^[6] x ≤ x + 2 := by
  have a : Above8 (T^[2] x) := above_pair g (q 0 (by decide)) (q 1 (by decide))
  have b : Above8 (T^[4] x) := above_pair a (q 2 (by decide)) (q 3 (by decide))
  refine ⟨above_pair b (q 4 (by decide)) (q 5 (by decide)),?_⟩
  have f : 4*T^[2] x ≤ 3*x+2 := gate_pair (x:=x) (q 2 (by decide))
  have r : 4*T^[4] x ≤ 3*T^[2] x+2 := gate_pair (x:=T^[2] x) (q 4 (by decide))
  have s : 4*T^[6] x ≤ 3*T^[4] x+2 := gate_pair (x:=T^[4] x) (q 6 (by decide))
  unfold Above8 at g
  omega

/-- An unconditional finite deadline for reaching 8 mod 9. -/
theorem first_gate (g : Above8 x) (l : x < 2^d+2) :
    ∃ i ≤ 6*d, Gate8 (T^[i] x) := by
  induction d generalizing x with
  | zero => unfold Above8 at g;omega
  | succ d ih =>
    by_cases q : ∃ i ≤ 6, Gate8 (T^[i] x)
    · obtain ⟨i,u,v⟩ := q
      exact ⟨i,by omega,v⟩
    push Not at q
    obtain ⟨r,p⟩ := gate_six g q
    rw [pow_succ] at l
    obtain ⟨i,u,v⟩ := ih r (by omega)
    exact ⟨i+6,by omega,by rw [Function.iterate_add_apply];exact v⟩

theorem next_gate (a : Gate8 x) (b : 8 < x) (l : x < 2^d) :
    ∃ i, 0 < i ∧ i ≤ 6*(d+1)+1 ∧ Gate8 (T^[i] x) := by
  have f := step_cases x
  unfold Gate8 at a
  obtain ⟨i,u,v⟩ := first_gate (d:=d+1) (x:=T x) (by unfold Above8;omega)
    (by rw [pow_succ];omega)
  exact ⟨i+1,by omega,by omega,by rw [Function.iterate_succ_apply];exact v⟩

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

structure GateReturn (x t : ℕ) : Prop where
  start : Gate8 x
  large : 8 < x
  time : 0 < t
  stop : Gate8 (T^[t] x)
  clean : ∀ i, 0 < i → i < t → ¬ Gate8 (T^[i] x)

lemma GateReturn.drop_pair (q : GateReturn x t) (u : i+2 < t) :
    4*T^[i+2] x ≤ 3*T^[i] x+2 := by
  rw [Nat.add_comm i,Function.iterate_add_apply]
  apply gate_pair
  have g := q.clean (i+2) (by omega) u
  rw [Nat.add_comm i,Function.iterate_add_apply] at g
  exact g

/-- Each extra two inputs contract toward 2. Bound all penultimate
values of a long return together, without a parity-word enumeration. -/
lemma GateReturn.penultimate (q : GateReturn x t) (e : 2*T x=x)
    (u : 3 ≤ i) (v : i < t) : 16*T^[i] x ≤ 9*x+14 := by
  have l := q.large
  have a : ∀ n : ℕ, n+3 < t → 16*T^[n+3] x ≤ 9*x+14 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d
      rcases n with _|(_|n)
      · change 16*T^[3] x ≤ 9*x+14
        have f : 4*T^[3] x ≤ 3*T x+2 := q.drop_pair (i:=1) d
        omega
      · change 16*T^[4] x ≤ 9*x+14
        have f : 4*T^[2] x ≤ 3*x+2 := q.drop_pair (i:=0) (by omega)
        have g : 4*T^[4] x ≤ 3*T^[2] x+2 := q.drop_pair (i:=2) d
        omega
      change 16*T^[n+3+2] x ≤ 9*x+14
      have f := q.drop_pair (i:=n+3) (by omega)
      have g := ih n (by omega) (by omega)
      omega
  have f := a (i-3) (by omega)
  rwa [Nat.sub_add_cancel u] at f

theorem GateReturn.long_fall (q : GateReturn x t) (e : 2*T x=x)
    (u : 4 ≤ t) : 32*T^[t] x ≤ 27*x+58 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.time.ne'
  have f := q.penultimate e (i:=i) (by omega) (by omega)
  have g := step_cases (T^[i] x)
  rw [Function.iterate_succ_apply']
  omega

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

lemma GateReturn.odd (q : GateReturn x t) (u : x%2=1) :
    t=1 ∧ 2*T^[t] x=3*x+1 := by
  have a := q.start
  have f := T_odd (Nat.odd_iff.mpr u)
  have g : Gate8 (T x) := by unfold Gate8 at *;omega
  have b : t=1 := le_antisymm (not_lt.mp fun y => q.clean 1 (by decide) y g) q.time
  exact ⟨b,by rw [b];exact f⟩

lemma GateReturn.even (q : GateReturn x t) (u : x%2=0) :
    3 ≤ t ∧ 26 ≤ x := by
  have a := q.start
  have l := q.large
  have f := even_line u
  have g := step_cases (T x)
  have p := q.stop
  have d := q.time
  unfold Gate8 at a p
  refine ⟨?_,by omega⟩
  by_contra! h
  interval_cases t
  · change T x%9=8 at p
    omega
  change T (T x)%9=8 at p
  omega

lemma GateReturn.three (q : GateReturn x t) (u : x%8=6) :
    t=3 ∧ 8*T^[t] x=9*x+10 := by
  have a := q.start
  have f := even_line (x:=x) (by omega)
  have g := T_odd (n:=T x) (Nat.odd_iff.mpr (by omega))
  have p := T_odd (n:=T (T x)) (Nat.odd_iff.mpr (by omega))
  have b : Gate8 (T (T (T x))) := by unfold Gate8 at *;omega
  have r : t=3 := le_antisymm (not_lt.mp fun v => q.clean 3 (by decide) v b)
    (q.even (by omega)).1
  refine ⟨r,?_⟩
  rw [r]
  change 8*T (T (T x))=9*x+10
  omega

lemma gate_short_fall (u : x%2=0) (v : x%8 ≠ 6) :
    8*T (T (T x)) ≤ 3*x+4 := by
  have f := even_line u
  have g := step_cases (T x)
  have h := step_cases (T (T x))
  omega

theorem GateReturn.fall (q : GateReturn x t) (u : x%2=0) (v : x%8 ≠ 6) :
    32*T^[t] x ≤ 27*x+58 ∧ 16*T^[t] x ≤ 15*x := by
  obtain ⟨a,b⟩ := q.even u
  suffices h : 32*T^[t] x ≤ 27*x+58 from ⟨h,by omega⟩
  rcases eq_or_lt_of_le a with h|h
  · rw [← h]
    change 32*T (T (T x)) ≤ 27*x+58
    have := gate_short_fall u v
    omega
  exact q.long_fall (even_line u) h

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

/-!
## A finite-radius equivalence between starts and marks

Every least exception is 4a-1. The value 9a-1 is reached in
two odd shortcut steps. Conversely every such mark has that
starting point, independently of any boundedness hypothesis.
-/

theorem gate_twice (i : ℕ) : T (T (4*i+3)) = 9*i+8 := by
  have a := T_odd (n:=4*i+3) (Nat.odd_iff.mpr (by omega))
  have b := T_odd (n:=T (4*i+3)) (Nat.odd_iff.mpr (by omega))
  omega

lemma seed_one (i : ℕ) : One (4*i+3) ↔ One (9*i+8) := by
  rw [← gate_twice]
  exact one_after (4*i+3) 2

lemma other_descend (l : 1 < x) (q : x%4 ≠ 3) : T (T x) < x ∨ T x < x := by
  have a := step_cases x
  have b := step_cases (T x)
  omega

theorem finite_mark_test (R : ℕ) :
    (∀ n, 0 < n → n ≤ R → One n) ↔ ∀ i, 4*i+3 ≤ R → One (9*i+8) := by
  refine ⟨fun p i r => (seed_one i).mp (p _ (by omega) r),?_⟩
  intro p n l r
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases q : n=1
    · exact ⟨0,q⟩
    by_cases u : n%4=3
    · have h := (seed_one (n/4)).mpr (p _ (by omega))
      rwa [show 4*(n/4)+3=n by omega] at h
    rcases other_descend (by omega : 1<n) u with e|e
    · exact (one_after n 2).mpr (ih _ e (shortcutIterate_pos l 2) (e.le.trans r))
    exact (one_after n 1).mpr (ih _ e (shortcutIterate_pos l 1) (e.le.trans r))

theorem exact_first_mark (m : ℕ) (l : 0 < m) (q : ¬One m)
    (p : ∀ i, 0 < i → i < m → One i) :
    ∃ a : ℕ, m=4*a+3 ∧ ¬One (9*a+8) ∧ ∀ i < a, One (9*i+8) := by
  have v : m%4=3 := by
    by_contra e
    apply q
    exact (finite_mark_test m).mpr (fun i r => (seed_one i).mp (p _ (by omega) (by omega))) m l le_rfl
  have f : m=4*(m/4)+3 := by omega
  exact ⟨m/4,f,mt (seed_one _).mpr (by rwa [← f]),
    fun i r => (seed_one i).mp (p _ (by omega) (by omega))⟩

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

/-!
## A proof by kernel reduction on independent 64-bit slots

All intermediate values are natural numbers. The high two bits
of each input slot must be zero before every update.
-/

def radix64 : ℕ := 2^64

lemma slot_shift (x y d : ℕ) :
    (x &&& y)/2^d = x/2^d &&& y/2^d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_div_two_pow]

lemma slot_and (lx : x < radix64) (ly : y < radix64) (X Y₀ : ℕ) :
    ((radix64*X+x) &&& (radix64*Y₀+y)) =
    radix64*(X &&& Y₀)+(x &&& y) := by
  rw [← Nat.div_add_mod ((radix64*X+x) &&& (radix64*Y₀+y)) radix64]
  unfold radix64 at *
  rw [slot_shift,Nat.mul_add_div (by positivity),Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt lx,Nat.div_eq_of_lt ly,add_zero,add_zero,Nat.and_mod_two_pow,
    Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lx,Nat.mod_eq_of_lt ly]

lemma slot_top (u : x < radix64) (a : x &&& (3*2^62) = 0) : x < 2^62 := by
  have h := slot_shift x (3*2^62) 62
  rw [a,Nat.zero_div,show (3:ℕ)*2^62/2^62=3 by decide] at h
  have g : x/2^62 < 4 := by unfold radix64 at u;omega
  rw [show (3:ℕ) = 2^2-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt g] at h
  omega

lemma slot_final (u : x < radix64) (a : x &&& (radix64-4) = 0) : x < 4 := by
  have h := slot_shift x (radix64-4) 2
  rw [a,Nat.zero_div,show (radix64-4)/2^2=2^62-1 by decide,Nat.and_two_pow_sub_one_eq_mod] at h
  have g : x/2^2 < 2^62 := by unfold radix64 at u;omega
  rw [Nat.mod_eq_of_lt g] at h
  omega

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

def laneBlanket (n : ℕ) := (radix64^n-1)/(radix64-1)

def laneStart (n a : ℕ) :=
  (9*a+8) * laneBlanket n + 9*((n*radix64^n - radix64*laneBlanket n)/(radix64-1))

def laneLift (u x : ℕ) := x+2*(x &&& ((radix64-1)*(x &&& u)))+(x &&& u)

def laneStep (u x : ℕ) := laneLift u x / 2

def laneRun (u : ℕ) : ℕ → ℕ → Bool
  | 0, x => x &&& ((radix64-4)*u) == 0
  | j+1,x => (x &&& (3*2^62*u) == 0) && laneRun u j (laneStep u x)

def laneTest (n t a : ℕ) := laneRun (laneBlanket n) t (laneStart n a)

lemma lane_low (x : ℕ) : (x &&& 1) = x%2 :=
  Nat.and_two_pow_sub_one_eq_mod x 1

lemma laneLift_low (l : x < radix64) : laneLift 1 x = 2*T x := by
  rw [laneLift,lane_low]
  rcases step_cases x with ⟨e,g⟩|⟨e,g⟩
  · rw [e,mul_zero,Nat.and_zero,g];omega
  rw [e,mul_one,g]
  rw [show (x &&& (radix64-1))=x by
    exact (Nat.and_two_pow_sub_one_eq_mod x 64).trans (Nat.mod_eq_of_lt l)]
  omega

lemma laneLift_even (u x : ℕ) (g : u%2=1) :
    laneLift u x = 2*laneStep u x := by
  have b : (x &&& u)%2=x%2 := by
    rw [← lane_low,Nat.and_assoc,lane_low u,g,lane_low]
  unfold laneStep laneLift
  omega

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

/-!
## A closed form for the packed arithmetic progression

The least significant lane always contains 9a+8. Shift it out
and the starting index increases by one.
-/

theorem blanket_rule (n : ℕ) :
    (radix64-1)*laneBlanket n+1 = radix64^n ∧
    laneBlanket (n+1)=radix64*laneBlanket n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨l,r⟩ := ih
    rw [r]
    constructor
    · rw [pow_succ];unfold radix64 at *;omega
    unfold laneBlanket
    rw [pow_succ,pow_succ]
    unfold laneBlanket radix64 at *
    omega

def stair64 (n : ℕ) := (n*radix64^n-radix64*laneBlanket n)/(radix64-1)

theorem stair_rule (n : ℕ) :
    (radix64-1)*stair64 n + radix64*laneBlanket n = n*radix64^n ∧
    stair64 (n+1)=radix64*(stair64 n + laneBlanket n) := by
  suffices q : ∀ i : ℕ, (radix64-1)*stair64 i + radix64*laneBlanket i = i*radix64^i →
      stair64 (i+1)=radix64*(stair64 i + laneBlanket i) ∧
      (radix64-1)*stair64 (i+1) + radix64*laneBlanket (i+1) = (i+1)*radix64^(i+1) by
    have a : ∀ j : ℕ, (radix64-1)*stair64 j + radix64*laneBlanket j = j*radix64^j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => exact (q j ih).2
    exact ⟨a n,(q n (a n)).1⟩
  intro i e
  have b := (blanket_rule i).1
  have r : (i+1)*radix64^(i+1) = radix64*(i*radix64^i) + radix64*radix64^i := by
    rw [pow_succ];ring
  have z : (i+1)*radix64^(i+1) =
      (radix64-1)*(radix64*(stair64 i + laneBlanket i)) + radix64*laneBlanket (i+1) := by
    rw [r,← e,← b,(blanket_rule i).2];unfold radix64;ring
  rw [show stair64 (i+1) = ((i+1)*radix64^(i+1) - radix64*laneBlanket (i+1))/(radix64-1) by rfl,z]
  unfold radix64;omega

lemma start_rule (n a : ℕ) :
    laneStart (n+1) a = radix64*laneStart n (a+1)+(9*a+8) := by
  unfold laneStart
  change _ + 9*stair64 (n+1) = radix64*(_ + 9*stair64 n) + _
  rw [(blanket_rule n).2,(stair_rule n).2]
  ring

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

lemma scale_lane (d u : ℕ) : d*(radix64*u+1)=radix64*(d*u)+d := by ring

lemma laneLift_split (l : x < radix64) (X u : ℕ) :
    laneLift (radix64*u+1) (radix64*X+x) =
    radix64*laneLift u X + 2*T x := by
  have a : (radix64-1)*(x &&& 1) < radix64 := by
    rw [lane_low]
    unfold radix64;omega
  rw [← laneLift_low l]
  unfold laneLift
  rw [slot_and l (by decide : 1 < radix64),mul_add,
    mul_left_comm (radix64-1) radix64, slot_and l a]
  ring

def upperOk (u X : ℕ) := u%2=1 ∨ (u=0 ∧ X=0)

lemma upperOk.step (p : upperOk u X) : upperOk u (laneStep u X) := by
  rcases p with p|⟨rfl,rfl⟩
  · exact Or.inl p
  exact Or.inr ⟨rfl,by decide⟩

lemma laneStep_split (l : x < radix64) (p : upperOk u X) :
    laneStep (radix64*u+1) (radix64*X+x) =
    radix64*laneStep u X + T x := by
  have r : laneLift u X = 2*laneStep u X := by
    rcases p with p|⟨rfl,rfl⟩
    · exact laneLift_even _ _ p
    decide
  rw [laneStep,laneLift_split l,r,← mul_assoc, mul_comm radix64 2,mul_assoc,← mul_add]
  omega

lemma mask_split (l : x < radix64) (d : h < radix64)
    (w : (radix64*X+x) &&& (h*(radix64*u+1)) = 0) :
    x &&& h = 0 ∧ X &&& (h*u) = 0 := by
  rw [scale_lane,slot_and l d] at w
  unfold radix64 at w
  omega

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

/-- Strip one low lane from a successful packed computation. The
tail is a successful computation in its own right. -/
theorem laneRun_strip (t : ℕ) (l : x < radix64) (p : upperOk u X)
    (w : laneRun (radix64*u+1) t (radix64*X+x) = true) :
    T^[t] x < 4 ∧ laneRun u t X = true := by
  induction t generalizing x X with
  | zero =>
    rw [laneRun,beq_iff_eq] at w
    obtain ⟨a,b⟩ := mask_split l (by decide : radix64-4 < radix64) w
    exact ⟨slot_final l a,by rw [laneRun,beq_iff_eq]; exact b⟩
  | succ t ih =>
    rw [laneRun,Bool.and_eq_true,beq_iff_eq] at w
    obtain ⟨a,b⟩ := mask_split l (by decide : 3*2^62 < radix64) w.1
    have low := slot_top l a
    have c : T x < radix64 := by
      have := step_cases x
      unfold radix64
      omega
    have u1 := w.2
    rw [laneStep_split l p] at u1
    obtain ⟨r,s⟩ := ih c p.step u1
    rw [Function.iterate_succ_apply]
    exact ⟨r,by rw [laneRun,Bool.and_eq_true,beq_iff_eq];exact ⟨b,s⟩⟩

lemma tail_ok (n a : ℕ) : upperOk (laneBlanket n) (laneStart n a) := by
  cases n with
  | zero =>
    refine Or.inr ⟨by decide,?_⟩
    rw [laneStart,show laneBlanket 0 = 0 by decide]
    simp
  | succ n =>
    left
    rw [(blanket_rule n).2]
    unfold radix64;omega

lemma laneTest_step (w : laneTest (n+1) t a = true) (l : 9*a+8 < radix64) :
    T^[t] (9*a+8) < 4 ∧ laneTest n t (a+1) = true := by
  rw [laneTest,(blanket_rule n).2,start_rule] at w
  exact laneRun_strip t l (tail_ok n (a+1)) w

theorem laneTest_sound (w : laneTest n t a = true) (l : 9*(a+n) ≤ radix64)
    (e : i < n) : T^[t] (9*(a+i)+8) < 4 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,q⟩ := laneTest_step w (by omega)
    cases i with
    | zero => exact p
    | succ i =>
      rw [show a+(i+1)=a+1+i by omega]
      exact ih q (by omega) (by omega)

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

/- Eight, seventeen, ... . The argument a is zero-based. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem batches_0 : laneTest 15625 320 0 = true := by decide +kernel
theorem batches_15625 : laneTest 15625 320 15625 = true := by decide +kernel
theorem batches_31250 : laneTest 15625 320 31250 = true := by decide +kernel
theorem batches_46875 : laneTest 15625 320 46875 = true := by decide +kernel

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

/- Eight, seventeen, ... . The argument a is zero-based. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem batches_62500 : laneTest 15625 320 62500 = true := by decide +kernel
theorem batches_78125 : laneTest 15625 320 78125 = true := by decide +kernel
theorem batches_93750 : laneTest 15625 320 93750 = true := by decide +kernel
theorem batches_109375 : laneTest 15625 320 109375 = true := by decide +kernel

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

variable {X Y₀ g c₀ : ℕ}

/- Eight, seventeen, ... . The argument a is zero-based. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem batches_125000 : laneTest 15625 320 125000 = true := by decide +kernel
theorem batches_140625 : laneTest 15625 320 140625 = true := by decide +kernel
theorem batches_156250 : laneTest 15625 320 156250 = true := by decide +kernel
theorem batches_171875 : laneTest 15625 320 171875 = true := by decide +kernel

end CollatzConjecture.Ceiling.ProgressionGate

namespace CollatzConjecture.Ceiling.ProgressionGate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

theorem twelve_batches (j : ℕ) (u : j < 12) : laneTest 15625 320 (15625*j) = true := by
  interval_cases j
  · exact batches_0
  · exact batches_15625
  · exact batches_31250
  · exact batches_46875
  · exact batches_62500
  · exact batches_78125
  · exact batches_93750
  · exact batches_109375
  · exact batches_125000
  · exact batches_140625
  · exact batches_156250
  · exact batches_171875

/-- No trajectory is inferred from a compiled evaluation. Each
literal batch was checked by kernel reduction on natural numbers. -/
theorem first_marks (i : ℕ) (u : i < 187500) : T^[320] (9*i+8) < 4 := by
  have b := twelve_batches (i/15625) (by omega)
  have f := laneTest_sound b (by unfold radix64;omega)
    (show i%15625 < 15625 by omega)
  rwa [Nat.div_add_mod] at f

theorem batch_home (x : ℕ) (l : 0 < x) (q : x ≤ 750002) : One x := by
  refine (finite_mark_test 750002).mpr (fun i r => ?_) x l q
  have h := first_marks i (by omega)
  apply (one_after _ 320).mpr
  by_contra v
  have f : 15 < T^[320] (9*i+8) :=
    avoids_bottom (shortcutIterate_pos (by omega) _) v
  omega

end CollatzConjecture.Ceiling.ProgressionGate
