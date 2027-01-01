import Collatz.Community.Ledger.UniformPassagePower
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
# Complete 64-step blocks, and a whole-octave alternative

For Anton Shakov's question n-a9bd8a5d1a (in particular section 3).
Uses the community shortcut map and density/first-landing arguments.

* signed_blocks proves the row inequality from the question for every
  complete prefix with departures above 15 and starting height <= 2^d.
* For the rest, keep EVERY original n in [2^k,2^(k+1)), x=3n+2.
  Censor at 150*(k+3) for the first strict crossing below 2^U.
  Restart there as in the question. Use zero if either clock fails.
* block_limit: for k,U growing and U=o(M), the proportion of the full
  time budget (2^k M) used by complete 64-blocks tends to the density p
  of starts missing 1. No independence or conjectural estimate.
* survey_interval: the signed score divided by that budget lies between
  (7/16)p-o(1) and 62p+o(1).
* explicit_signed_iff: an upper bound tending to zero on ONE unbounded
  sequence suffices. Here k=n^12, U=n^3, M=n^4.

The candidate selection and the Q M normalization are absent.
The signed upper estimate itself remains open for both tests.
-/

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

/-!
## The 64-step signed comparison of Anton Shakov n-a9bd8a5d1a, section 3

All arithmetic is on the actual shortcut. A completed block with
last state at most 15 can be counted if its final input was above 15.
-/

lemma cubic_large (z : 15 < x) :
    (2*T x)^3 ≤ 2^(5*(x%2))*x^3 := by
  rcases Nat.even_or_odd x with e|o
  · have g : 2 * T x = x := by simp only [T,ite_eq_left e];rw [Nat.even_iff] at e;omega
    rw [g,Nat.even_iff.mp e]
    simp
  rw [T_odd o,Nat.odd_iff.mp o]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (16:ℕ)^3)
  calc
    _ = (16 * (3*x+1))^3 := by rw [mul_pow]
    _ ≤ (49*x)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 49^3*x^3 := mul_pow ..
    _ ≤ (16^3 * 2^(5*1))*x^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := mul_assoc ..

lemma cubic_path (t : ℕ) (p : ∀ i < t, 15 < T^[i] x) :
    (2^t*T^[t] x)^3 ≤ 2^(5*shortcutOddCount t x)*x^3 := by
  induction t generalizing x with
  | zero => simp [show shortcutOddCount 0 x = 0 from rfl]
  | succ t ih =>
    have q := ih (x:=T x) (fun i l => by rw [← Function.iterate_succ_apply];exact p _ (by omega))
    have r := cubic_large (x:=x) (p 0 (Nat.succ_pos t))
    rw [shortcutOddCount_succ_mod,Function.iterate_succ_apply T]
    change _ ≤ 2^(5 * (shortcutOddCount t (T x) + x%2)) * x^3
    calc
      _ = 2^3 * (2^t * T^[t] (T x))^3 := by rw [pow_succ' (2:ℕ) t,mul_assoc,mul_pow]
      _ ≤ 2^3 * (2^(5*shortcutOddCount t (T x)) * (T x)^3) := Nat.mul_le_mul_left _ q
      _ = 2^(5 * shortcutOddCount t (T x)) * (2 * T x)^3 := by rw [mul_pow]; ring
      _ ≤ 2^(5 * shortcutOddCount t (T x)) * (2^(5*(x%2)) * x^3) := Nat.mul_le_mul_left _ r
      _ = _ := by rw [Nat.mul_add,pow_add];ring

lemma cubic_bias (v : 0 < x) (l : x ≤ 2^d) (p : ∀ i < t, 15 < T^[i] x) :
    3*t ≤ 5*shortcutOddCount t x + 3*d := by
  have b : 0 < T^[t] x := shortcutIterate_pos v t
  have g : 2^(3*t) ≤ 2^(5*shortcutOddCount t x + 3*d) := by
    rw [Nat.mul_comm 3 t,Nat.mul_comm 3 d,pow_mul,pow_add,pow_mul (2:ℕ) d]
    exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ b) _).trans
      ((cubic_path t p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)))
  exact le_of_not_gt fun q => g.not_gt (Nat.pow_lt_pow_right (by decide) q)

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

noncomputable def clockBias (x t : ℕ) : ℝ := 2*(shortcutOddCount t x:ℝ)-t
noncomputable def blockCost (x : ℕ) := (clockBias x 64)^2-128
noncomputable def blockScore (x m : ℕ) :=
  ∑ j ∈ range m, blockCost (T^[64*j] x)

lemma clockBias_add (x i j : ℕ) :
    clockBias x (i+j) = clockBias x i + clockBias (T^[i] x) j := by
  simp only [clockBias,shortcutOddCount_iterate_add,Nat.cast_add]
  change 2*((shortcutOddCount i x:ℝ)+shortcutOddCount j (T^[i] x))-(i+j:ℝ) = _
  ring

lemma cost_limits (x : ℕ) :
    20*clockBias x 64 - 228 ≤ blockCost x ∧ |blockCost x| ≤ 3968 := by
  have b : |clockBias x 64| ≤ 64 := by
    have e : (shortcutOddCount 64 x:ℝ) ≤ 64 := by exact_mod_cast shortcutOddCount_le 64 x
    unfold clockBias
    rw [abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (shortcutOddCount 64 x)]
  have l := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at l
  unfold blockCost
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (clockBias x 64-10)]
  constructor <;> linarith only [l,sq_nonneg (clockBias x 64)]

lemma block_linear (x m : ℕ) :
    20*clockBias x (64*m) - 228*m ≤ blockScore x m := by
  induction m with
  | zero => simp [blockScore,clockBias,show shortcutOddCount 0 x = 0 from rfl]
  | succ m ih =>
    rw [blockScore,sum_range_succ,← blockScore,Nat.mul_succ,clockBias_add,Nat.cast_succ]
    linarith only [ih,(cost_limits (T^[64*m] x)).1]

theorem signed_blocks (v : 0 < x) (l : x ≤ 2^d)
    (p : ∀ i < 64*m, 15 < T^[i] x) :
    28*(m:ℝ)-24*d ≤ blockScore x m ∧ blockScore x m ≤ 3968*m := by
  constructor
  · have b : (3:ℝ)*(64*m) ≤ 5*shortcutOddCount (64*m) x + 3*d := by
      exact_mod_cast cubic_bias v l p
    have e := block_linear x m
    unfold clockBias at e
    push_cast at e
    linarith only [b,e]
  exact (le_abs_self _).trans (show |blockScore x m| ≤ 3968*m by
    refine (abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (g:=fun _ => (3968:ℝ)) fun _ _ => (cost_limits _).2).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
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

lemma lag_bounds (H L x : ℕ) :
    lag H L x ≤ L ∧ (∀ i < lag H L x, H ≤ T^[i] x) ∧
      (lag H L x < L → endAt H L x < H) := by
  induction L generalizing x with
  | zero => simp [lag]
  | succ L ih =>
    unfold endAt
    rw [lag]
    split
    · rename_i e; simp [e]
    rename_i e
    obtain ⟨a,b,c⟩ := ih (T x)
    refine ⟨by omega,?_,fun u => ?_⟩
    · rintro (_|i) q
      · exact not_lt.mp e
      rw [Function.iterate_succ_apply]
      exact b i (by omega)
    rw [Function.iterate_succ_apply]
    exact c (by omega)

lemma lag_drops (e : endAt H L x < H) :
    DropsBelow H (lag H L x) x (endAt H L x) :=
  ⟨rfl,e,(lag_bounds ..).2.1⟩

lemma lag_none (e : H ≤ endAt H L x) : ∀ i ≤ L, H ≤ T^[i] x := by
  obtain ⟨a,b,c⟩ := lag_bounds H L x
  have g : lag H L x = L := le_antisymm a (not_lt.mp (mt c e.not_gt))
  intro i r
  rcases lt_or_eq_of_le r with v|v
  · exact b i (by omega)
  rw [v,← g]
  exact e

lemma lag_short (v : T^[t] x < H) : lag H L x ≤ t := by
  exact not_lt.mp (fun r => v.not_ge ((lag_bounds H L x).2.1 t r))

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

/-!
## A full octave version with the same B start and two restarts

Keep every n. A missed window of either clock contributes zero blocks.
The first clock is capped at 150*(k+3), the second at M/2.
This removes the candidate selection and changes the normalization.
-/

def launch (k U x : ℕ) := endAt (2^U) (150*(k+3)) x
def waitTime (k M v : ℕ) := lag (k^100+1) (M/2) v
def restartAt (k M v : ℕ) := T^[waitTime k M v] v

def blockLength (k M v : ℕ) :=
  lag 16 (M-waitTime k M v) (restartAt k M v) / 64

def blockNumber (k U M x : ℕ) :=
  let v := launch k U x
  if v < 2^U ∧ restartAt k M v ≤ k^100 then blockLength k M v else 0

noncomputable def armScore (k U M x : ℕ) :=
  blockScore (restartAt k M (launch k U x)) (blockNumber k U M x)

lemma launched (k U : ℕ) (g : 0 < x) : 0 < launch k U x := shortcutIterate_pos g _

lemma armed (k M : ℕ) (g : 0 < v) : 0 < restartAt k M v := shortcutIterate_pos g _

lemma length_bounds (k M v : ℕ) :
    64*blockLength k M v ≤ M-waitTime k M v ∧
    ∀ i < 64*blockLength k M v, 15 < T^[i] (restartAt k M v) := by
  obtain ⟨l,r,_⟩ := lag_bounds 16 (M-waitTime k M v) (restartAt k M v)
  have f : 64*blockLength k M v ≤ lag 16 (M-waitTime k M v) (restartAt k M v) :=
    Nat.mul_div_le .. 
  exact ⟨f.trans l,fun i b => r i (b.trans_le f)⟩

lemma number_le (k U M x : ℕ) : 64*blockNumber k U M x ≤ M := by
  dsimp only [blockNumber]
  split
  · exact (length_bounds ..).1.trans (Nat.sub_le ..)
  simp

lemma arm_price (k U M : ℕ) (g : 0 < x) :
    28*(blockNumber k U M x:ℝ) - 24*U ≤ armScore k U M x ∧
      armScore k U M x ≤ 3968*blockNumber k U M x := by
  let v := launch k U x
  have p := armed k M (launched k U g)
  unfold armScore
  dsimp only [blockNumber]
  split
  · rename_i e
    have d : DropsBelow (k^100+1) (waitTime k M v) v (restartAt k M v) :=
      lag_drops (Nat.lt_succ_of_le e.2)
    exact signed_blocks p (d.record.start.trans e.1.le) (length_bounds ..).2
  simp [blockScore]

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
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

def BottomTime (h C : ℕ) :=
  ∀ y, y < 2^h → One y → ∃ t ≤ C, T^[t] y = 1

lemma finite_bottom (h : ℕ) : ∃ C : ℕ, BottomTime h C := by
  let S := (range (2^h)).filter One
  have p : ∀ y ∈ S, ∃ t, T^[t] y = 1 :=
    fun y v => (one_short y).mp (mem_filter.mp v).2
  choose! t b using p
  refine ⟨S.sup t,fun y l q => ?_⟩
  have v : y ∈ S := mem_filter.mpr ⟨mem_range.mpr l,q⟩
  exact ⟨t y,le_sup v,b y v⟩

noncomputable def missingBit (x : ℕ) : ℝ := if One x then 0 else 1

lemma bit_unit (x : ℕ) : 0 ≤ missingBit x ∧ missingBit x ≤ 1 := by
  unfold missingBit
  split <;> norm_num

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

lemma wait_enough (l : 2^h ≤ k^100) (p : i ≤ M/2) (g : T^[i] v < 2^h) :
    waitTime k M v ≤ i ∧ restartAt k M v ≤ k^100 := by
  have t : T^[i] v < k^100+1 := by omega
  refine ⟨lag_short t,?_⟩
  apply Nat.le_of_lt_succ
  exact lt_of_not_ge fun r => t.not_ge (lag_none r i p)

lemma blocks_finish (a : waitTime k M v ≤ i) (q : T^[i] v = 1) :
    64*blockLength k M v ≤ i := by
  have u : T^[i-waitTime k M v] (restartAt k M v) < 16 := by
    rw [restartAt,← Function.iterate_add_apply,Nat.sub_add_cancel a,q]
    decide
  exact le_trans (Nat.mul_div_le ..) ((lag_short u).trans (Nat.sub_le ..))

lemma blocks_survive (l : 0 < v) (q : ¬One v) :
    M ≤ 64*blockLength k M v + waitTime k M v + 63 := by
  have b : ¬ One (restartAt k M v) := mt (one_after ..).mpr q
  have g : lag 16 (M-waitTime k M v) (restartAt k M v) = M-waitTime k M v := by
    obtain ⟨a,_,e⟩ := lag_bounds 16 (M-waitTime k M v) (restartAt k M v)
    refine le_antisymm a (not_lt.mp fun y => ?_)
    exact (e y).not_ge (avoids_bottom (shortcutIterate_pos (armed k M l) _) (mt (one_after ..).mpr b))
  rw [blockLength,g]
  omega

lemma launched_fate (w : BottomTime h d) (v0 : 0 < v)
    (l : 2^h ≤ k^100) (p : i ≤ M/2) (g : T^[i] v < 2^h) :
    |64*(blockLength k M v:ℝ)-M*missingBit v| ≤ i + (d:ℝ) + 63 := by
  have a := (wait_enough l p g).1
  by_cases q : One v
  · obtain ⟨j,b,t⟩ := w _ g ((one_after v i).mp q)
    rw [← Function.iterate_add_apply] at t
    have e : 64*(blockLength k M v:ℝ) ≤ i+(d:ℝ)+63 := by
      exact_mod_cast (blocks_finish (k:=k) (M:=M) (by omega) t).trans
        (show j+i ≤ i+d+63 by omega)
    rw [missingBit,ite_eq_left q,mul_zero,sub_zero,abs_of_nonneg (by positivity)]
    exact e
  have e : (M:ℝ) ≤ 64*blockLength k M v+(i:ℝ)+63 := by
    exact_mod_cast (blocks_survive (k:=k) (M:=M) v0 q).trans
      (show 64*blockLength k M v + waitTime k M v+63 ≤ 64*blockLength k M v+i+63 by omega)
  have f : 64*(blockLength k M v:ℝ) ≤ M :=
    by exact_mod_cast (length_bounds k M v).1.trans (Nat.sub_le ..)
  rw [missingBit,ite_eq_right q,mul_one,abs_of_nonpos (sub_nonpos.mpr f)]
  linarith only [e,Nat.cast_nonneg (α:=ℝ) d]

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

def armDelay (k U h x : ℕ) :=
  LateThrough U (k+3) x ∨ SlowRestart h x

lemma no_delay (g : ¬ armDelay k U h x) :
    launch k U x < 2^U ∧ ∃ i ≤ 150*U, T^[i] (launch k U x) < 2^h := by
  have v : launch k U x < 2^U := lt_of_not_ge fun f =>
    g (Or.inl (lag_none (H:=2^U) (L:=150*(k+3)) (x:=x) f))
  refine ⟨v,?_⟩
  by_contra! p
  exact g (Or.inr ⟨U,_,_,lag_drops v,p⟩)

lemma arm_progress (w : BottomTime h d) (x0 : 0 < x)
    (l : 2^h ≤ k^100) (p : 150*U ≤ M/2) (g : ¬ armDelay k U h x) :
    |64*(blockNumber k U M x:ℝ)-M*missingBit x| ≤ 150*U + (d:ℝ) + 63 := by
  obtain ⟨a,i,t,q⟩ := no_delay g
  have z := launched_fate w (launched k U x0) l (t.trans p) q
  have f : missingBit x = missingBit (launch k U x) := by
    unfold missingBit launch endAt
    rw [← one_after]
  dsimp only [blockNumber]
  rw [ite_eq_left (And.intro a (wait_enough l (t.trans p) q).2),f]
  exact z.trans (by exact_mod_cast (show i + d + 63 ≤ 150*U + d + 63 by omega))

lemma arm_progress_bound (k U M x : ℕ) :
    |64*(blockNumber k U M x:ℝ)-M*missingBit x| ≤ M := by
  have v : 64*(blockNumber k U M x:ℝ) ≤ M := by exact_mod_cast number_le k U M x
  have u := bit_unit x
  have l := mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) u.1
  have g := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) M) u.2
  rw [abs_le]
  constructor <;> linarith only [v,l,g,Nat.cast_nonneg (α:=ℝ) (blockNumber k U M x)]

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

def inputRow (k : ℕ) := Ico (2^k) (2^(k+1))
noncomputable def exceptionalArms (k U h : ℕ) :=
  (inputRow k).filter fun n => armDelay k U h (3*n+2)

lemma row_size (k : ℕ) : (inputRow k).card = 2^k := by
  rw [inputRow,Nat.card_Ico,pow_succ]
  omega

lemma exceptional_count (k U h : ℕ) :
    (exceptionalArms k U h).card ≤
    (population (LateThrough U (k+3)) (6*2^k)).card +
    (population (SlowRestart h) (6*2^k)).card := by
  refine le_trans ?_ (card_union_le ..)
  apply card_le_card_of_injOn (fun n => 3*n+2)
  · intro n u
    obtain ⟨r,v⟩ := mem_filter.mp u
    have d := (mem_Ico.mp r).2
    rw [pow_succ] at d
    have g : 3*n+2 ∈ Icc 1 (6*2^k) := mem_Icc.mpr ⟨by omega,by omega⟩
    exact mem_union.mpr (v.imp (fun a => mem_filter.mpr ⟨g,a⟩) (fun a => mem_filter.mpr ⟨g,a⟩))
  intro x _ y _ e
  dsimp at e
  omega

theorem exceptional_power :
    ∃ B : ℝ, 0 < B ∧ ∀ k U h : ℕ, h ≤ U →
      ((exceptionalArms k U h).card:ℝ) ≤ B/2^(5*(h/350))*2^k := by
  obtain ⟨A,t,g⟩ := late_power
  obtain ⟨B,r,f⟩ := simultaneous_restart
  refine ⟨6*(A+B),by positivity,fun k U h q => ?_⟩
  have v : 6*2^k < (2:ℕ)^(k+3) := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (by decide : 6 < 2^3) (by positivity : 0 < 2^k)).trans_eq
      (mul_comm ..)
  have z := g U (k+3) _ v
  have a : ((population (LateThrough U (k+3)) (6*2^k)).card:ℝ)*2^(5*(h/350)) ≤ A*(↑(6*2^k:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (show 5*(h/350) ≤ 5*(U/350) by omega)) (by positivity)).trans z
  have b := f h (6*2^k)
  have c := Nat.cast_le (α:=ℝ) |>.mpr (exceptional_count k U h)
  rw [Nat.cast_add] at c
  push_cast at a b
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [a,b,mul_le_mul_of_nonneg_right c (show (0:ℝ) ≤ 2^(5*(h/350)) by positivity)]

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

noncomputable def rowMiss (k : ℕ) :=
  (∑ n ∈ inputRow k, missingBit (3*n+2))/(2:ℝ)^k

lemma complement_stable : Stable (fun x => ¬ One x) :=
  fun x => not_congr (one_stable x)

lemma bit_bias (c : ℝ) (x : ℕ) : centered (fun x => ¬ One x) c x = missingBit x - c := by
  by_cases q : One x <;> simp only [centered,missingBit,q] <;> simp

lemma row_bias (c : ℝ) (k : ℕ) :
    (rowMiss k - c)*2^k = line (fun x => ¬One x) c 3 2 (2^(k+1)) -
      line (fun x => ¬One x) c 3 2 (2^k) := by
  rw [rowMiss,sub_mul,div_mul_cancel₀ _ (by positivity)]
  have r : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [line,line,← sum_Ico_eq_sub _ r]
  simp_rw [bit_bias]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← inputRow,row_size,Nat.cast_pow,Nat.cast_ofNat,mul_comm c]

lemma row_miss_limit (p : HasDensity (fun x => ¬One x) c) :
    Tendsto rowMiss atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  obtain ⟨A,t⟩ := line_eventually complement_stable.short p (by decide : 0 < 3)
    (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop A] with k v
  have g : A ≤ 2^k := v.trans Nat.lt_two_pow_self.le
  have e := t _ g 2 (by decide)
  have f := t _ (g.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))) 2 (by decide)
  push_cast at e f
  rw [pow_succ (2:ℝ) k] at f
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2^k by positivity)
  rw [← abs_of_pos (show (0:ℝ)<2^k by positivity),← abs_mul,row_bias,abs_of_pos (show (0:ℝ)<2^k by positivity)]
  refine (abs_sub ..).trans_lt ?_
  linarith only [e,f,show (0:ℝ) < ε*2^k by positivity]

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {κ σ τ : ℕ → ℕ} {ε : ℝ}

structure SurveyScales (κ σ τ : ℕ → ℕ) : Prop where
  input : Tendsto κ atTop atTop
  upper : Tendsto σ atTop atTop
  longer : ∀ A : ℕ, ∀ᶠ n in atTop, A*(σ n+1) ≤ τ n

lemma SurveyScales.time (p : SurveyScales κ σ τ) :
    ∀ᶠ n in atTop, 0 < τ n ∧ 150*σ n ≤ τ n / 2 := by
  filter_upwards [p.longer 300] with n v
  constructor <;> omega

lemma SurveyScales.low (p : SurveyScales κ σ τ) (h : ℕ) :
    ∀ᶠ n in atTop, h ≤ σ n ∧ 2^h ≤ (κ n)^100 := by
  filter_upwards [p.input.eventually (eventually_ge_atTop (2^h)),
    p.upper.eventually (eventually_ge_atTop h)] with n a b
  exact ⟨b,a.trans (Nat.le_self_pow (by decide) _)⟩

lemma SurveyScales.ratio (p : SurveyScales κ σ τ) (d : ℕ) (u : 0 < ε) :
    ∀ᶠ n in atTop, (150*(σ n:ℝ)+d+63)/(τ n:ℝ) ≤ ε := by
  obtain ⟨A,t⟩ := exists_nat_gt ((150+(d:ℝ)+63)/ε)
  have f := (div_lt_iff₀ u).mp t
  filter_upwards [p.longer A,p.time] with n a b
  have g : (A:ℝ)*(σ n+1) ≤ τ n := by exact_mod_cast a
  have l := b.1
  rw [div_le_iff₀ (by positivity)]
  have z := mul_le_mul_of_nonneg_right f.le (show (0:ℝ) ≤ σ n+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left g u.le,z,show (0:ℝ) ≤ (d:ℝ)*σ n by positivity,
    Nat.cast_nonneg (α:=ℝ) (σ n)]

lemma survey_twelfth : SurveyScales (fun n => n^12) (fun n => n^3) (fun n => n^4) := by
  refine ⟨tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide) n) tendsto_id,
    tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide) n) tendsto_id,fun A => ?_⟩
  filter_upwards [eventually_ge_atTop (2*A+1)] with n v
  have g : 1 ≤ n^3 := Nat.one_le_pow 3 _ (by omega)
  calc
    _ ≤ A*(2*n^3) := Nat.mul_le_mul_left _ (by omega)
    _ = n^3*(2*A) := by ring
    _ ≤ n^3*n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ n 3).symm

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

noncomputable def blockUse (k U M : ℕ) :=
  (∑ n ∈ inputRow k, 64*(blockNumber k U M (3*n+2):ℝ))/(2^k*M)

noncomputable def signedSurvey (k U M : ℕ) :=
  (∑ n ∈ inputRow k, armScore k U M (3*n+2))/(2^k*M)

lemma survey_error (w : BottomTime h d) (l : 2^h ≤ k^100) (p : 150*U ≤ M/2) :
    |(∑ n ∈ inputRow k, 64*(blockNumber k U M (3*n+2):ℝ)) -
        (∑ n ∈ inputRow k, missingBit (3*n+2))*M| ≤
      (2:ℝ)^k*(150*U+(d:ℝ)+63) + (exceptionalArms k U h).card*M := by
  rw [mul_comm _ (M:ℝ),mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let V : ℝ := 150*U+(d:ℝ)+63
  have b : 0 ≤ V := by unfold V;positivity
  refine (sum_le_sum (g:=fun n => V + if armDelay k U h (3*n+2) then (M:ℝ) else 0)
    (fun n _ => ?_)).trans_eq ?_
  · split
    · exact (arm_progress_bound ..).trans (le_add_of_nonneg_left b)
    rename_i g
    rw [add_zero]
    exact arm_progress w (by omega) l p g
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,row_size,nsmul_eq_mul,nsmul_eq_mul]
  simp only [Nat.cast_pow,Nat.cast_ofNat,exceptionalArms,V]

lemma survey_comparison (w : BottomTime h d) (l : 2^h ≤ k^100) (p : 150*U ≤ M/2)
    (q : 0 < M) (e : ((exceptionalArms k U h).card:ℝ) ≤ B*2^k) :
    |blockUse k U M - rowMiss k| ≤ (150*(U:ℝ)+d+63)/M+B := by
  have b := survey_error w l p
  have t : (0:ℝ) < M := by positivity
  rw [blockUse,rowMiss,← mul_div_mul_right _ ((2:ℝ)^k) t.ne',← sub_div,abs_div,
    abs_of_pos (show (0:ℝ)<2^k*M by positivity),div_le_iff₀ (by positivity)]
  have g : ((150*(U:ℝ)+d+63)/M+B)*(2^k*M) =
      2^k*(150*(U:ℝ)+d+63) + B*2^k*M := by field_simp
  rw [g]
  exact b.trans (add_le_add_right (mul_le_mul_of_nonneg_right e t.le) _)

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {κ σ τ : ℕ → ℕ} {ε : ℝ}

lemma discard_small (u : 0 < ε) :
    ∃ h : ℕ, ∀ k U : ℕ, h ≤ U → ((exceptionalArms k U h).card:ℝ) ≤ ε*2^k := by
  obtain ⟨B,_,g⟩ := exceptional_power
  obtain ⟨m,v⟩ := pow_unbounded_of_one_lt (B/ε) (by norm_num : (1:ℝ) < 2)
  have f : (2:ℝ)^m ≤ 2^(5*(350*m/350)) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨350*m,fun k U q => (g k U _ q).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ u).mp (v.le.trans f)

/-- Unconditional. The fraction of the full M-window covered by complete
blocks converges to the density missing 1, along every allowed scale. -/
theorem block_limit (p : HasDensity (fun x => ¬One x) c) (q : SurveyScales κ σ τ) :
    Tendsto (fun n => blockUse (κ n) (σ n) (τ n)) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have e : 0 < ε/4 := by positivity
  obtain ⟨h,f⟩ := discard_small e
  obtain ⟨d,w⟩ := finite_bottom h
  filter_upwards [q.low h,q.time,q.ratio d e,Metric.tendsto_nhds.mp
    ((row_miss_limit p).comp q.input) _ e] with n a b v r
  have z := survey_comparison w a.2 b.2 b.1 (f (κ n) (σ n) a.1)
  simp only [Function.comp_apply,Real.dist_eq] at r ⊢
  exact (abs_sub_le _ (rowMiss (κ n)) _).trans_lt (by linarith only [v,r,z,u])

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {κ σ τ : ℕ → ℕ} {ε : ℝ}

lemma lower_arm (k U M n : ℕ) :
    7/16*(64*(blockNumber k U M (3*n+2):ℝ))-24*U ≤ armScore k U M (3*n+2) := by
  linarith only [(arm_price k U M (show 0 < 3*n+2 by omega)).1]

lemma upper_arm (k U M n : ℕ) :
    armScore k U M (3*n+2) ≤ 62*(64*(blockNumber k U M (3*n+2):ℝ)) := by
  linarith only [(arm_price k U M (show 0 < 3*n+2 by omega)).2]

theorem signed_bands (k U M : ℕ) :
    7/16*blockUse k U M-24*U/M ≤ signedSurvey k U M ∧
      signedSurvey k U M ≤ 62*blockUse k U M := by
  have v := sum_le_sum (s:=inputRow k) (fun n _ => lower_arm k U M n)
  have f := sum_le_sum (s:=inputRow k) (fun n _ => upper_arm k U M n)
  rw [sum_sub_distrib,sum_const,row_size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum] at v
  rw [← mul_sum] at f
  unfold signedSurvey blockUse
  constructor
  · rw [← mul_div_assoc,← mul_div_mul_left _ (M:ℝ) (show (2:ℝ)^k ≠ 0 by positivity),← sub_div]
    exact div_le_div_of_nonneg_right v (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right f (by positivity)

lemma signed_toll (q : SurveyScales κ σ τ) :
    Tendsto (fun n => 24*(σ n:ℝ)/τ n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  filter_upwards [q.ratio 0 (half_pos u)] with n t
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (σ n)]) (by positivity)).trans_lt
    (t.trans_lt (half_lt_self u))

end CollatzConjecture.Ceiling.WholeOctaveBlocks

namespace CollatzConjecture.Ceiling.WholeOctaveBlocks
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {κ σ τ : ℕ → ℕ} {ε : ℝ}

/-- Both bounds are unconditional. They measure all original rows in the
octave using the B restart, without testing their relation to the A arm. -/
theorem survey_interval (p : HasDensity (fun x => ¬One x) c) (q : SurveyScales κ σ τ)
    (u : 0 < ε) :
    ∀ᶠ n in atTop, 7/16*c-ε ≤ signedSurvey (κ n) (σ n) (τ n) ∧
        signedSurvey (κ n) (σ n) (τ n) ≤ 62*c+ε := by
  have v := block_limit p q
  have f := (v.const_mul (7/16)).sub (signed_toll q)
  rw [sub_zero] at f
  filter_upwards [(tendsto_order.mp f).1 _ (sub_lt_self _ u),
    (tendsto_order.mp (v.const_mul 62)).2 _ (lt_add_of_pos_right _ u)] with n a b
  exact ⟨a.le.trans (signed_bands ..).1,(signed_bands ..).2.trans b.le⟩

def SmallOnSequence (κ σ τ : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, signedSurvey (κ n) (σ n) (τ n) ≤ ε

theorem signed_iff (q : SurveyScales κ σ τ) :
    SmallOnSequence κ σ τ ↔ ∀ x : ℕ, 0 < x → ∃ i : ℕ, collatzStep^[i] x = 1 := by
  obtain ⟨c,p⟩ := complement_stable.short.density
  have z : c = 0 ↔ ∀ x : ℕ, 0 < x → One x := by
    simpa only [not_not] using complement_stable.zero_iff p
  refine ⟨fun a => z.mp ?_,fun a ε e => ?_⟩
  · have u := p.1
    by_contra v
    have l : 0 < c := lt_of_le_of_ne u (Ne.symm v)
    have r : 0 < c/8 := by positivity
    obtain ⟨n,b,g⟩ := ((a _ r).and_eventually (survey_interval p q r)).exists
    linarith only [b,g.1,l]
  have r := z.mpr a
  refine Eventually.frequently ?_
  filter_upwards [survey_interval p q e] with n b
  simpa only [r,mul_zero,zero_add] using b.2

theorem explicit_signed_iff :
    SmallOnSequence (fun n => n^12) (fun n => n^3) (fun n => n^4) ↔
      ∀ x : ℕ, 0 < x → ∃ i : ℕ, collatzStep^[i] x = 1 :=
  signed_iff survey_twelfth

end CollatzConjecture.Ceiling.WholeOctaveBlocks
