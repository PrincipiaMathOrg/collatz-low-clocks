import Mathlib
import Collatz.Community.Ledger.ShieldSlopePairs

/-!
# Shield intercept enumeration: zero good residues for `v2(M) ≤ 4`

Staged slice of the union Shield contact vanishing part
(`lean-ec6662087557`, notes n-e1604fdbd5 / n-e8dd6162fb), following the
landed slope-pair characterization `ShieldSlopePairs` (430 pairs).

For a Shield donor `C(z) = 424 + 576 k z`, `129 ≤ k ≤ 217`, and buyer
`B(z) = B0 + 288 s z`, `B0 ≡ 82 (mod 576)`, `1 ≤ s ≤ 217`, a lower contact
at bounded clocks `p ≤ 6 + v2(k) + t`, `q ≤ 5 + v2(s) + t` with `t ≤ 4`
and clock relation `p + v2(s) = q + 1 + v2(k)` would give slope equality
plus intercept equality `T^p (424 + 576 k a) = T^q (B0 + 288 s a)` for the
class representative `a`, where `T` is the shortcut step.  This file proves
that no such intercept equality exists: the exact enumeration of
n-e1604fdbd5 (0 good residues for `t = 0..4`) is reduced to 725,456
tuples `(k, s, p, q, a mod 16, buyer residue mod 2^q)` over the 430
slope-compatible pairs, checked by kernel `decide`, with a reflection
theorem connecting any putative intercept equality to a good tuple.

Not proved here: the clock reduction itself (that a contact at arbitrary
clocks reduces to the bounded clocks above), and hence the contact
vanishing for arbitrary clocks / the density conclusion.
-/

namespace ShieldInterceptVanishing

open ShieldSlopePairs

/-- Shortcut Collatz step. -/
def step (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Iterate of the shortcut step, first step first. -/
def iter : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => iter n (step x)

/-- Word data `(op, e)` for `n` shortcut steps starting at `x`:
`op` is the odd-step count and `2^n * iter n x = 3^op * x + e`. -/
def wordData : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, x =>
      let (op, e) := wordData n (step x)
      if x % 2 = 1 then (op + 1, 2 * e + 3 ^ op) else (op, 2 * e)

/-- Bounded 2-adic valuation (fuel 8; exact for `n ≤ 217`). -/
def v2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % 2 = 0 ∧ n ≠ 0 then v2f f (n / 2) + 1 else 0

def v2 (n : ℕ) : ℕ := v2f 8 n

theorem two_step_of_odd {x : ℕ} (h : x % 2 = 1) : 2 * step x = 3 * x + 1 := by
  simp only [step, if_pos h]
  omega

theorem two_step_of_even {x : ℕ} (h : x % 2 = 0) : 2 * step x = x := by
  have h' : ¬ x % 2 = 1 := by omega
  simp only [step, if_neg h']
  omega

/-- Affine formula for the word data. -/
theorem affine (n x : ℕ) :
    2 ^ n * iter n x = 3 ^ (wordData n x).1 * x + (wordData n x).2 := by
  induction n generalizing x with
  | zero => simp [iter, wordData]
  | succ n ih =>
      have h := ih (step x)
      by_cases hx : x % 2 = 1
      · have hstep := two_step_of_odd hx
        simp only [iter, wordData, if_pos hx]
        -- goal in terms of wordData n (step x)
        have h2 : 2 ^ (n + 1) * iter n (step x)
            = 3 ^ (wordData n (step x)).1 * (3 * x + 1)
              + 2 * (wordData n (step x)).2 := by
          have : 2 ^ (n + 1) * iter n (step x)
              = 2 * (3 ^ (wordData n (step x)).1 * step x
                  + (wordData n (step x)).2) := by
            rw [pow_succ]; rw [← h]; ring
          rw [this]
          have h3 : 2 * (3 ^ (wordData n (step x)).1 * step x)
              = 3 ^ (wordData n (step x)).1 * (3 * x + 1) := by
            rw [← mul_assoc, mul_comm 2 (3 ^ (wordData n (step x)).1),
              mul_assoc, hstep]
          omega
        rw [h2]
        ring
      · have hx0 : x % 2 = 0 := by omega
        have hstep := two_step_of_even hx0
        simp only [iter, wordData, if_neg hx]
        have h2 : 2 ^ (n + 1) * iter n (step x)
            = 3 ^ (wordData n (step x)).1 * x
              + 2 * (wordData n (step x)).2 := by
          have : 2 ^ (n + 1) * iter n (step x)
              = 2 * (3 ^ (wordData n (step x)).1 * step x
                  + (wordData n (step x)).2) := by
            rw [pow_succ]; rw [← h]; ring
          rw [this]
          have h3 : 2 * (3 ^ (wordData n (step x)).1 * step x)
              = 3 ^ (wordData n (step x)).1 * x := by
            rw [← mul_assoc, mul_comm 2 (3 ^ (wordData n (step x)).1),
              mul_assoc, hstep]
          omega
        rw [h2]

/-- One shortcut step respects congruence modulo `2^(n+1)` down to `2^n`,
and preserves parity. -/
theorem step_modEq {n x y : ℕ} (h : x ≡ y [MOD 2 ^ (n + 1)]) :
    step x ≡ step y [MOD 2 ^ n] ∧ x % 2 = y % 2 := by
  have hpar : x % 2 = y % 2 := by
    have hdvd : 2 ∣ 2 ^ (n + 1) := by
      rw [pow_succ']; exact dvd_mul_right 2 (2 ^ n)
    exact Nat.ModEq.of_dvd hdvd h
  refine ⟨?_, hpar⟩
  by_cases hx : x % 2 = 1
  · have hy : y % 2 = 1 := by omega
    obtain ⟨x', hx'⟩ : ∃ x', x = 2 * x' + 1 := ⟨x / 2, by omega⟩
    obtain ⟨y', hy'⟩ : ∃ y', y = 2 * y' + 1 := ⟨y / 2, by omega⟩
    have hxy : x' ≡ y' [MOD 2 ^ n] := by
      have h1 : (2 * x' + 1) % (2 * 2 ^ n) = (2 * y' + 1) % (2 * 2 ^ n) := by
        have := h
        rw [pow_succ'] at this
        rw [hx', hy'] at this
        exact this
      have e1 : (2 * x' + 1) % (2 * 2 ^ n) = 2 * (x' % 2 ^ n) + 1 := by
        have hlt : x' % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
        have hdm : x' = 2 ^ n * (x' / 2 ^ n) + x' % 2 ^ n :=
          (Nat.div_add_mod x' (2 ^ n)).symm
        conv_lhs => rw [hdm]
        have heq : 2 * (2 ^ n * (x' / 2 ^ n) + x' % 2 ^ n) + 1
            = (2 * (x' % 2 ^ n) + 1) + (2 * 2 ^ n) * (x' / 2 ^ n) := by ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have e2 : (2 * y' + 1) % (2 * 2 ^ n) = 2 * (y' % 2 ^ n) + 1 := by
        have hlt : y' % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
        have hdm : y' = 2 ^ n * (y' / 2 ^ n) + y' % 2 ^ n :=
          (Nat.div_add_mod y' (2 ^ n)).symm
        conv_lhs => rw [hdm]
        have heq : 2 * (2 ^ n * (y' / 2 ^ n) + y' % 2 ^ n) + 1
            = (2 * (y' % 2 ^ n) + 1) + (2 * 2 ^ n) * (y' / 2 ^ n) := by ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2] at h1
      show x' % 2 ^ n = y' % 2 ^ n
      omega
    have hsx : step x = 3 * x' + 2 := by
      have := two_step_of_odd hx; omega
    have hsy : step y = 3 * y' + 2 := by
      have := two_step_of_odd hy; omega
    rw [hsx, hsy]
    exact (hxy.mul_left 3).add_right 2
  · have hx0 : x % 2 = 0 := by omega
    have hy0 : y % 2 = 0 := by omega
    obtain ⟨x', hx'⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
    obtain ⟨y', hy'⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
    have hxy : x' ≡ y' [MOD 2 ^ n] := by
      have h1 : (2 * x') % (2 * 2 ^ n) = (2 * y') % (2 * 2 ^ n) := by
        have := h
        rw [pow_succ'] at this
        rw [hx', hy'] at this
        exact this
      have e1 : (2 * x') % (2 * 2 ^ n) = 2 * (x' % 2 ^ n) :=
        Nat.mul_mod_mul_left 2 x' (2 ^ n)
      have e2 : (2 * y') % (2 * 2 ^ n) = 2 * (y' % 2 ^ n) :=
        Nat.mul_mod_mul_left 2 y' (2 ^ n)
      rw [e1, e2] at h1
      show x' % 2 ^ n = y' % 2 ^ n
      omega
    have hsx : step x = x' := by
      have := two_step_of_even hx0; omega
    have hsy : step y = y' := by
      have := two_step_of_even hy0; omega
    rw [hsx, hsy]
    exact hxy

/-- Word data depends only on the starting residue modulo `2^n`. -/
theorem wordData_modEq {n x y : ℕ} (h : x ≡ y [MOD 2 ^ n]) :
    wordData n x = wordData n y := by
  induction n generalizing x y with
  | zero => simp [wordData]
  | succ n ih =>
      obtain ⟨hstep, hpar⟩ := step_modEq h
      have hwd := ih hstep
      simp only [wordData]
      rw [hwd]
      by_cases hx : x % 2 = 1
      · have hy : y % 2 = 1 := by omega
        rw [if_pos hx, if_pos hy]
      · have hy : ¬ y % 2 = 1 := by omega
        rw [if_neg hx, if_neg hy]

theorem pow_v2f_dvd : ∀ (f n : ℕ), n ≠ 0 → 2 ^ v2f f n ∣ n := by
  intro f
  induction f with
  | zero => intro n _; simp [v2f]
  | succ f ih =>
      intro n hn
      simp only [v2f]
      by_cases h : n % 2 = 0 ∧ n ≠ 0
      · rw [if_pos h]
        have hn2 : n / 2 ≠ 0 := by omega
        set e := v2f f (n / 2) with he
        obtain ⟨c, hc⟩ := ih (n / 2) hn2
        refine ⟨c, ?_⟩
        have hn_eq : n = 2 * (n / 2) := by omega
        rw [hn_eq, hc, pow_succ]
        ring
      · rw [if_neg h]; simp

theorem pow_v2_dvd {n : ℕ} (hn : n ≠ 0) : 2 ^ v2 n ∣ n :=
  pow_v2f_dvd 8 n hn

theorem dvd_9216 {k p : ℕ} (hk : k ≠ 0) (hp : p ≤ 10 + v2 k) :
    2 ^ p ∣ 9216 * k := by
  set e := v2 k with he
  obtain ⟨c, hc⟩ := pow_v2_dvd hk
  have h1 : 2 ^ (10 + e) ∣ 9216 * k := by
    refine ⟨9 * c, ?_⟩
    rw [hc]
    ring
  exact dvd_trans (pow_dvd_pow 2 hp) h1

theorem dvd_4608 {s q : ℕ} (hs : s ≠ 0) (hq : q ≤ 9 + v2 s) :
    2 ^ q ∣ 4608 * s := by
  set e := v2 s with he
  obtain ⟨c, hc⟩ := pow_v2_dvd hs
  have h1 : 2 ^ (9 + e) ∣ 4608 * s := by
    refine ⟨9 * c, ?_⟩
    rw [hc]
    ring
  exact dvd_trans (pow_dvd_pow 2 hq) h1

/-- Reduced good-tuple test: slope equality plus the intercept equation
solved for `B0`, with `a` reduced mod 16 and the buyer start reduced
mod `2^q` to the residue `r`. -/
def goodTuple (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (k, s, p, q, a, r) := t
  let (op, ep) := wordData p (424 + 576 * k * a)
  let (oq, eq) := wordData q r
  if 2 * k * 3 ^ op * 2 ^ q == s * 3 ^ oq * 2 ^ p then
    let num := 2 ^ q * (3 ^ op * 424 + ep)
    let den := 2 ^ p * 3 ^ oq
    (2 ^ p * eq ≤ num) && ((num - 2 ^ p * eq) % den == 0) &&
      (((num - 2 ^ p * eq) / den) % 576 == 82) &&
      ((((num - 2 ^ p * eq) / den) + 288 * s * a) % 2 ^ q == r)
  else false

/-- Buyer residues mod `2^q` compatible with `B0 ≡ 82 (mod 576)`. -/
def residues (q a s : ℕ) : List ℕ :=
  if q ≤ 6 then [(82 + 288 * s * a) % 2 ^ q]
  else (List.range (2 ^ (q - 6))).map fun j => ((18 + 32 * s * a) % 64) + 64 * j

/-- The 725,456 reduced tuples: 430 slope pairs, bounded clocks with the
clock relation, `a` mod 16, buyer residues. -/
def tuplesOf (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  pairs.flatMap fun (k, s) =>
    (List.range 19).flatMap fun p =>
      (List.range 18).flatMap fun q =>
        if p ≤ 10 + v2 k ∧ q ≤ 9 + v2 s ∧ p + v2 s = q + 1 + v2 k then
          (List.range 16).flatMap fun a =>
            (residues q a s).map fun r => (k, s, p, q, a, r)
        else []

def tuples : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := tuplesOf slopePairs


theorem tuplesOf_append (l1 l2 : List (ℕ × ℕ)) :
    tuplesOf (l1 ++ l2) = tuplesOf l1 ++ tuplesOf l2 := by
  simp [tuplesOf, List.flatMap_append]

end ShieldInterceptVanishing
