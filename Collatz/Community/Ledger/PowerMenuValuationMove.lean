import Mathlib

/-!
# The valuation move for PowerMenu

For `N ≥ 1`, the move `w_N = (q = N - 1, b = 3^N - 2^N)` is exact on
inputs `u ≡ -1 [MOD 2^N]`: its target is `2^N * T^N(u)` where
`T^N(u) = 3^N * ((u + 1) / 2^N) - 1`, so every shortcut-invariant
label `P` satisfies `P u ↔ P (w_N.target u)` there. It is legal in
the band `Q - m + 1 ≤ N ≤ Q`, and adjoining it to a menu reduces
`Covers` to inputs with `¬ 2^N ∣ u + 1`. Source: note `n-2b886d409c`
item (1).

Runner note: the part specified namespace `CollatzConjecture.PowerMenu`
importing `Collatz.Ledger.PowerMenuEnd`. That import chain, and the
narrower `Collatz.Ledger.PowerMenuBill`, both timed out on the
build-server runner after 900 s replaying ~25k modules (checks
850938225b064b8f9e71bd3c7bf317f1, 0e115ab773f44a9a9d8b697ddeda3232,
ae1b3c051f6c43f39a46a3559e5ee1f5; no errors in this file). This file is
therefore standalone over Mathlib and restates `shortcutStep`, `Inv`,
`Move`, `Legal` and `Covers` with exactly their landed definitions
(`PowerMenuJump`, `PowerMenuBill`, `PowerPairTransfer`), so porting
into `CollatzConjecture.PowerMenu` is mechanical once the import
chain builds within the runner limit. The unused `Eligible` hypothesis
from (e) is dropped.
-/

namespace CollatzConjecture.PowerMenuValuationMove

/-- Shortcut Collatz step, as landed. -/
def shortcutStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Label invariance under the shortcut step, as landed (`Inv`). -/
abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

/-- A PowerMenu move, as landed in `PowerMenuJump`. -/
structure Move where
  q : ℕ
  b : ℕ
  odd : b % 2 = 1
  unit : b % 3 ≠ 0
deriving DecidableEq

/-- Legality in the band, as landed in `PowerMenuJump`. -/
def Legal (Q m : ℕ) (w : Move) :=
  Q ≤ w.q + m ∧ w.q ≤ Q + m ∧ w.b ≤ 3 ^ Q

/-- Move target, as landed in `PowerMenuJump`. -/
def Move.target (w : Move) (u : ℕ) := 3 ^ (w.q + 1) * u + w.b

/-- Menu coverage, as landed in `PowerMenuBill`. -/
def Covers (P : ℕ → Prop) (U : ℕ) (S : Finset Move) :=
  ∀ u, U ≤ u → u % 2 = 1 → u % 3 ≠ 0 → ∃ w ∈ S, (P u ↔ P (w.target u))


variable {P : ℕ → Prop} {Q m N U u : ℕ} {S : Finset Move}

/-- (a) The valuation move `w_N = (N - 1, 3^N - 2^N)`. -/
def valuationMove (N : ℕ) (h : 1 ≤ N) : Move where
  q := N - 1
  b := 3 ^ N - 2 ^ N
  odd := by
    have h3 : 3 ^ N % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have h2 : 2 ^ N % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : N ≠ 0))
    have hle : 2 ^ N ≤ 3 ^ N :=
      Nat.pow_le_pow_left (by norm_num) N
    omega
  unit := by
    have h3 : 3 ^ N % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega : N ≠ 0))
    have h2 : 2 ^ N % 3 = 1 ∨ 2 ^ N % 3 = 2 := by
      have hlt : 2 ^ N % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hne : 2 ^ N % 3 ≠ 0 := by
        intro hz
        have hdvd : 3 ∣ 2 ^ N := Nat.dvd_of_mod_eq_zero hz
        have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) hdvd)
        norm_num at this
      omega
    have hle : 2 ^ N ≤ 3 ^ N :=
      Nat.pow_le_pow_left (by norm_num) N
    omega

/-- (b) Target formula on `u ≡ -1 [MOD 2^N]`. -/
theorem valuationMove_target (h : 1 ≤ N) (hu : 2 ^ N ∣ u + 1) :
    (valuationMove N h).target u =
      2 ^ N * (3 ^ N * ((u + 1) / 2 ^ N) - 1) := by
  obtain ⟨k, hk⟩ := hu
  have hdiv : (u + 1) / 2 ^ N = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k (by positivity)
  rw [hdiv]
  unfold Move.target valuationMove
  simp only [Nat.sub_add_cancel h]
  have hle : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by norm_num) N
  have hk1 : 1 ≤ k := by
    by_contra hc
    push_neg at hc
    interval_cases k
    simp at hk
  have h3k : 1 ≤ 3 ^ N * k := Nat.mul_pos (by positivity) hk1
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub hle, Nat.cast_sub h3k]
  have hk' : (u : ℤ) + 1 = 2 ^ N * k := by exact_mod_cast hk
  linear_combination (3 ^ N : ℤ) * hk'

/-- Halving invariance, from `Inv` directly. -/
theorem halves_of_inv (inv : Inv P) (x : ℕ) : P (2 * x) ↔ P x := by
  have h := inv (2 * x)
  have he : Even (2 * x) := ⟨x, by ring⟩
  rwa [shortcutStep, if_pos he, show 2 * x / 2 = x by omega] at h

/-- Auxiliary label transport: `N` odd shortcut steps send
`2^N * k - 1` to `3^N * k - 1` at the level of invariant labels. -/
theorem label_pow_two_mul_sub_one (inv : Inv P) :
    ∀ (N k : ℕ), 1 ≤ k → (P (2 ^ N * k - 1) ↔ P (3 ^ N * k - 1)) := by
  intro N k
  induction N generalizing k with
  | zero => intro _; simp
  | succ N ih =>
    intro hk
    have hpow : (0 : ℕ) < 2 ^ N := by positivity
    have he : 2 ^ (N + 1) * k = 2 * (2 ^ N * k) := by ring
    have hprod : 1 ≤ 2 ^ N * k := Nat.mul_pos hpow hk
    have hge : 2 ≤ 2 ^ (N + 1) * k := by omega
    have h3 : 2 ^ N * (3 * k) = 3 * (2 ^ N * k) := by ring
    have hodd : ¬ Even (2 ^ (N + 1) * k - 1) := by
      rintro ⟨t, ht⟩
      omega
    have hstep : shortcutStep (2 ^ (N + 1) * k - 1) = 2 ^ N * (3 * k) - 1 := by
      rw [shortcutStep, if_neg hodd]
      omega
    calc P (2 ^ (N + 1) * k - 1)
        ↔ P (shortcutStep (2 ^ (N + 1) * k - 1)) := inv _
      _ = P (2 ^ N * (3 * k) - 1) := by rw [hstep]
      _ ↔ P (3 ^ N * (3 * k) - 1) := ih (3 * k) (by omega)
      _ = P (3 ^ (N + 1) * k - 1) := by
          congr 2
          ring

/-- (c) The valuation move preserves every invariant label on
`u ≡ -1 [MOD 2^N]`. -/
theorem valuationMove_label (inv : Inv P) (h : 1 ≤ N)
    (hu : 2 ^ N ∣ u + 1) :
    P u ↔ P ((valuationMove N h).target u) := by
  obtain ⟨k, hk⟩ := hu
  have hk1 : 1 ≤ k := by
    by_contra hc
    push_neg at hc
    interval_cases k
    simp at hk
  have hu_eq : u = 2 ^ N * k - 1 := by omega
  have htarget : (valuationMove N h).target u = 2 ^ N * (3 ^ N * k - 1) := by
    rw [valuationMove_target h ⟨k, hk⟩]
    have hdiv : (u + 1) / 2 ^ N = k := by
      rw [hk]
      exact Nat.mul_div_cancel_left k (by positivity)
    rw [hdiv]
  rw [htarget, hu_eq]
  have hhalves_gen : ∀ (N x : ℕ), P (2 ^ N * x) ↔ P x := by
    intro N
    induction N with
    | zero => intro x; simp
    | succ N ih =>
      intro x
      have e : 2 ^ (N + 1) * x = 2 * (2 ^ N * x) := by ring
      rw [e, halves_of_inv inv]
      exact ih x
  have hhalves : P (2 ^ N * (3 ^ N * k - 1)) ↔ P (3 ^ N * k - 1) :=
    hhalves_gen N _
  exact (label_pow_two_mul_sub_one inv N k hk1).trans hhalves.symm

/-- (d) Legality in the band `Q - m + 1 ≤ N ≤ Q`, stated as
`Q ≤ N - 1 + m` and `N ≤ Q`. -/
theorem valuationMove_legal (h : 1 ≤ N) (h1 : Q ≤ N - 1 + m)
    (h2 : N ≤ Q) :
    Legal Q m (valuationMove N h) := by
  refine ⟨?_, ?_, ?_⟩
  · show Q ≤ N - 1 + m
    exact h1
  · show N - 1 ≤ Q + m
    omega
  · show 3 ^ N - 2 ^ N ≤ 3 ^ Q
    exact (Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by norm_num) h2)

/-- (e) Adjoining the valuation move reduces `Covers` to inputs with
`¬ 2^N ∣ u + 1`: those are covered by the old menu by hypothesis, and
the remaining inputs are covered by `valuationMove N h` itself. -/
theorem valuationMove_covers (inv : Inv P) (h : 1 ≤ N)
    (hyp : ∀ u, U ≤ u → u % 2 = 1 → u % 3 ≠ 0 → ¬ 2 ^ N ∣ u + 1 →
      ∃ w ∈ S, P u ↔ P (w.target u)) :
    Covers P U (insert (valuationMove N h) S) := by
  intro u hU hodd hunit
  by_cases hdvd : 2 ^ N ∣ u + 1
  · exact ⟨valuationMove N h, Finset.mem_insert_self _ _,
      valuationMove_label inv h hdvd⟩
  · obtain ⟨w, hw, hlabel⟩ := hyp u hU hodd hunit hdvd
    exact ⟨w, Finset.mem_insert_of_mem hw, hlabel⟩

end CollatzConjecture.PowerMenuValuationMove
