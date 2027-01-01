import Collatz.Community.Ledger.OneFamilyTernaryGateReturn

/-! # Twin-gate returns of (2;1,4) at every height `h ≥ 18`

`OneFamilyBoundedRank.Step P k` (the open induction step of the one-family chain) holds on a whole
ternary class `k ≡ k₀(h) (mod 3^(h-2))` for **every** height `h ≥ 18` (`twin_gate_every_height`).
This is one parametric family with an unbounded parameter (note n-84e63ef02e), not a fixed word.

With `r = h - 11`, `B = 10 + 144 k`, gates `c₁ = 10 + 144·32n`, `c₂ = 10 + 144·24n`, and
`A = 2^r w`, `Bp = 3^r w`, `16 A = 6561 n + 20`, `3 Bp = 512 k + 35`:

* `T^(r+22) (9 c₁ - 1) = T^4 B`: word `1011000110000 · 1^r · 010100100`;
* `T^6 c₁ = T^4 c₂`: words `010001`, `0100`;
* `T^(r+20) (9 c₂ - 1) = T^4 (9 B - 1)`: word `1011000 · 1^(r+4) · 000011011`.

Both returns pass through the same `w`: the gate cancels, so the twin condition is linear in the atoms
`2^r w` and `3^r w` (`twin_core`). The only height condition is the gate bound `c₁ < B`, which is
`2187 · 2^r ≤ 128 · 3^r`, i.e. `r ≥ 7`. -/

namespace CollatzConjecture.TwinGateAllHeights

open CollatzConjecture OneFamilyBoundedRank OneFamilyTernaryGateReturn

private theorem iterLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

/-- A run of `j` odd steps: `T^j (2^j a - 1) = 3^j a - 1`. -/
theorem ones_run : ∀ (j a : ℕ), 0 < a → shortcutStep^[j] (2 ^ j * a - 1) = 3 ^ j * a - 1 := by
  intro j
  induction j with
  | zero => intro a _; simp
  | succ j ih =>
    intro a ha
    rw [Function.iterate_succ_apply]
    have hm : 0 < 2 ^ j * a := by positivity
    have h1 : shortcutStep (2 ^ (j + 1) * a - 1) = 2 ^ j * (3 * a) - 1 := by
      rw [← TriplingProfile214.stepN_eq]
      unfold TriplingProfile214.stepN
      have e1 : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by ring
      have e2 : 2 ^ j * (3 * a) = 3 * (2 ^ j * a) := by ring
      rw [e1, e2]
      generalize 2 ^ j * a = m at hm ⊢
      split_ifs <;> omega
    rw [h1, ih (3 * a) (by omega)]
    congr 1
    ring

private theorem w4lo : walk 4 (10, 144) = some (2, 27) := by decide +kernel
private theorem w4hi : walk 4 (89, 1296) = some (152, 2187) := by decide +kernel
private theorem wP1 : walk 13 (6233, 8192) = some (185, 243) := by decide +kernel
private theorem wQ1 : walk 9 (34, 512) = some (2, 27) := by decide +kernel
private theorem wL1 : walk 6 (10, 64) = some (2, 9) := by decide +kernel
private theorem wP2 : walk 7 (89, 128) = some (19, 27) := by decide +kernel
private theorem wQ2 : walk 9 (432, 512) = some (71, 81) := by decide +kernel

private theorem ws {n : ℕ} {a s b u : ℕ} (h : walk n (a, s) = some (b, u)) (t : ℕ) :
    shortcutStep^[n] (a + s * t) = b + u * t :=
  walk_sound n h t

/-- **The twin-gate return, linear form.** All three orbit identities are linear in `A = 2^r w`
and `Bp = 3^r w`; the gates are `j = 32 n` and `j = 24 n`. -/
theorem twin_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (r w A Bp n k : ℕ) (hA : A = 2 ^ r * w) (hB : Bp = 3 ^ r * w) (hw : 0 < w)
    (hn : 16 * A = 6561 * n + 20) (hk : 3 * Bp = 512 * k + 35) (hr : 2187 * A ≤ 128 * Bp) :
    Step P k := by
  intro hq _lab
  have g1 := hq (32 * n) (by omega)
  have g2 := hq (24 * n) (by omega)
  unfold TriplingProfile214.Q at g1 g2 ⊢
  -- `B` side: `T^4 B = 2 + 27 k = T^9 (3 Bp - 1)`
  have eB : shortcutStep^[4] (10 + 144 * k) = 2 + 27 * k := ws w4lo k
  have eQ1 : shortcutStep^[9] (3 * Bp - 1) = 2 + 27 * k := by
    have := ws wQ1 k; rw [show 3 * Bp - 1 = 34 + 512 * k by omega]; exact this
  have eR1 : shortcutStep^[r] (3 * A - 1) = 3 * Bp - 1 := by
    have := ones_run r (3 * w) (by omega)
    rw [show 2 ^ r * (3 * w) = 3 * A by rw [hA]; ring,
        show 3 ^ r * (3 * w) = 3 * Bp by rw [hB]; ring] at this
    exact this
  have eP1 : shortcutStep^[13] (9 * (10 + 144 * (32 * n)) - 1) = 3 * A - 1 := by
    have := ws wP1 ((81 * n - 12) / 16)
    rw [show 9 * (10 + 144 * (32 * n)) - 1 = 6233 + 8192 * ((81 * n - 12) / 16) by omega]
    exact this.trans (by omega)
  -- middle: `T^6 c₁ = T^4 c₂`
  have eL1 : shortcutStep^[6] (10 + 144 * (32 * n)) = 2 + 648 * n := by
    have := ws wL1 (72 * n)
    rw [show 10 + 144 * (32 * n) = 10 + 64 * (72 * n) by ring]
    exact this.trans (by ring)
  have eC2 : shortcutStep^[4] (10 + 144 * (24 * n)) = 2 + 648 * n := by
    exact (ws w4lo (24 * n)).trans (by ring)
  -- `9B - 1` side
  have eP2 : shortcutStep^[7] (9 * (10 + 144 * (24 * n)) - 1) = 16 * A - 1 := by
    have := ws wP2 (243 * n)
    rw [show 9 * (10 + 144 * (24 * n)) - 1 = 89 + 128 * (243 * n) by omega]
    exact this.trans (by omega)
  have eR2 : shortcutStep^[r + 4] (16 * A - 1) = 81 * Bp - 1 := by
    have := ones_run (r + 4) w hw
    rw [show 2 ^ (r + 4) * w = 16 * A by rw [hA]; ring,
        show 3 ^ (r + 4) * w = 81 * Bp by rw [hB]; ring] at this
    exact this
  have eQ2 : shortcutStep^[9] (81 * Bp - 1) = 152 + 2187 * k := by
    have := ws wQ2 (1 + 27 * k)
    rw [show 81 * Bp - 1 = 432 + 512 * (1 + 27 * k) by omega]
    exact this.trans (by ring)
  have eBh : shortcutStep^[4] (9 * (10 + 144 * k) - 1) = 152 + 2187 * k := by
    have := ws w4hi k; rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega]; exact this
  -- chain the labels
  have hB1 : P (10 + 144 * k) ↔ P (9 * (10 + 144 * (32 * n)) - 1) := by
    rw [iterLabel hp 4 (10 + 144 * k), eB, ← eQ1, ← iterLabel hp 9, ← eR1, ← iterLabel hp r,
      ← eP1, ← iterLabel hp 13]
  have hC : P (10 + 144 * (32 * n)) ↔ P (10 + 144 * (24 * n)) := by
    rw [iterLabel hp 6 (10 + 144 * (32 * n)), eL1, ← eC2, ← iterLabel hp 4]
  have hB2 : P (9 * (10 + 144 * (24 * n)) - 1) ↔ P (9 * (10 + 144 * k) - 1) := by
    rw [iterLabel hp 7 (9 * (10 + 144 * (24 * n)) - 1), eP2, iterLabel hp (r + 4), eR2,
      iterLabel hp 9, eQ2, ← eBh, ← iterLabel hp 4]
  exact hB1.trans (g1.symm.trans (hC.trans (g2.trans hB2)))

private theorem gate_floor : ∀ r, 7 ≤ r → 2187 * 2 ^ r ≤ 128 * 3 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r _ ih =>
    rw [pow_succ, pow_succ]
    generalize 2 ^ r = x at ih ⊢
    generalize 3 ^ r = y at ih ⊢
    omega

/-- An inverse mod `m` by Euler: `n * n^(φ m - 1) = n^φ m ≡ 1`. -/
private theorem inv_exists {n m : ℕ} (h : Nat.Coprime n m) (hm : 1 < m) : ∃ x, n * x % m = 1 := by
  refine ⟨n ^ (Nat.totient m - 1), ?_⟩
  have hp : 0 < Nat.totient m := Nat.pos_of_ne_zero (by rw [Ne, Nat.totient_eq_zero]; omega)
  have e : n * n ^ (Nat.totient m - 1) = n ^ Nat.totient m := by
    rw [← pow_succ']; congr 1; omega
  rw [e]
  have := Nat.ModEq.pow_totient h
  unfold Nat.ModEq at this
  rw [this]; exact Nat.mod_eq_of_lt hm

/-- **Every height.** For every `r ≥ 7` (height `h = r + 11 ≥ 18`) there is a class
`k ≡ k₀ (mod 3^(r+9))` on which the one-family induction step holds, for every shortcut-invariant `P`. -/
theorem twin_gate_family (r : ℕ) (hr : 7 ≤ r) :
    ∃ k₀, ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ t, Step P (k₀ + 3 ^ (r + 9) * t) := by
  obtain ⟨m1, hm1⟩ : ∃ m, 2 ^ r * m % 6561 = 1 :=
    inv_exists
      (by rw [show (6561 : ℕ) = 3 ^ 8 by norm_num]; exact Nat.Coprime.pow r 8 (by norm_num))
      (by norm_num)
  obtain ⟨m2, hm2⟩ : ∃ m, 3 ^ r * m % 512 = 1 :=
    inv_exists
      (by rw [show (512 : ℕ) = 2 ^ 9 by norm_num]; exact Nat.Coprime.pow r 9 (by norm_num))
      (by norm_num)
  -- CRT idempotents: `E1 ≡ 1 (6561)`, `E1 ≡ 0 (512)`; `E2 ≡ 0 (6561)`, `E2 ≡ 1 (512)`.
  -- w0 ≡ 4922 · 2^-r (mod 6561) and w0 ≡ 353 · 3^-r (mod 512).
  set w1 := 4922 * 2722816 * m1 + 353 * 636417 * m2 + 3359232 with hw1
  have hA1 : 2 ^ r * w1 % 6561 = 4922 := by
    have e : 2 ^ r * w1 = 4922 * 2722816 * (2 ^ r * m1) + 353 * 636417 * (2 ^ r * m2)
        + 3359232 * 2 ^ r := by rw [hw1]; ring
    rw [e]; generalize 2 ^ r * m1 = U at hm1 ⊢; generalize 2 ^ r * m2 = V
    generalize (2 : ℕ) ^ r = X; omega
  have hB1 : 3 ^ r * w1 % 512 = 353 := by
    have e : 3 ^ r * w1 = 4922 * 2722816 * (3 ^ r * m1) + 353 * 636417 * (3 ^ r * m2)
        + 3359232 * 3 ^ r := by rw [hw1]; ring
    rw [e]; generalize 3 ^ r * m2 = V at hm2 ⊢; generalize 3 ^ r * m1 = U
    generalize (3 : ℕ) ^ r = Y; omega
  refine ⟨(3 * (3 ^ r * w1) - 35) / 512, ?_⟩
  intro P hp t
  have fl := Nat.mul_le_mul_right (w1 + 3359232 * t) (gate_floor r hr)
  apply twin_core hp r (w1 + 3359232 * t) (2 ^ r * (w1 + 3359232 * t)) (3 ^ r * (w1 + 3359232 * t))
    ((16 * (2 ^ r * (w1 + 3359232 * t)) - 20) / 6561) _ rfl rfl (by omega)
  · have e : 2 ^ r * (w1 + 3359232 * t) = 2 ^ r * w1 + 6561 * (512 * (2 ^ r * t)) := by ring
    rw [e]; generalize 2 ^ r * t = Z; generalize 2 ^ r * w1 = U at hA1 ⊢; omega
  · have e : 3 ^ r * (w1 + 3359232 * t) = 3 ^ r * w1 + 512 * (6561 * (3 ^ r * t)) := by ring
    have e2 : 3 ^ (r + 9) * t = 19683 * (3 ^ r * t) := by ring
    rw [e, e2]; generalize 3 ^ r * t = Z; generalize 3 ^ r * w1 = U at hB1 ⊢; omega
  · have e : ∀ x : ℕ, 2187 * (2 ^ r * x) = 2187 * 2 ^ r * x := fun x => by ring
    have e' : ∀ x : ℕ, 128 * (3 ^ r * x) = 128 * 3 ^ r * x := fun x => by ring
    rw [e, e']; exact fl

/-- The same at height `h = r + 11`: for every `h ≥ 18`, `Step P k` on a class mod `3^(h-2)`. -/
theorem twin_gate_every_height (h : ℕ) (hh : 18 ≤ h) :
    ∃ k₀, ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ t, Step P (k₀ + 3 ^ (h - 2) * t) := by
  obtain ⟨k₀, hk⟩ := twin_gate_family (h - 11) (by omega)
  refine ⟨k₀, fun P hp t => ?_⟩
  have e : h - 2 = h - 11 + 9 := by omega
  rw [e]; exact hk P hp t

end CollatzConjecture.TwinGateAllHeights
