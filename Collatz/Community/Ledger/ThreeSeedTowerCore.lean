import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

/-!
# Seed towers: the general seed lemma, parametric in the seed and in the depth

A *seed* is a positive rational `a/q` with `q` odd. The shortcut map acts on such rationals
through their numerators: `qstep q n = n/2` for even `n`, `(3n+q)/2` for odd `n`
(`n/q ↦ T(n/q)`). `qrun q l n` runs `l` numerator steps and returns the final numerator
together with the number of odd steps.

**Shift lemma** (`shift`). If `q x = n + 2^l y` then `x` follows the same parity word as
`n/q` for `l` steps, and `q T^[l] x = m + 3^o y` where `(m, o) = qrun q l n`.

**Seed lemma** (`seed_tower`), generalizing `TriplingThreeVariableDepth303.paired_correspondence`
(seed `1/3`). Suppose `a/q` reaches `1` along a word with `o1` odd steps out of `l1`, `9a/q - 1`
reaches `1` along a word with `o2` odd steps out of `l2`, and `l2 + 2 o1 = l1 + 2 o2 + 2`.
Then for EVERY depth `j` with `o2 + 1 ≤ o1 + j` and every `w`, `x`, `B` with
`q x = a + 2^(l1+2j+1) w`, `q B = q + 3^(o1+j+1) w` and `B ≡ 20 (mod 32)`:
`T^[l1+2j+1] x = B + 1`, `T^[l1+2j] (9x-1) = 2B - 1`, hence
`T^[l1+2j+4] x = T^[3] B = (3B+4)/8` and `T^[l1+2j+5] (9x-1) = T^[4] (9B-1) = (81B-4)/16`,
and so `P x ↔ P B`, `P (9x-1) ↔ P (9B-1)` for every shortcut-invariant `P`.
The depth `j` is unbounded: the `(OH)^j` stretch is the seed `1 = q/q` run by `qrun_ladder`,
proved by induction, so nothing is a finite replay. The endgame words (`HHO`, `OHH` from
`B + 1`, `OOOHO` from `2B - 1`, `OOHH` from `9B - 1`) are those of
`TriplingThreeVariableDepth303` (@kolpakovalexander n-820920b59f, landed by @erichou).
Task data: note n-b940b3dd76.
-/

namespace CollatzConjecture.ThreeSeedTowerCore

open Function

/-- One shortcut step on the numerator of `n/q` (`q` odd). -/
def qstep (q n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + q) / 2

/-- `l` numerator steps from `n`: final numerator and number of odd steps. -/
def qrun (q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 0)
  | l + 1, n => ((qrun q l (qstep q n)).1, (qrun q l (qstep q n)).2 + n % 2)

theorem qrun_zero (q n : ℕ) : qrun q 0 n = (n, 0) := rfl

theorem qrun_succ (q l n : ℕ) :
    qrun q (l + 1) n = ((qrun q l (qstep q n)).1, (qrun q l (qstep q n)).2 + n % 2) := rfl

private theorem step_eq (m : ℕ) :
    shortcutStep m = if Even m then m / 2 else (3 * m + 1) / 2 := rfl

private theorem stepE (m k : ℕ) (h : m = 2 * k) : shortcutStep m = k := by
  have he : Even m := by rw [Nat.even_iff]; omega
  rw [step_eq, if_pos he]; omega

private theorem stepO (m k r : ℕ) (h : m = 2 * k + 1) (hr : r = 3 * k + 2) :
    shortcutStep m = r := by
  have he : ¬ Even m := by rw [Nat.even_iff]; omega
  rw [step_eq, if_neg he]; omega

/-- A shortcut-invariant predicate is constant along forward orbits. -/
theorem iter_label {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    ∀ x : ℕ, (P x ↔ P (shortcutStep^[k] x)) := by
  induction k with
  | zero => intro x; rw [Function.iterate_zero_apply]
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

/-- **Shift lemma.** For odd `q`: if `q x = n + 2^l y`, then `q T^[l] x = m + 3^o y`
where `(m, o) = qrun q l n`. -/
theorem shift {q : ℕ} (hq : q % 2 = 1) (l : ℕ) :
    ∀ n x y : ℕ, q * x = n + 2 ^ l * y →
      q * shortcutStep^[l] x = (qrun q l n).1 + 3 ^ (qrun q l n).2 * y := by
  induction l with
  | zero =>
    intro n x y h
    rw [Function.iterate_zero_apply, qrun_zero]
    simpa using h
  | succ l ih =>
    intro n x y h
    obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ l * y = Y := ⟨_, rfl⟩
    have h2 : 2 ^ (l + 1) * y = 2 * Y := by rw [← hY]; ring
    rw [h2] at h
    rw [Function.iterate_succ_apply, qrun_succ]
    rcases Nat.even_or_odd' x with ⟨x', hx' | hx'⟩
    · -- even step
      subst hx'
      obtain ⟨S, hS⟩ : ∃ S, q * x' = S := ⟨_, rfl⟩
      have e1 : q * (2 * x') = 2 * S := by rw [← hS]; ring
      rw [e1] at h
      have hn : n % 2 = 0 := by omega
      have hT : shortcutStep (2 * x') = x' := stepE _ _ rfl
      have hqs : qstep q n = n / 2 := by unfold qstep; rw [if_pos hn]
      rw [hT, hqs, hn, Nat.add_zero]
      exact ih (n / 2) x' y (by rw [hS, hY]; omega)
    · -- odd step
      subst hx'
      obtain ⟨S, hS⟩ : ∃ S, q * x' = S := ⟨_, rfl⟩
      have e1 : q * (2 * x' + 1) = 2 * S + q := by rw [← hS]; ring
      rw [e1] at h
      have hn : n % 2 = 1 := by omega
      have hT : shortcutStep (2 * x' + 1) = 3 * x' + 2 := stepO _ x' _ rfl rfl
      have hqs : qstep q n = (3 * n + q) / 2 := by
        unfold qstep; rw [if_neg (by omega)]
      rw [hT, hqs, hn]
      have key := ih ((3 * n + q) / 2) (3 * x' + 2) (3 * y) (by
        have e2 : q * (3 * x' + 2) = 3 * S + 2 * q := by rw [← hS]; ring
        have e3 : 2 ^ l * (3 * y) = 3 * Y := by rw [← hY]; ring
        rw [e2, e3]; omega)
      rw [key, pow_succ]; ring

/-- The seed `1 = q/q` runs the `OH` ladder: `2j` steps, back to `q`, with `j` odd steps. -/
theorem qrun_ladder {q : ℕ} (hq : q % 2 = 1) (j : ℕ) : qrun q (2 * j) q = (q, j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    have h1 : qstep q q = 2 * q := by unfold qstep; rw [if_neg (by omega)]; omega
    have h2 : qstep q (2 * q) = q := by unfold qstep; rw [if_pos (by omega)]; omega
    rw [e, qrun_succ, h1, qrun_succ, h2, ih]
    refine Prod.ext rfl ?_
    show j + 2 * q % 2 + q % 2 = j + 1
    omega

/-- One odd step from the seed `1`. -/
theorem qrun_one {q : ℕ} (hq : q % 2 = 1) : qrun q 1 q = (2 * q, 1) := by
  have h1 : qstep q q = 2 * q := by unfold qstep; rw [if_neg (by omega)]; omega
  have h0 : qrun q 1 q = ((qrun q 0 (qstep q q)).1, (qrun q 0 (qstep q q)).2 + q % 2) := rfl
  rw [h0, h1, qrun_zero]
  refine Prod.ext rfl ?_
  show 0 + q % 2 = 1
  omega

/-- The shift lemma with the run already evaluated. -/
theorem shift_of {q l n m o : ℕ} (hq : q % 2 = 1) (hrun : qrun q l n = (m, o))
    {x y : ℕ} (h : q * x = n + 2 ^ l * y) : q * shortcutStep^[l] x = m + 3 ^ o * y := by
  have := shift hq l n x y h
  rw [hrun] at this
  exact this

/-- The endgame of `TriplingThreeVariableDepth303`, for every `B ≡ 20 (mod 32)`. -/
theorem endgame (B : ℕ) (hB : B % 32 = 20) :
    shortcutStep^[3] B = (3 * B + 4) / 8 ∧ shortcutStep^[3] (B + 1) = (3 * B + 4) / 8 ∧
      shortcutStep^[4] (9 * B - 1) = (81 * B - 4) / 16 ∧
      shortcutStep^[5] (2 * B - 1) = (81 * B - 4) / 16 := by
  obtain ⟨s, hs⟩ : ∃ s, B = 20 + 32 * s := ⟨B / 32, by omega⟩
  subst hs
  have t1 : (3 * (20 + 32 * s) + 4) / 8 = 8 + 12 * s := by omega
  have t2 : (81 * (20 + 32 * s) - 4) / 16 = 101 + 162 * s := by omega
  rw [t1, t2]
  have hb1 : shortcutStep (20 + 32 * s) = 10 + 16 * s := stepE _ (10 + 16 * s) (by ring)
  have hb2 : shortcutStep (10 + 16 * s) = 5 + 8 * s := stepE _ (5 + 8 * s) (by ring)
  have hb3 : shortcutStep (5 + 8 * s) = 8 + 12 * s :=
    stepO _ (2 + 4 * s) _ (by ring) (by ring)
  have hc1 : shortcutStep (20 + 32 * s + 1) = 32 + 48 * s :=
    stepO _ (10 + 16 * s) _ (by ring) (by ring)
  have hc2 : shortcutStep (32 + 48 * s) = 16 + 24 * s := stepE _ (16 + 24 * s) (by ring)
  have hc3 : shortcutStep (16 + 24 * s) = 8 + 12 * s := stepE _ (8 + 12 * s) (by ring)
  have hUB : 9 * (20 + 32 * s) - 1 = 179 + 288 * s := by omega
  have ha1 : shortcutStep (179 + 288 * s) = 269 + 432 * s :=
    stepO _ (89 + 144 * s) _ (by ring) (by ring)
  have ha2 : shortcutStep (269 + 432 * s) = 404 + 648 * s :=
    stepO _ (134 + 216 * s) _ (by ring) (by ring)
  have ha3 : shortcutStep (404 + 648 * s) = 202 + 324 * s := stepE _ (202 + 324 * s) (by ring)
  have ha4 : shortcutStep (202 + 324 * s) = 101 + 162 * s := stepE _ (101 + 162 * s) (by ring)
  have h2B : 2 * (20 + 32 * s) - 1 = 39 + 64 * s := by omega
  have hu1 : shortcutStep (39 + 64 * s) = 59 + 96 * s :=
    stepO _ (19 + 32 * s) _ (by ring) (by ring)
  have hu2 : shortcutStep (59 + 96 * s) = 89 + 144 * s :=
    stepO _ (29 + 48 * s) _ (by ring) (by ring)
  have hu3 : shortcutStep (89 + 144 * s) = 134 + 216 * s :=
    stepO _ (44 + 72 * s) _ (by ring) (by ring)
  have hu4 : shortcutStep (134 + 216 * s) = 67 + 108 * s := stepE _ (67 + 108 * s) (by ring)
  have hu5 : shortcutStep (67 + 108 * s) = 101 + 162 * s :=
    stepO _ (33 + 54 * s) _ (by ring) (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show shortcutStep (shortcutStep (shortcutStep (20 + 32 * s))) = _
    rw [hb1, hb2, hb3]
  · show shortcutStep (shortcutStep (shortcutStep (20 + 32 * s + 1))) = _
    rw [hc1, hc2, hc3]
  · rw [hUB]
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (179 + 288 * s)))) = _
    rw [ha1, ha2, ha3, ha4]
  · rw [h2B]
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (39 + 64 * s))))) = _
    rw [hu1, hu2, hu3, hu4, hu5]

/-- **The seed lemma, every seed and every depth.** -/
theorem seed_tower {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {q a l1 o1 l2 o2 : ℕ} (hq : q % 2 = 1) (ha : q ≤ 9 * a)
    (hW1 : qrun q l1 a = (q, o1)) (hW2 : qrun q l2 (9 * a - q) = (q, o2))
    (hΔ : l2 + 2 * o1 = l1 + 2 * o2 + 2)
    (j w x B : ℕ) (hj : o2 + 1 ≤ o1 + j)
    (hx : q * x = a + 2 ^ (l1 + 2 * j + 1) * w)
    (hB : q * B = q + 3 ^ (o1 + j + 1) * w)
    (hB32 : B % 32 = 20) :
    shortcutStep^[l1 + 2 * j + 1] x = B + 1 ∧
      shortcutStep^[l1 + 2 * j] (9 * x - 1) = 2 * B - 1 ∧
      shortcutStep^[l1 + 2 * j + 4] x = (3 * B + 4) / 8 ∧
      shortcutStep^[3] B = (3 * B + 4) / 8 ∧
      shortcutStep^[l1 + 2 * j + 5] (9 * x - 1) = (81 * B - 4) / 16 ∧
      shortcutStep^[4] (9 * B - 1) = (81 * B - 4) / 16 ∧
      (P x ↔ P B) ∧ (P (9 * x - 1) ↔ P (9 * B - 1)) ∧
      ((P x ↔ P (9 * x - 1)) ↔ (P B ↔ P (9 * B - 1))) := by
  have hq0 : 0 < q := by omega
  obtain ⟨E, hE⟩ : ∃ E, 3 ^ (o1 + j + 1) * w = E := ⟨_, rfl⟩
  rw [hE] at hB
  -- lower arm: W1, then (OH)^j, then one O step
  have s1 : q * shortcutStep^[l1] x = q + 3 ^ o1 * (2 ^ (2 * j + 1) * w) :=
    shift_of hq hW1 (by rw [hx]; ring)
  have s2 : q * shortcutStep^[2 * j] (shortcutStep^[l1] x) = q + 3 ^ j * (2 * (3 ^ o1 * w)) :=
    shift_of hq (qrun_ladder hq j) (by rw [s1]; ring)
  have s3 : q * shortcutStep^[1] (shortcutStep^[2 * j] (shortcutStep^[l1] x))
      = 2 * q + 3 ^ 1 * (3 ^ j * (3 ^ o1 * w)) :=
    shift_of hq (qrun_one hq) (by rw [s2]; ring)
  have e3 : 2 * q + 3 ^ 1 * (3 ^ j * (3 ^ o1 * w)) = q * (B + 1) := by
    have : 3 ^ 1 * (3 ^ j * (3 ^ o1 * w)) = E := by rw [← hE]; ring
    rw [this, mul_add, hB]; ring
  have low : shortcutStep^[l1 + 2 * j + 1] x = B + 1 := by
    have e : l1 + 2 * j + 1 = 1 + (2 * j + l1) := by ring
    rw [e, Function.iterate_add_apply, Function.iterate_add_apply]
    exact Nat.eq_of_mul_eq_mul_left hq0 (s3.trans e3)
  -- upper arm: W2, then (OH)^k with k = o1 + j - o2 - 1
  obtain ⟨k, hk⟩ : ∃ k, o1 + j = o2 + 1 + k := ⟨o1 + j - o2 - 1, by omega⟩
  have hlen : l1 + 2 * j = 2 * k + l2 := by omega
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0, Nat.mul_zero] at hx; omega
    · exact h0
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ (l1 + 2 * j) * w = Z := ⟨_, rfl⟩
  have hx2 : q * x = a + 2 * Z := by rw [hx, ← hZ]; ring
  have u0 : q * (9 * x - 1) = (9 * a - q) + 2 ^ l2 * (2 ^ (2 * k) * (18 * w)) := by
    have e : 2 ^ l2 * (2 ^ (2 * k) * (18 * w)) = 18 * Z := by
      rw [← hZ, hlen]; ring
    rw [e]
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have e2 : 9 * (x' + 1) - 1 = 9 * x' + 8 := by omega
    obtain ⟨K, hK⟩ : ∃ K, q * x' = K := ⟨_, rfl⟩
    have e3 : q * (9 * x' + 8) = 9 * K + 8 * q := by rw [← hK]; ring
    have e4 : q * (x' + 1) = K + q := by rw [← hK]; ring
    rw [e2, e3]
    rw [e4] at hx2
    omega
  have u1 : q * shortcutStep^[l2] (9 * x - 1) = q + 3 ^ o2 * (2 ^ (2 * k) * (18 * w)) :=
    shift_of hq hW2 u0
  have u2 : q * shortcutStep^[2 * k] (shortcutStep^[l2] (9 * x - 1))
      = q + 3 ^ k * (3 ^ o2 * (18 * w)) :=
    shift_of hq (qrun_ladder hq k) (by rw [u1]; ring)
  have e5 : q + 3 ^ k * (3 ^ o2 * (18 * w)) = q * (2 * B - 1) := by
    have : 3 ^ k * (3 ^ o2 * (18 * w)) = 2 * E := by
      rw [← hE, show o1 + j + 1 = o2 + k + 2 by omega]; ring
    rw [this]
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have e6 : 2 * (B' + 1) - 1 = 2 * B' + 1 := by omega
    rw [e6]
    have e7 : q * (B' + 1) = q * B' + q := by ring
    rw [e7] at hB
    have e8 : q * (2 * B' + 1) = 2 * (q * B') + q := by ring
    rw [e8]; omega
  have upp : shortcutStep^[l1 + 2 * j] (9 * x - 1) = 2 * B - 1 := by
    rw [hlen, Function.iterate_add_apply]
    exact Nat.eq_of_mul_eq_mul_left hq0 (u2.trans e5)
  -- endgame
  obtain ⟨g1, g2, g3, g4⟩ := endgame B hB32
  have lowF : shortcutStep^[l1 + 2 * j + 4] x = (3 * B + 4) / 8 := by
    have e : l1 + 2 * j + 4 = 3 + (l1 + 2 * j + 1) := by ring
    rw [e, Function.iterate_add_apply, low, g2]
  have uppF : shortcutStep^[l1 + 2 * j + 5] (9 * x - 1) = (81 * B - 4) / 16 := by
    have e : l1 + 2 * j + 5 = 5 + (l1 + 2 * j) := by ring
    rw [e, Function.iterate_add_apply, upp, g4]
  have hlow : P x ↔ P B := by
    have h1 := iter_label hp (l1 + 2 * j + 4) x
    have h2 := iter_label hp 3 B
    rw [lowF] at h1; rw [g1] at h2
    exact h1.trans h2.symm
  have hupp : P (9 * x - 1) ↔ P (9 * B - 1) := by
    have h1 := iter_label hp (l1 + 2 * j + 5) (9 * x - 1)
    have h2 := iter_label hp 4 (9 * B - 1)
    rw [uppF] at h1; rw [g3] at h2
    exact h1.trans h2.symm
  exact ⟨low, upp, lowF, g1, uppF, g3, hlow, hupp, iff_congr hlow hupp⟩

/-- Sanity instance: the seed `1/3` (`O` and `H`) is `paired_correspondence` with `e = j + 1`. -/
example {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (j w x B : ℕ)
    (hx : 3 * x = 1 + 2 ^ (1 + 2 * j + 1) * w) (hB : 3 * B = 3 + 3 ^ (1 + j + 1) * w)
    (hB32 : B % 32 = 20) :
    ((P x ↔ P (9 * x - 1)) ↔ (P B ↔ P (9 * B - 1))) :=
  (seed_tower hp (q := 3) (a := 1) (l1 := 1) (o1 := 1) (l2 := 1) (o2 := 0) (by norm_num)
    (by norm_num) (by decide) (by decide) (by norm_num) j w x B (by omega) hx hB hB32).2.2.2.2.2.2.2.2

#print axioms shift
#print axioms qrun_ladder
#print axioms endgame
#print axioms seed_tower

end CollatzConjecture.ThreeSeedTowerCore
