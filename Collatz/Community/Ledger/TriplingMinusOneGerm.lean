import Collatz.Community.Ledger.TriplingIteratedReceiver
import Mathlib.Tactic

/-! Minus-one germ after a climb and halvings, for the (3;1,3) H22/H24 endpoint.
Ladder induction imported from @kolpakovalexander's landed
`CollatzConjecture.TriplingIteratedReceiver.descend`. -/

namespace CollatzConjecture.TriplingMinusOneGerm

/-- A shortcut-invariant predicate is invariant along every finite shortcut orbit. -/
private theorem iterate_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (k n : ℕ), P n ↔ P (shortcutStep^[k] n) := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (ih (shortcutStep n))

/-- Minus-one germ after a climb and halvings, for the (3;1,3) H22/H24 endpoint.

`d+2` odd shortcut steps carry `2^(d+2)*m-1` to `3^(d+2)*m-1`; `s` halvings reach
`y = 4096*2^(4*r+e)*w-1`; the landed iterated minus-one receiver descends `y` to
`4096*2^e*w-1`; the 38-interval premise pays that endpoint. -/
theorem minus_one_germ {P : ℕ → Prop} {V : ℕ → ℕ} {bl : List (ℕ × ℕ)}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (fees : ∀ n, n % 576 = 568 → V n ≤ TriplingSelectiveValuationRank.weight bl n)
    (interval : ∀ n, 0 < n → 38*n < B → (P n ↔ P 1))
    {d m s w r e : ℕ} (hm : m % 2 = 1) (he : e < 4) (hw : 0 < w)
    (hy : 3^(d+2)*m - 1 = 2^s * (4096*2^(4*r+e)*w - 1))
    (budget : (20+4*r+e)*w < V B) (fit : 38*(4096*2^e*w) ≤ B) :
    P (2^(d+2)*m - 1) ↔ P 1 := by
  have hmpos : 0 < m := by omega
  -- the climb: d+2 odd shortcut steps
  have climb : P (2^(d+2)*m - 1) ↔ P (3^(d+2)*m - 1) := by
    have h := iterate_iff hp (d+2) (2^(d+2)*m - 1)
    rwa [adaptive_odd_shift (d+2) m hmpos] at h
  -- the halvings: s steps down to y
  have halve : P (3^(d+2)*m - 1) ↔ P (4096*2^(4*r+e)*w - 1) := by
    rw [hy]
    have h := iterate_iff hp s (2^s * (4096*2^(4*r+e)*w - 1))
    rwa [shortcutFork_halvings s (4096*2^(4*r+e)*w - 1)] at h
  -- the ladder: r landed minus-one returns, paid by the one budget bound
  have ladder : P (4096*2^(4*r+e)*w - 1) ↔ P (4096*2^e*w - 1) := by
    have hb : (20 + 4*r + e + 2*0)*w < V B := by simpa using budget
    have h := TriplingIteratedReceiver.descend hp below fees r e 0 w hw hb
    simpa using h
  -- the endpoint sits strictly inside the 38-interval
  have one_le : 1 ≤ 2^e := Nat.one_le_pow e 2 (by norm_num)
  have big : 4096 ≤ 4096*2^e*w := by
    have h1 : 4096*1*1 ≤ 4096*2^e*w :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4096) one_le) (by omega : 1 ≤ w)
    simpa using h1
  have key : ∀ Y : ℕ, 4096 ≤ Y → 38*Y ≤ B → (0 < Y - 1 ∧ 38*(Y-1) < B) := by
    intro Y h1 h2; omega
  obtain ⟨hpos, hlt⟩ := key _ big fit
  exact (climb.trans (halve.trans ladder)).trans (interval _ hpos hlt)

end CollatzConjecture.TriplingMinusOneGerm
