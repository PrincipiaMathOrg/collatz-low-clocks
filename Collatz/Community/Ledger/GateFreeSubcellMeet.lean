import Collatz.Community.Ledger.GateFreeOneFamilyMeet

/-!
# Gate-free subcell `k ≡ 20075192 (mod 21233664)` on `B = 10 + 144 k`

On this subcell `B = 2890827658 + 2^22 · 729 t`, and `21233664 · 144 = 2^22 · 729`.
Both arms `B` and `9B - 1` meet after 22 shortcut steps at `1507340 + 1594323 t`
(`1594323 = 3^13`), with odd counts 7 and 5 (`run_subcell`).  Hence (`subcell`), for every
`shortcutStep`-invariant `P`, `P B ↔ P (9B - 1)` on the whole subcell, unconditionally.

Parity words of the arms (22 letters): `HOHHHOHHHHOHOHHHOHOOHH` from `B` and
`OHOOHHHHHHHOHHHHHHHHHO` from `9B - 1`.  The staged endpoint `3014680 + 3188646 t` of
`GateFreeSubcellCore` is `2·(1507340 + 1594323 t)` (`endpoint_subcell`), one halving above the
meeting point; the 20-letter word `OHHHOHHHHOHOHHHOHOOH` there is the `B` word with its first
and last `H` removed.
-/

namespace CollatzConjecture.GateFreeSubcellMeet

open GateFreeOneFamilyMeet (oddc iterate_affine meet_progression)

theorem run_subcell : shortcutStep^[22] 2890827658 = 1507340 ∧
    shortcutStep^[22] 26017448921 = 1507340 ∧
    oddc 22 2890827658 = 7 ∧ oddc 22 26017448921 = 5 := by decide

/-- Gate-free subcell: `Q P (B k)` for `k = 20075192 + 21233664 t`, every invariant `P`. -/
theorem subcell {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (10 + 144*(20075192 + 21233664*t)) ↔ P (9*(10 + 144*(20075192 + 21233664*t)) - 1) := by
  obtain ⟨a1, a2, o1, o2⟩ := run_subcell
  have e : 10 + 144*(20075192 + 21233664*t) = 2890827658 + 2^22*(729*t) := by ring
  rw [e]
  exact meet_progression hp (by norm_num) (by rw [a1, a2]) (by rw [o1, o2]) 729 t

/-- Both arms reach `1507340 + 3^13 t` after 22 steps. -/
theorem meet_subcell (t : ℕ) :
    shortcutStep^[22] (10 + 144*(20075192 + 21233664*t)) = 1507340 + 1594323*t ∧
    shortcutStep^[22] (9*(10 + 144*(20075192 + 21233664*t)) - 1) = 1507340 + 1594323*t := by
  obtain ⟨a1, a2, o1, o2⟩ := run_subcell
  have e2 : 9*(10 + 144*(20075192 + 21233664*t)) - 1 = 26017448921 + 2^22*(6561*t) := by omega
  have e1 : 10 + 144*(20075192 + 21233664*t) = 2890827658 + 2^22*(729*t) := by ring
  rw [e2, e1, iterate_affine, iterate_affine, a1, a2, o1, o2]
  constructor <;> ring

/-- The staged endpoint is one halving above the meeting point. -/
theorem endpoint_subcell (t : ℕ) : 3014680 + 3188646*t = 2*(1507340 + 1594323*t) := by ring

end CollatzConjecture.GateFreeSubcellMeet

#print axioms CollatzConjecture.GateFreeSubcellMeet.subcell
#print axioms CollatzConjecture.GateFreeSubcellMeet.meet_subcell
