import Mathlib

namespace CollatzConjecture.Period1FlagCheck

/-- Abstract core for lean-e2ac05ca747a (period-1 Flag check).
(1) Period-1 accounts: value `c + s * res`, target `a`, modulus `m`,
period condition `1 ∣ m / Nat.gcd m s` automatic, so accounts iff
`0 < m ∧ (c + s * res) % m = a`.
(2) Period-1 check over abstract rows `(form, period)`: passes iff
some row has the given form and period `1` (Avoids at period 1,
target 0 is always false; value `% 1 = 0` automatic).
(3) Exempt feasible-in-residue: `(∃ res, ¬ c + s * res ≡ 2098
[MOD Nat.gcd s 2304]) ↔ ¬ c ≡ 2098 [MOD Nat.gcd s 2304]`
(the `(c - 2098) % gcd ≠ 0` criterion in ModEq form).
(4) Via-closure corollary, abstractly over a via-edge list.
Identification with PowerDirectPullback types/book is an explicit
unproved link, not established here. -/

def accounts1 (c s m a res : ℕ) : Prop :=
  0 < m ∧ (c + s * res) % m = a ∧ 1 ∣ m / Nat.gcd m s

theorem accounts1_iff {c s m a res : ℕ} :
    accounts1 c s m a res ↔ 0 < m ∧ (c + s * res) % m = a := by
  unfold accounts1
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, one_dvd _⟩

def check1 {α : Type*} (rows : List (α × ℕ)) (p : α) : Prop :=
  (∃ h ∈ rows, h.1 = p ∧ h.2 = 1) ∨ False

theorem check1_iff {α : Type*} {rows : List (α × ℕ)} {p : α} :
    check1 rows p ↔ ∃ h ∈ rows, h.1 = p ∧ h.2 = 1 := by
  unfold check1
  exact ⟨fun h => h.elim id False.elim, Or.inl⟩

theorem value_mod_one (c s res : ℕ) : (c + s * res) % 1 = 0 :=
  Nat.mod_one _

theorem exempt_exists_iff {c s : ℕ} :
    (∃ res : ℕ, ¬ (c + s * res ≡ 2098 [MOD Nat.gcd s 2304]))
      ↔ ¬ (c ≡ 2098 [MOD Nat.gcd s 2304]) := by
  constructor
  · rintro ⟨res, hres⟩ hc
    apply hres
    have hs : s * res ≡ 0 [MOD Nat.gcd s 2304] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_trans (Nat.gcd_dvd_left s 2304) (Dvd.intro res rfl)
    have := hc.add hs
    simpa using this
  · intro hc
    exact ⟨0, by simpa using hc⟩

theorem via_closure {α : Type*} {rows : List (α × ℕ)}
    {edges : List (α × α)} {F : α → Prop}
    (hrows : ∀ f, F f → ∃ h ∈ rows, h.1 = f ∧ h.2 = 1)
    (hclose : ∀ e ∈ edges, F e.2 → F e.1) :
    ∀ e ∈ edges, F e.2 → check1 rows e.1 := by
  intro e he hF
  rw [check1_iff]
  exact hrows e.1 (hclose e he hF)

end CollatzConjecture.Period1FlagCheck
