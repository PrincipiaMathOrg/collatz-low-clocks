import Mathlib

/-!
# Tariff lower bound and the 429-leaf cover (standalone conditional)

Part `lean-cdedec03dd09`, from think117 ("Sub-beta partner spectrum
counterexample hunt"), §§1--3 and delegations 1--2.

Standalone: the unpinned landed/computational inputs are explicit
hypotheses, not reproved here:

* **Tariff**: a non-thin external partner `c` (`c % 576 ≠ 370`) satisfies
  `K * 2 ^ 30 * c ≤ W c`.  Think117 noted this does *not* follow from the
  recorded `2 ^ 32 ∣ W c` alone (proved below, `dvd32_not_tariff`); it
  would follow from the asserted protected multiplier `2 ^ 640` together
  with a stock floor (`tariff_of_protected`, `tariff_of_stock_floor`),
  which are therefore the hypotheses used.
* **429 cover**: every `b ∈ H = {x | x % 576 = 82}` has a non-thin
  external partner `c` with `b < c ≤ 46029 * b` (429 leaves, exact max
  ratio `46028.03`, forward-replayed in think117 §3).  The leaf
  certificate itself is computational input; only its consequences are
  proved here.
* **Partner classification** in the nearby window `c ≤ 2 ^ 24 * b`:
  prepaying (`β ≤ c`, `v c = c`), thin (`v c ≤ K * c`), or non-thin
  sub-`β` (`c < β`, `v c = W c`), where `β` is the least support level
  and `v` the previous-weight function of think117.

What is proved: the tariff bound from either protected form; thin and
prepaying partners in the window always fail against a heavy `b`
(`v b = K * 2 ^ 30 * b`); the **trap equivalence** -- failure of the
nearby bound for heavy `b` holds iff there is no non-thin sub-`β`
partner in the window; the 429 cover then rescues every heavy `b`
whose Source is light with `46029 * b < B` (`β = B + 1`) or heavy with
`b ≤ B` (`β = K * 2 ^ 30 * B + 1`), so the only surviving danger is a
light Source `b < B ≤ 46029 * b` with no non-thin partner in `(b, B)`,
or a tiny heavy Source with `2 ^ 45 * B < b` (when `K > 2 ^ 31`).

## Why this does not discharge `noDivergentOrbit` / `noNontrivialCycle`

Everything here concerns a `¬ Live` heavy point `b`, whose trap already
presupposes an actual Source `B` (think117 §1): localising or excluding
the trap does not decide whether Sources exist.  The Row314 callbacks
quantify over Live buyers under `Below rank ReachesOne` (`Remaining`,
equivalent via `open_steps_iff` to
`NoNontrivialCycle ∧ NoDivergentOrbit`); for Live `b` every external
partner has strictly larger rank, so this purchase localisation does
not touch them.  No callback is claimed.
-/

namespace CollatzConjecture.TariffCover429

/-- The heavy/light slice `H`. -/
def InH (b : ℕ) : Prop := b % 576 = 82

/-- Thin residue class. -/
def Thin (c : ℕ) : Prop := c % 576 = 370

/-- Heavy weight value: `v b = K * 2 ^ 30 * b`. -/
def HeavyVal (K b : ℕ) : ℕ := K * 2 ^ 30 * b

section Tariff

variable {W stock : ℕ → ℕ} {c : ℕ}

/-- Tariff from the protected multiplier: `W c ≥ K * 2 ^ 640 * c`
implies `W c ≥ K * 2 ^ 30 * c`. -/
theorem tariff_of_protected {K : ℕ}
    (h : K * 2 ^ 640 * c ≤ W c) : K * 2 ^ 30 * c ≤ W c := by
  refine le_trans ?_ h
  exact Nat.mul_le_mul_right c (Nat.mul_le_mul_left K
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)))

/-- Tariff from a stock floor: `W c = K * stock c` and
`2 ^ 30 * c ≤ stock c` imply `K * 2 ^ 30 * c ≤ W c`. -/
theorem tariff_of_stock_floor {K : ℕ}
    (hW : W c = K * stock c) (hfloor : 2 ^ 30 * c ≤ stock c) :
    K * 2 ^ 30 * c ≤ W c := by
  rw [hW]
  calc K * 2 ^ 30 * c = K * (2 ^ 30 * c) := by ring
    _ ≤ K * stock c := Nat.mul_le_mul_left K hfloor

/-- The recorded `2 ^ 32 ∣ W c` alone does **not** imply the tariff
bound: at `K = 1`, `c = 91` (non-thin), `W c = 2 ^ 32` is divisible by
`2 ^ 32` but below `2 ^ 30 * 91`.  Hence the tariff must be pinned via
the protected multiplier / stock floor, as in think117's caveat. -/
theorem dvd32_not_tariff :
    ¬ ∀ (K Wc c : ℕ), c % 576 ≠ 370 → 2 ^ 32 ∣ Wc →
      K * 2 ^ 30 * c ≤ Wc := by
  intro h
  have := h 1 (2 ^ 32) 91 (by norm_num) dvd_rfl
  norm_num at this

end Tariff

section Trap

variable {Partner : ℕ → ℕ → Prop} {v W : ℕ → ℕ} {K b β : ℕ}

/-- Failure of the nearby bound at `b`: every partner in
`(b, 2 ^ 24 * b]` has `v c < v b`. -/
def Trap (Partner : ℕ → ℕ → Prop) (v : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ c, Partner b c → b < c → c ≤ 2 ^ 24 * b → v c < v b

/-- A thin partner in the window always fails against heavy `b`. -/
theorem thin_fails (hK : 0 < K) (hb : 0 < b)
    (hv : v b = HeavyVal K b) {c : ℕ}
    (hc : c ≤ 2 ^ 24 * b) (hthin : v c ≤ K * c) :
    v c < v b := by
  rw [hv]
  unfold HeavyVal
  calc v c ≤ K * c := hthin
    _ ≤ K * (2 ^ 24 * b) := Nat.mul_le_mul_left K hc
    _ < K * 2 ^ 30 * b := by
        have h1 : K * (2 ^ 24 * b) = (K * 2 ^ 24) * b := by ring
        have h2 : K * 2 ^ 30 * b = (K * 2 ^ 30) * b := by ring
        rw [h1, h2]
        apply Nat.mul_lt_mul_of_pos_right _ hb
        apply Nat.mul_lt_mul_of_pos_left _ hK
        norm_num

/-- A prepaying partner in the window always fails against heavy `b`. -/
theorem prepay_fails (hK : 0 < K) (hb : 0 < b)
    (hv : v b = HeavyVal K b) {c : ℕ}
    (hc : c ≤ 2 ^ 24 * b) (hpre : v c = c) :
    v c < v b := by
  rw [hv, hpre]
  unfold HeavyVal
  calc c ≤ 2 ^ 24 * b := hc
    _ < 2 ^ 30 * b := by
        apply Nat.mul_lt_mul_of_pos_right _ hb
        norm_num
    _ ≤ K * 2 ^ 30 * b := by
        have h1 : (2 : ℕ) ^ 30 * b = 1 * (2 ^ 30 * b) := (one_mul _).symm
        have h2 : K * 2 ^ 30 * b = K * (2 ^ 30 * b) := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ hK

/-- A non-thin sub-`β` partner with `b < c` always rescues heavy `b`,
given the tariff bound. -/
theorem nonthin_rescues (hK : 0 < K)
    (hv : v b = HeavyVal K b) {c : ℕ} (hbc : b < c)
    (hvc : v c = W c) (htariff : K * 2 ^ 30 * c ≤ W c) :
    v b < v c := by
  rw [hv, hvc]
  unfold HeavyVal
  refine lt_of_lt_of_le ?_ htariff
  apply Nat.mul_lt_mul_of_pos_left hbc
  positivity

/-- **Trap equivalence** (think117 §1): for heavy `b`, under the
partner classification in the window and the tariff bound, the nearby
bound fails iff there is no non-thin sub-`β` partner in
`(b, 2 ^ 24 * b]`. -/
theorem trap_iff (hK : 0 < K) (hb : 0 < b)
    (hv : v b = HeavyVal K b)
    (hclass : ∀ c, Partner b c → b < c → c ≤ 2 ^ 24 * b →
      (β ≤ c ∧ v c = c) ∨ (Thin c ∧ v c ≤ K * c) ∨
        (¬ Thin c ∧ c < β ∧ v c = W c))
    (htariff : ∀ c, Partner b c → ¬ Thin c → K * 2 ^ 30 * c ≤ W c) :
    Trap Partner v b ↔
      ¬ ∃ c, Partner b c ∧ b < c ∧ c ≤ 2 ^ 24 * b ∧ c < β ∧ ¬ Thin c := by
  constructor
  · intro htrap ⟨c, hp, hbc, hc, hβ, hnt⟩
    rcases hclass c hp hbc hc with ⟨hβc, -⟩ | ⟨hthin, -⟩ | ⟨-, -, hvc⟩
    · omega
    · exact hnt hthin
    · have hrescue := nonthin_rescues hK hv hbc hvc (htariff c hp hnt)
      have hfail := htrap c hp hbc hc
      omega
  · intro hnone c hp hbc hc
    rcases hclass c hp hbc hc with ⟨-, hpre⟩ | ⟨-, hthin⟩ |
      ⟨hnt, hβ, -⟩
    · exact prepay_fails hK hb hv hc hpre
    · exact thin_fails hK hb hv hc hthin
    · exact absurd ⟨c, hp, hbc, hc, hβ, hnt⟩ hnone

end Trap

section Cover

variable {Partner : ℕ → ℕ → Prop} {v W : ℕ → ℕ} {K b B : ℕ}

/-- The 429-leaf cover hypothesis (think117 §3): every `b ∈ H` has a
non-thin partner `c` with `b < c ≤ 46029 * b`. -/
def Cover429 (Partner : ℕ → ℕ → Prop) : Prop :=
  ∀ b, InH b → 0 < b →
    ∃ c, Partner b c ∧ ¬ Thin c ∧ b < c ∧ c ≤ 46029 * b

/-- The cover partner automatically lies in the nearby window,
since `46029 < 2 ^ 24`. -/
theorem cover_in_window (_hb : 0 < b) {c : ℕ} (hc : c ≤ 46029 * b) :
    c ≤ 2 ^ 24 * b := by
  refine le_trans hc ?_
  exact Nat.mul_le_mul_right b (by norm_num)

/-- **Light-Source rescue**: heavy `b ∈ H`, light Source `B` with
`β = B + 1` and `46029 * b < B`; the cover partner is non-thin,
sub-`β`, in the window, so there is no trap. -/
theorem no_trap_light_source (hK : 0 < K) (hbH : InH b) (hb : 0 < b)
    (hv : v b = HeavyVal K b)
    (hcover : Cover429 Partner)
    (hclass : ∀ c, Partner b c → b < c → c ≤ 2 ^ 24 * b →
      ((B + 1) ≤ c ∧ v c = c) ∨ (Thin c ∧ v c ≤ K * c) ∨
        (¬ Thin c ∧ c < B + 1 ∧ v c = W c))
    (htariff : ∀ c, Partner b c → ¬ Thin c → K * 2 ^ 30 * c ≤ W c)
    (hB : 46029 * b < B) :
    ¬ Trap Partner v b := by
  obtain ⟨c, hp, hnt, hbc, hc⟩ := hcover b hbH hb
  rw [trap_iff hK hb hv hclass htariff]
  push_neg
  exact ⟨c, hp, hbc, cover_in_window hb hc, by omega, hnt⟩

/-- **Heavy-Source rescue**: heavy `b ∈ H`, heavy Source `B ≥ b` with
`β = K * 2 ^ 30 * B + 1`; then `46029 * b < β` always, so the cover
partner rescues and there is no trap. -/
theorem no_trap_heavy_source (hK : 0 < K) (hbH : InH b) (hb : 0 < b)
    (hv : v b = HeavyVal K b)
    (hcover : Cover429 Partner)
    (hclass : ∀ c, Partner b c → b < c → c ≤ 2 ^ 24 * b →
      ((K * 2 ^ 30 * B + 1) ≤ c ∧ v c = c) ∨ (Thin c ∧ v c ≤ K * c) ∨
        (¬ Thin c ∧ c < K * 2 ^ 30 * B + 1 ∧ v c = W c))
    (htariff : ∀ c, Partner b c → ¬ Thin c → K * 2 ^ 30 * c ≤ W c)
    (hB : b ≤ B) :
    ¬ Trap Partner v b := by
  obtain ⟨c, hp, hnt, hbc, hc⟩ := hcover b hbH hb
  rw [trap_iff hK hb hv hclass htariff]
  push_neg
  refine ⟨c, hp, hbc, cover_in_window hb hc, ?_, hnt⟩
  have h1 : 46029 * b ≤ 46029 * B := Nat.mul_le_mul_left 46029 hB
  have h2 : 46029 * B < K * 2 ^ 30 * B + 1 := by
    have hBpos : 0 < B := lt_of_lt_of_le hb hB
    have h3 : 46029 * B < (K * 2 ^ 30) * B := by
      apply Nat.mul_lt_mul_of_pos_right _ hBpos
      calc 46029 < 2 ^ 30 := by norm_num
        _ ≤ K * 2 ^ 30 := by
            nth_rewrite 1 [← one_mul (2 ^ 30 : ℕ)]
            exact Nat.mul_le_mul_right _ hK
    omega
  omega

/-- **Tiny heavy Source is the only heavy danger**: if the cover
partner fails to be sub-`β` for a heavy Source (`β = K * 2 ^ 30 * B + 1
≤ 46029 * b`) and `K > 2 ^ 31`, then `2 ^ 45 * B < b`: the Source is
vastly smaller than `b` (think117 §2). -/
theorem tiny_heavy_source (hK : 2 ^ 31 < K)
    (hβ : K * 2 ^ 30 * B + 1 ≤ 46029 * b) :
    2 ^ 45 * B < b := by
  have h1 : 2 ^ 61 * B < K * 2 ^ 30 * B ∨ B = 0 := by
    by_cases hB : B = 0
    · exact Or.inr hB
    · left
      have hBpos : 0 < B := Nat.pos_of_ne_zero hB
      calc 2 ^ 61 * B = (2 ^ 31 * 2 ^ 30) * B := by ring
        _ < (K * 2 ^ 30) * B := by
            apply Nat.mul_lt_mul_of_pos_right _ hBpos
            exact Nat.mul_lt_mul_of_pos_right hK (by positivity)
        _ = K * 2 ^ 30 * B := by ring
  rcases h1 with h1 | rfl
  · have h2 : 2 ^ 61 * B < 46029 * b := by omega
    have h3 : 46029 * b < 2 ^ 16 * b ∨ b = 0 := by
      by_cases hb : b = 0
      · exact Or.inr hb
      · left
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)
        norm_num
    rcases h3 with h3 | rfl
    · -- 2^61 * B < 2^16 * b, cancel 2^16
      have h4 : 2 ^ 16 * (2 ^ 45 * B) < 2 ^ 16 * b := by
        calc 2 ^ 16 * (2 ^ 45 * B) = 2 ^ 61 * B := by ring
          _ < 46029 * b := h2
          _ < 2 ^ 16 * b := h3
      exact Nat.lt_of_mul_lt_mul_left h4
    · simp at h2
  · have hb : 0 < b := by
      by_contra hb
      push_neg at hb
      interval_cases b
      simp at hβ
    simp [hb]

/-- **Light danger zone**: if heavy `b ∈ H` is trapped with a light
Source `β = B + 1` (classification + tariff + cover as above), then
necessarily `B ≤ 46029 * b` -- the danger zone of think117 §2, shrunk
from `245483 * b` by the 429 cover. -/
theorem trap_light_source_bound (hK : 0 < K) (hbH : InH b) (hb : 0 < b)
    (hv : v b = HeavyVal K b)
    (hcover : Cover429 Partner)
    (hclass : ∀ c, Partner b c → b < c → c ≤ 2 ^ 24 * b →
      ((B + 1) ≤ c ∧ v c = c) ∨ (Thin c ∧ v c ≤ K * c) ∨
        (¬ Thin c ∧ c < B + 1 ∧ v c = W c))
    (htariff : ∀ c, Partner b c → ¬ Thin c → K * 2 ^ 30 * c ≤ W c)
    (htrap : Trap Partner v b) :
    B ≤ 46029 * b := by
  by_contra h
  push_neg at h
  exact no_trap_light_source hK hbH hb hv hcover hclass htariff h htrap

end Cover

#print axioms tariff_of_protected
#print axioms tariff_of_stock_floor
#print axioms dvd32_not_tariff
#print axioms trap_iff
#print axioms no_trap_light_source
#print axioms no_trap_heavy_source
#print axioms tiny_heavy_source
#print axioms trap_light_source_bound

end CollatzConjecture.TariffCover429
