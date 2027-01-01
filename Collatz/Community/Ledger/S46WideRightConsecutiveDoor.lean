import Mathlib

/-!
# S46 wide-right consecutive-door gap and cofactor-class off-door margins (lean-df056d9b94e4)

Standalone `import Mathlib` file. `A`, `B`, `C`, `left`, `right`, `turn` restate
`Collatz.Ledger.PowerCofactorJoins`, and `Wide`, `factor`, `index`, `cap` restate
`Collatz.Ledger.PowerTradedPrice`, formula for formula (checked against the landed sources);
`Door` restates `PowerCofactorPaths.Door`. The module is not imported (its import chain
stalls the build server), so these theorems are about the restated definitions.

Reference: note `n-2efe14d60d` (part `think-3c50ae430452`).
No `sorry`, no axioms beyond standard (`propext`, `Classical.choice`, `Quot.sound`), no `native_decide`.
-/

namespace S46WideRightConsecutiveDoor

def K : ℕ := 2 ^ 40
def H : ℕ := 9 * 2 ^ 80

def A (v : ℕ) : ℕ := 2 ^ 40 * v - 1
def B (v : ℕ) : ℕ := 2 ^ 63 * v - 5
def C (v : ℕ) : ℕ := 2 ^ 67 * v - 17

def left (u : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * u - 7)
def right (u : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * u - 3)
def turn (u : ℕ) : ℕ := 7570 + 294912 * (2 ^ 63 * (9 * u) - 7)

def Wide (u : ℕ) : Prop := ¬ 3 ∣ u ∧ ¬ 16 ∣ u

def factor (u : ℕ) : ℕ :=
  if 3 ∣ u then 257
  else if 2048 ∣ u then 257
  else if 1024 ∣ u then 513
  else if 512 ∣ u then 1025
  else if 256 ∣ u then 2049
  else if 128 ∣ u then 4097
  else if 64 ∣ u then 8193
  else if 32 ∣ u then 16385
  else if 16 ∣ u then 32769
  else 65537

def index (d : ℕ) : ℕ := (d + 877166) / (9 * 2 ^ 80)

def cap (d : ℕ) : ℕ :=
  if d % 2359296 = 1482130 then 36864 * factor (index d) * d else 8 * d

/-- Restates `Collatz.Ledger.PowerCofactorPaths.Door`. -/
def Door (d : ℕ) : Prop := ∃ u, 0 < u ∧ (d = left u ∨ d = right u ∨ d = turn u)

theorem factor_band (u : ℕ) : 257 ≤ factor u ∧ factor u ≤ 65537 := by
  unfold factor
  split_ifs <;> decide

theorem factor_odd (u : ℕ) : factor u % 2 = 1 := by
  unfold factor
  split_ifs <;> decide

theorem factor_lt_imp_dvd (u : ℕ) (h : factor u < 65537) : 3 ∣ u ∨ 16 ∣ u := by
  unfold factor at h
  split_ifs at h with h3 h11 h10 h9 h8 h7 h6 h5 h4
  · exact Or.inl h3
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 2048) h11)
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 1024) h10)
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 512) h9)
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 256) h8)
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 128) h7)
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 64) h6)
  · exact Or.inr (dvd_trans (by decide : 16 ∣ 32) h5)
  · exact Or.inr h4
  · exact (lt_irrefl 65537 h).elim

theorem factor_high {u : ℕ} (h : Wide u) : factor u = 65537 := by
  have hb := (factor_band u).2
  by_contra hne
  have hlt : factor u < 65537 := lt_of_le_of_ne hb hne
  rcases factor_lt_imp_dvd u hlt with h3 | h16
  · exact h.1 h3
  · exact h.2 h16

theorem left_eq (u : ℕ) (hu : 0 < u) : left u + 2056814 = H * u := by
  unfold left H
  norm_num
  omega

theorem right_eq (u : ℕ) (hu : 0 < u) : right u + 877166 = H * u := by
  unfold right H
  norm_num
  omega

theorem turn_eq_four (u : ℕ) (hu : 0 < u) : 4 * (turn u + 2056814) = 9 * H * u := by
  unfold turn H
  norm_num
  omega

theorem recover {u : ℕ} (hu : 0 < u) : index (right u) = u := by
  unfold index
  have h := right_eq u hu
  rw [h]
  unfold H
  exact Nat.mul_div_right u (by positivity)

theorem capL {u : ℕ} (hu : 0 < u) : cap (left u) = 8 * left u := by
  unfold cap left
  rw [ite_eq_right (by omega)]

theorem capT {u : ℕ} (hu : 0 < u) : cap (turn u) = 8 * turn u := by
  unfold cap turn
  rw [ite_eq_right (by omega)]

theorem capR {u : ℕ} (hu : 0 < u) : cap (right u) = 36864 * factor u * right u := by
  unfold cap
  rw [ite_eq_left (by unfold right; omega), recover hu]

theorem turn_eq_left_p0 (u : ℕ) : turn (2048 * 65537 * u) = left (4608 * 65537 * u) := by
  unfold turn left
  ring_nf

private theorem mul_factor_eq_wide {u w : ℕ} (hu : Wide u)
    (heq : factor w * w = 65537 * u) : factor w = 65537 ∧ w = u := by
  have hb := (factor_band w).2
  have hfw : factor w = 65537 := by
    by_contra hne
    have hlt : factor w < 65537 := lt_of_le_of_ne hb hne
    rcases factor_lt_imp_dvd w hlt with h3 | h16
    · have h3rhs : 3 ∣ 65537 * u := by
        rw [← heq]
        exact dvd_trans h3 (dvd_mul_left w (factor w))
      have h3u : 3 ∣ u :=
        Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 65537) h3rhs
      exact hu.1 h3u
    · have h16rhs : 16 ∣ 65537 * u := by
        rw [← heq]
        exact dvd_trans h16 (dvd_mul_left w (factor w))
      have h16u : 16 ∣ u :=
        Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 16 65537) h16rhs
      exact hu.2 h16u
  refine ⟨hfw, ?_⟩
  rw [hfw] at heq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 65537) heq

/-- **Consecutive-door theorem at wide right:** with `p₀ = 4608 * 65537 * u`, there is no
`Door e` strictly between `cap (right u)` and `8 * left p₀`. -/
theorem no_door_between_wide {u e : ℕ} (hu : 0 < u) (hw : Wide u)
    (he : Door e) (hlo : cap (right u) < cap e) (hhi : cap e < 8 * left (4608 * 65537 * u)) :
    False := by
  set p0 : ℕ := 4608 * 65537 * u with hp0
  have hp0_pos : 0 < p0 := by positivity
  have hru : cap (right u) = 36864 * 65537 * right u := by
    rw [capR hu, factor_high hw]
  have hru_eq : cap (right u) + 36864 * 65537 * 877166 = 8 * H * p0 := by
    rw [hru]
    have h := congrArg (36864 * 65537 * ·) (right_eq u hu)
    rw [mul_add] at h
    rw [h, hp0]
    ring
  have hlp_eq : 8 * left p0 + 8 * 2056814 = 8 * H * p0 := by
    have h := congrArg (8 * ·) (left_eq p0 hp0_pos)
    linarith [h]
  have hδR_lt : 36864 * 65537 * 877166 < 2 * H := by unfold H; norm_num
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨v, hv, rfl | rfl | rfl⟩ := he
  · -- e = left v
    rw [capL hv] at hlo hhi
    have hlv_eq : 8 * left v + 8 * 2056814 = 8 * H * v := by
      have h := congrArg (8 * ·) (left_eq v hv)
      linarith [h]
    have hv_lt : v < p0 := by
      by_contra hge
      have hge' : p0 ≤ v := Nat.le_of_not_lt hge
      have := Nat.mul_le_mul_left (8 * H) hge'
      linarith
    have hv_le : v + 1 ≤ p0 := hv_lt
    have := Nat.mul_le_mul_left (8 * H) hv_le
    linarith
  · -- e = right v
    rw [capR hv] at hlo hhi
    have hrv_eq : 36864 * factor v * right v + 36864 * factor v * 877166 =
        8 * H * (4608 * factor v * v) := by
      have h := congrArg (36864 * factor v * ·) (right_eq v hv)
      rw [mul_add] at h
      rw [h]
      ring
    have hδv_lt : 36864 * factor v * 877166 < 2 * H := by
      have hfb := (factor_band v).2
      have := Nat.mul_le_mul_right 877166 (Nat.mul_le_mul_left 36864 hfb)
      linarith
    have hmid : 4608 * factor v * v = p0 := by
      rcases lt_trichotomy (4608 * factor v * v) p0 with hlt | heq | hgt
      · have := Nat.mul_le_mul_left (8 * H) (show 4608 * factor v * v + 1 ≤ p0 from hlt)
        linarith
      · exact heq
      · have := Nat.mul_le_mul_left (8 * H) (show p0 + 1 ≤ 4608 * factor v * v from hgt)
        linarith
    have hfvv : factor v * v = 65537 * u := by
      have h' : 4608 * (factor v * v) = 4608 * (65537 * u) := by
        calc 4608 * (factor v * v) = 4608 * factor v * v := by ring
          _ = p0 := hmid
          _ = 4608 * (65537 * u) := by rw [hp0]; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4608) h'
    obtain ⟨hfv, hvu⟩ := mul_factor_eq_wide hw hfvv
    subst hvu
    rw [hfv, ← hru] at hlo
    exact (lt_irrefl _ hlo).elim
  · -- e = turn v
    rw [capT hv] at hlo hhi
    have htv_eq : 4 * (8 * turn v) + 4 * (8 * 2056814) = 8 * H * (9 * v) := by
      have h := congrArg (8 * ·) (turn_eq_four v hv)
      linarith
    have h9v_eq : 9 * v = 4 * p0 := by
      rcases lt_trichotomy (9 * v) (4 * p0) with hlt | heq | hgt
      · have := Nat.mul_le_mul_left (8 * H) (show 9 * v + 1 ≤ 4 * p0 from hlt)
        have h4lo := Nat.mul_le_mul_left 4 hlo.le
        have h4ru := congrArg (4 * ·) hru_eq
        linarith
      · exact heq
      · have := Nat.mul_le_mul_left (8 * H) (show 4 * p0 + 1 ≤ 9 * v from hgt)
        have h4hi := Nat.mul_le_mul_left 4 hhi.le
        have h4lp := congrArg (4 * ·) hlp_eq
        linarith
    have h4hi := Nat.mul_le_mul_left 4 hhi.le
    have h4lp := congrArg (4 * ·) hlp_eq
    rw [h9v_eq] at htv_eq
    linarith

/-! ## Part 2: Exact cofactor-class off-door arithmetic margins (all `v ≥ 1`) -/

theorem margin_left (v : ℕ) (hv : 1 ≤ v) :
    59049 * 2 ^ 20 * v < A v + 57533 := by
  unfold A; norm_num; omega

theorem margin_turn (v : ℕ) (hv : 1 ≤ v) :
    59049 * 2 ^ 18 * 9 * v < A v + 57533 := by
  unfold A; norm_num; omega

theorem margin_right (v : ℕ) (hv : 1 ≤ v) :
    59049 * 2 ^ 20 * 4608 * factor v * v < C v + 57533 := by
  unfold C
  have hfb := (factor_band v).2
  have hmul : 59049 * 2 ^ 20 * 4608 * factor v * v ≤ 59049 * 2 ^ 20 * 4608 * 65537 * v := by
    have := Nat.mul_le_mul_left (59049 * 2 ^ 20 * 4608) hfb
    exact Nat.mul_le_mul_right v this
  norm_num at hmul ⊢; omega

theorem margin_right_low_B (v : ℕ) (hv : 1 ≤ v) (hf : factor v ≤ 16385) :
    59049 * 2 ^ 20 * 4608 * factor v * v < B v + 57533 := by
  unfold B
  have hmul : 59049 * 2 ^ 20 * 4608 * factor v * v ≤ 59049 * 2 ^ 20 * 4608 * 16385 * v := by
    have := Nat.mul_le_mul_left (59049 * 2 ^ 20 * 4608) hf
    exact Nat.mul_le_mul_right v this
  norm_num at hmul ⊢; omega

/-! ## Part 3: Off-door integer rounding (`c = 7570 + 294912 * a`) -/

private theorem key_scale : 2 ^ 48 * 294912 * 2 ^ 20 = 8 * H := by
  unfold H; norm_num

theorem offdoor_round_left {a v : ℕ} (hv : 0 < v)
    (h : 2 ^ 48 * (7570 + 294912 * a) ≤ cap (left v)) : a < 2 ^ 20 * v := by
  rw [capL hv] at h
  have hlt : 8 * left v < 8 * H * v := by
    have := left_eq v hv
    linarith
  have h2 : 2 ^ 48 * 294912 * a < 2 ^ 48 * 294912 * (2 ^ 20 * v) := by
    rw [show 2 ^ 48 * 294912 * (2 ^ 20 * v) = 8 * H * v by rw [← mul_assoc, key_scale]]
    linarith
  exact Nat.lt_of_mul_lt_mul_left h2

theorem offdoor_round_turn {a v : ℕ} (hv : 0 < v)
    (h : 2 ^ 48 * (7570 + 294912 * a) ≤ cap (turn v)) : a < 2 ^ 18 * 9 * v := by
  rw [capT hv] at h
  have h4lt : 4 * (8 * turn v) < 8 * H * (9 * v) := by
    have ht := congrArg (8 * ·) (turn_eq_four v hv)
    linarith
  have h2 : 4 * (2 ^ 48 * 294912 * a) < 4 * (2 ^ 48 * 294912 * (2 ^ 18 * 9 * v)) := by
    have hr : 4 * (2 ^ 48 * 294912 * (2 ^ 18 * 9 * v)) = 8 * H * (9 * v) := by
      have : 4 * (2 ^ 18 * 9 * v) = 2 ^ 20 * (9 * v) := by ring
      calc 4 * (2 ^ 48 * 294912 * (2 ^ 18 * 9 * v))
          = 2 ^ 48 * 294912 * (4 * (2 ^ 18 * 9 * v)) := by ring
        _ = 2 ^ 48 * 294912 * (2 ^ 20 * (9 * v)) := by rw [this]
        _ = (2 ^ 48 * 294912 * 2 ^ 20) * (9 * v) := by ring
        _ = 8 * H * (9 * v) := by rw [key_scale]
    rw [hr]
    linarith
  have h3 := Nat.lt_of_mul_lt_mul_left h2
  exact Nat.lt_of_mul_lt_mul_left h3

theorem offdoor_round_right {a v : ℕ} (hv : 0 < v)
    (h : 2 ^ 48 * (7570 + 294912 * a) ≤ cap (right v)) : a < 2 ^ 20 * 4608 * factor v * v := by
  rw [capR hv] at h
  have hlt : 36864 * factor v * right v < 8 * H * (4608 * factor v * v) := by
    have hr := congrArg (36864 * factor v * ·) (right_eq v hv)
    have hfp := (factor_band v).1
    rw [mul_add] at hr
    have hpos : 0 < 36864 * factor v * 877166 := by positivity
    calc 36864 * factor v * right v
        < 36864 * factor v * (H * v) := by linarith
      _ = 8 * H * (4608 * factor v * v) := by ring
  have h2 : 2 ^ 48 * 294912 * a < 2 ^ 48 * 294912 * (2 ^ 20 * 4608 * factor v * v) := by
    have hr : 2 ^ 48 * 294912 * (2 ^ 20 * 4608 * factor v * v) =
        8 * H * (4608 * factor v * v) := by
      calc 2 ^ 48 * 294912 * (2 ^ 20 * 4608 * factor v * v)
          = (2 ^ 48 * 294912 * 2 ^ 20) * (4608 * factor v * v) := by ring
        _ = 8 * H * (4608 * factor v * v) := by rw [key_scale]
    rw [hr]
    linarith
  exact Nat.lt_of_mul_lt_mul_left h2

end S46WideRightConsecutiveDoor
