import Mathlib
import Collatz.Community.Ledger.TurnGap
import Collatz.Community.Ledger.SignTurn

/-!
# The broader-family exclusion, two-orbit form

Two periodic block walks `X, Y` (states at block boundaries, period `m` blocks) follow the same
block structure: block `k` is either a *tile* (eight steps, five odd steps on both walks) or a
*filler* of length `len k` that is a common parity string (`X k ≡ Y k (mod 2^len)`) with at least one
odd step. If the walks never meet at a boundary, `X - Y` cannot take both signs.

`no_turn`: under these hypotheses, `∃ k, Y k < X k` and `∃ k, X k < Y k` are contradictory.

In the cycle test of general chat msg de6fd161, `X k` and `Y k` are the boundary states of two
rows of a primitive lap at shift `r`. Primitivity gives `X k ≠ Y k` and, since the row-start
differences sum to zero, both signs occur. So `no_turn` excludes every primitive cycle whose
columns are five-odd eight-bit tiles and whose gaps are empty or contain an odd step: the
"broader family" of that post. (All-zero gaps are the separate case `M ≤ 129`,
`TurnCensus.small_reach129`.)
-/

namespace CollatzConjecture.TurnFamily


open CollatzConjecture.SignedPrefixGate

theorem split_of_mod {a b ℓ : ℕ} (h : a % 2 ^ ℓ = b % 2 ^ ℓ) (hab : b < a) :
    ∃ w, 1 ≤ w ∧ a = b + 2 ^ ℓ * w := by
  have hd : 2 ^ ℓ ∣ a - b := (Nat.modEq_iff_dvd' hab.le).mp h.symm
  obtain ⟨w, hw⟩ := hd
  refine ⟨w, ?_, by generalize 2 ^ ℓ * w = P at hw ⊢; omega⟩
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · subst h0; simp at hw; omega
  · exact h0

theorem no_turn (m : ℕ) (hm : 0 < m) (X Y len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k))
    (hY : ∀ k, Y (k + 1) = shortcutStep^[len k] (Y k))
    (hpX : ∀ k, X (k + m) = X k) (hpY : ∀ k, Y (k + m) = Y k)
    (htile : ∀ k, tile k → len k = 8 ∧ oddCount 8 (X k) = 5 ∧ oddCount 8 (Y k) = 5)
    (hfill : ∀ k, ¬ tile k → X k % 2 ^ len k = Y k % 2 ^ len k ∧
      1 ≤ oddCount (len k) (X k) ∧ 1 ≤ oddCount (len k) (Y k))
    (hne : ∀ k, X k ≠ Y k) (hpos : ∃ k, Y k < X k) (hneg : ∃ k, X k < Y k) : False := by
  -- periodicity
  have perX : ∀ q k, X (k + m * q) = X k := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro k; rw [show k + m * (q + 1) = (k + m * q) + m by ring, hpX, ih]
  have perY : ∀ q k, Y (k + m * q) = Y k := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro k; rw [show k + m * (q + 1) = (k + m * q) + m by ring, hpY, ih]
  obtain ⟨k0, hk0⟩ := hpos
  obtain ⟨k1, hk1⟩ := hneg
  -- order is preserved by fillers
  have fill_keep : ∀ k, ¬ tile k → Y k < X k → Y (k + 1) < X (k + 1) := by
    intro k hk h
    obtain ⟨hmod, -, -⟩ := hfill k hk
    obtain ⟨w, hw, he⟩ := split_of_mod hmod h
    rw [hX, hY, he]
    exact SignTurn.filler_lt hw
  have fill_keep' : ∀ k, ¬ tile k → X k < Y k → X (k + 1) < Y (k + 1) := by
    intro k hk h
    obtain ⟨hmod, -, -⟩ := hfill k hk
    obtain ⟨w, hw, he⟩ := split_of_mod hmod.symm h
    rw [hX, hY, he]
    exact SignTurn.filler_lt hw
  -- find a turn at an index ≥ 1
  set s := k0 + m with hs
  have hs0 : Y s < X s := by rw [hs, hpX, hpY]; exact hk0
  have hex : ∃ i, X (s + 1 + i) < Y (s + 1 + i) := by
    refine ⟨k1 + m * (k0 + 2) - (s + 1), ?_⟩
    have : s + 1 + (k1 + m * (k0 + 2) - (s + 1)) = k1 + m * (k0 + 2) := by
      have : s + 1 ≤ k1 + m * (k0 + 2) := by rw [hs]; nlinarith
      omega
    rw [this, perX, perY]; exact hk1
  classical
  set i0 := Nat.find hex with hi0
  have hP : X (s + 1 + i0) < Y (s + 1 + i0) := Nat.find_spec hex
  have hprev : Y (s + i0) < X (s + i0) := by
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · rw [h0, Nat.add_zero]; exact hs0
    · have hn := Nat.find_min hex (show i0 - 1 < i0 by omega)
      have e : s + 1 + (i0 - 1) = s + i0 := by omega
      rw [e] at hn
      rcases lt_or_gt_of_ne (hne (s + i0)) with h | h
      · exact absurd h hn
      · exact h
  set t := s + i0 with ht
  have ht1 : s + 1 + i0 = t + 1 := by omega
  rw [ht1] at hP
  -- the turn block is a tile with difference one
  have htile_t : tile t := by
    by_contra hnt
    have := fill_keep t hnt hprev
    omega
  obtain ⟨hl, hxt, hyt⟩ := htile t htile_t
  have e1 : X (t + 1) = shortcutStep^[8] (X t) := by rw [hX, hl]
  have e2 : Y (t + 1) = shortcutStep^[8] (Y t) := by rw [hY, hl]
  have hT : shortcutStep^[8] (Y t) = shortcutStep^[8] (X t) + (Y (t + 1) - X (t + 1)) := by
    rw [← e1, ← e2]; omega
  have hd1 : X t = Y t + 1 :=
    TurnClass.turn_dist hxt hyt (a := X t - Y t) (b := Y (t + 1) - X (t + 1))
      (by omega) (by omega) (by omega) hT
  -- the previous block cannot deliver difference one
  have htp : t = (t - 1) + 1 := by
    have : 1 ≤ t := by rw [ht, hs]; omega
    omega
  set j := t - 1 with hj
  rw [htp, hX, hY] at hd1
  by_cases hjt : tile j
  · obtain ⟨hl', hxj, hyj⟩ := htile j hjt
    rw [hl'] at hd1
    exact TurnGap.no_unit_after_tile hxj hyj hd1
  · obtain ⟨hmod, hoX, hoY⟩ := hfill j hjt
    rcases lt_or_gt_of_ne (hne j) with h | h
    · obtain ⟨w, hw, he⟩ := split_of_mod hmod.symm h
      have := SignTurn.filler_lt (ℓ := len j) (y := X j) hw
      rw [← he] at this
      omega
    · obtain ⟨w, hw, he⟩ := split_of_mod hmod h
      rw [he] at hd1
      exact TurnGap.filler_ne_one hoY hd1

end CollatzConjecture.TurnFamily
