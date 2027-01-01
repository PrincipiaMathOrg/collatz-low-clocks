import Mathlib
import Collatz.Community.Ledger.TurnFamily
import Collatz.Community.Ledger.Turn53

/-!
# Mixed (5,8)/(3,5) tile structures

`no_unit53`: a (3,5) tile never delivers difference `1` (`T^5 x ≠ T^5 y + 1`), by the exact
affine law `32 T^5 x + 27 (x mod 32) = 27 x + 32 T^5 (x mod 32)` and a residue census.

`no_turn_mixed` / `no_cycle_mixed`: blocks may be (5,8) tiles, (3,5) tiles, or common-string
fillers containing an odd step (block types `s`-invariant). The only possible turn is the
(5,8) turn `(A, B, 1, 4)`, and no block delivers difference `1`; so no primitive cycle has such a
structure. This joins `TurnCycle.no_cycle` and `Turn53` (restricted to odd-containing gaps).
-/

namespace CollatzConjecture.TurnMixed


open CollatzConjecture.SignedPrefixGate

theorem affine53 (x : ℕ) (h : oddCount 5 x = 3) :
    32 * shortcutStep^[5] x + 27 * (x % 32) = 27 * x + 32 * shortcutStep^[5] (x % 32) ∧
      oddCount 5 (x % 32) = 3 := by
  have e : x % 32 + 2 ^ 5 * (x / 32) = x := by
    rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; omega
  have hr : oddCount 5 (x % 32) = 3 := by
    rw [← BlockOrthogonal.oddCount_mod 5 (x % 32) (x / 32), e]; exact h
  have hs := TerrasRounds.shift 5 (x % 32) (x / 32)
  rw [e, hr, show (3 : ℕ) ^ 3 = 27 by norm_num] at hs
  refine ⟨?_, hr⟩
  omega

theorem unit_res : ∀ r < 32, ∀ s < 32, oddCount 5 r = 3 → oddCount 5 s = 3 → ∀ q < 4,
    32 + 27 * r + 32 * shortcutStep^[5] s ≠ 27 * q + 27 * s + 32 * shortcutStep^[5] r := by
  decide +kernel

theorem no_unit53 {x y : ℕ} (hx : oddCount 5 x = 3) (hy : oddCount 5 y = 3) :
    shortcutStep^[5] x ≠ shortcutStep^[5] y + 1 := by
  intro h
  obtain ⟨ax, rx⟩ := affine53 x hx
  obtain ⟨ay, ry⟩ := affine53 y hy
  have bx := Turn53.bounds53 hx
  have by' := Turn53.bounds53 hy
  have hq : y ≤ x ∧ x - y < 4 := by omega
  have := unit_res (x % 32) (Nat.mod_lt _ (by norm_num)) (y % 32) (Nat.mod_lt _ (by norm_num))
    rx ry (x - y) hq.2
  omega

theorem no_turn_mixed (m : ℕ) (hm : 0 < m) (X Y len : ℕ → ℕ) (tile tile5 : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k))
    (hY : ∀ k, Y (k + 1) = shortcutStep^[len k] (Y k))
    (hpX : ∀ k, X (k + m) = X k) (hpY : ∀ k, Y (k + m) = Y k)
    (htile : ∀ k, tile k → len k = 8 ∧ oddCount 8 (X k) = 5 ∧ oddCount 8 (Y k) = 5)
    (htile5 : ∀ k, tile5 k → len k = 5 ∧ oddCount 5 (X k) = 3 ∧ oddCount 5 (Y k) = 3)
    (hfill : ∀ k, ¬ tile k → ¬ tile5 k → X k % 2 ^ len k = Y k % 2 ^ len k ∧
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
  have fill_keep : ∀ k, ¬ tile k → ¬ tile5 k → Y k < X k → Y (k + 1) < X (k + 1) := by
    intro k hk hk5 h
    obtain ⟨hmod, -, -⟩ := hfill k hk hk5
    obtain ⟨w, hw, he⟩ := TurnFamily.split_of_mod hmod h
    rw [hX, hY, he]
    exact SignTurn.filler_lt hw
  have fill_keep' : ∀ k, ¬ tile k → ¬ tile5 k → X k < Y k → X (k + 1) < Y (k + 1) := by
    intro k hk hk5 h
    obtain ⟨hmod, -, -⟩ := hfill k hk hk5
    obtain ⟨w, hw, he⟩ := TurnFamily.split_of_mod hmod.symm h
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
    by_cases h5 : tile5 t
    · obtain ⟨hl, hxt, hyt⟩ := htile5 t h5
      have e1 : X (t + 1) = shortcutStep^[5] (X t) := by rw [hX, hl]
      have e2 : Y (t + 1) = shortcutStep^[5] (Y t) := by rw [hY, hl]
      exact Turn53.no_turn53 hxt hyt (a := X t - Y t) (b := Y (t + 1) - X (t + 1))
        (by omega) (by omega) (by omega) (by rw [← e1, ← e2]; omega)
    · have := fill_keep t hnt h5 hprev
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
  · by_cases hj5 : tile5 j
    · obtain ⟨hl', hxj, hyj⟩ := htile5 j hj5
      rw [hl'] at hd1
      exact no_unit53 hxj hyj hd1
    obtain ⟨hmod, hoX, hoY⟩ := hfill j hjt hj5
    rcases lt_or_gt_of_ne (hne j) with h | h
    · obtain ⟨w, hw, he⟩ := TurnFamily.split_of_mod hmod.symm h
      have := SignTurn.filler_lt (ℓ := len j) (y := X j) hw
      rw [← he] at this
      omega
    · obtain ⟨w, hw, he⟩ := TurnFamily.split_of_mod hmod h
      rw [he] at hd1
      exact TurnGap.filler_ne_one hoY hd1

theorem no_cycle_mixed (m s : ℕ) (hm : 0 < m) (X len : ℕ → ℕ) (tile tile5 : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k)) (hp : ∀ k, X (k + m) = X k)
    (hlen : ∀ k, len (k + s) = len k) (htl : ∀ k, tile (k + s) ↔ tile k)
    (htl5 : ∀ k, tile5 (k + s) ↔ tile5 k)
    (htile5 : ∀ k, tile5 k → len k = 5 ∧ oddCount 5 (X k) = 3)
    (htile : ∀ k, tile k → len k = 8 ∧ oddCount 8 (X k) = 5)
    (hfill : ∀ k, ¬ tile k → ¬ tile5 k → X k % 2 ^ len k = X (k + s) % 2 ^ len k ∧
      1 ≤ oddCount (len k) (X k))
    (hne : ∀ k, X k ≠ X (k + s)) : False := by
  have perX : ∀ k, X k = X (k % m) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k m]
    generalize k / m = q
    induction q with
    | zero => simp
    | succ q ih => rw [show k % m + m * (q + 1) = (k % m + m * q) + m by ring, hp, ih]
  -- a maximum and a minimum over one period
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  have hmax : ∀ k, X k ≤ X a := fun k => by
    rw [perX k]; exact hamax _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  have hmin : ∀ k, X b ≤ X k := fun k => by
    rw [perX k]; exact hbmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  refine no_turn_mixed m hm X (fun k => X (k + s)) len tile tile5 hX ?_ hp ?_ ?_ ?_ ?_ hne ?_ ?_
  · intro k
    show X (k + 1 + s) = _
    rw [show k + 1 + s = (k + s) + 1 by ring, hX, hlen]
  · intro k
    show X (k + m + s) = X (k + s)
    rw [show k + m + s = (k + s) + m by ring, hp]
  · intro k hk
    obtain ⟨h1, h2⟩ := htile k hk
    exact ⟨h1, h2, (htile (k + s) ((htl k).mpr hk)).2⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := htile5 k hk
    exact ⟨h1, h2, (htile5 (k + s) ((htl5 k).mpr hk)).2⟩
  · intro k hk hk5
    obtain ⟨h1, h2⟩ := hfill k hk hk5
    refine ⟨h1, h2, ?_⟩
    have := (hfill (k + s) (fun h => hk ((htl k).mp h)) (fun h => hk5 ((htl5 k).mp h))).2
    rwa [hlen] at this
  · exact ⟨a, lt_of_le_of_ne (hmax _) (fun h => hne a h.symm)⟩
  · exact ⟨b, lt_of_le_of_ne (hmin _) (hne b)⟩

end CollatzConjecture.TurnMixed
