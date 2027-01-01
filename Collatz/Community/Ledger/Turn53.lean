import Mathlib
import Collatz.Community.Ledger.TurnFamily
import Collatz.Community.Ledger.BlockOrthogonal

/-!
# Three-odd five-step tiles never turn: a second excluded cycle family

For `x` with three odd steps among its first five, `27 x + 19 ≤ 32 T^5 x ≤ 27 x + 76`
(`bounds53`, a residue computation mod 32 plus `TerrasRounds.shift`). The offset window has
width `57 < 27 + 32`, so a difference can never turn from `+a` to `-b` (`a, b ≥ 1`) across such a
tile (`no_turn53`). Fillers that are common parity strings preserve order (`SignTurn.filler_lt`)
whatever their odd count. Hence (`no_cycle53`) no periodic orbit has an `s`-invariant block
structure of (3,5)-tiles and common-string fillers with distinct states at shift `s`. Unlike the
(5,8) family (`TurnCycle.no_cycle`), no gap condition is needed.
-/

namespace CollatzConjecture.Turn53


open CollatzConjecture.SignedPrefixGate

theorem off_res : ∀ r < 32, oddCount 5 r = 3 →
    27 * r + 19 ≤ 32 * shortcutStep^[5] r ∧ 32 * shortcutStep^[5] r ≤ 27 * r + 76 := by
  decide +kernel

theorem bounds53 {x : ℕ} (h : oddCount 5 x = 3) :
    27 * x + 19 ≤ 32 * shortcutStep^[5] x ∧ 32 * shortcutStep^[5] x ≤ 27 * x + 76 := by
  have e : x % 32 + 2 ^ 5 * (x / 32) = x := by
    rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; omega
  have hr : oddCount 5 (x % 32) = 3 := by
    rw [← BlockOrthogonal.oddCount_mod 5 (x % 32) (x / 32), e]; exact h
  have hs := TerrasRounds.shift 5 (x % 32) (x / 32)
  rw [e, hr, show (3 : ℕ) ^ 3 = 27 by norm_num] at hs
  obtain ⟨h1, h2⟩ := off_res (x % 32) (Nat.mod_lt _ (by norm_num)) hr
  omega

theorem no_turn53 {x y a b : ℕ} (hx : oddCount 5 x = 3) (hy : oddCount 5 y = 3)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : x = y + a)
    (hT : shortcutStep^[5] y = shortcutStep^[5] x + b) : False := by
  have := bounds53 hx
  have := bounds53 hy
  omega

theorem no_walk53 (m : ℕ) (hm : 0 < m) (X Y len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k))
    (hY : ∀ k, Y (k + 1) = shortcutStep^[len k] (Y k))
    (hpX : ∀ k, X (k + m) = X k) (hpY : ∀ k, Y (k + m) = Y k)
    (htile : ∀ k, tile k → len k = 5 ∧ oddCount 5 (X k) = 3 ∧ oddCount 5 (Y k) = 3)
    (hfill : ∀ k, ¬ tile k → X k % 2 ^ len k = Y k % 2 ^ len k)
    (hne : ∀ k, X k ≠ Y k) (hpos : ∃ k, Y k < X k) (hneg : ∃ k, X k < Y k) : False := by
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
  have hex : ∃ i, X (k0 + 1 + i) < Y (k0 + 1 + i) := by
    refine ⟨k1 + m * (k0 + 2) - (k0 + 1), ?_⟩
    have : k0 + 1 + (k1 + m * (k0 + 2) - (k0 + 1)) = k1 + m * (k0 + 2) := by
      have : k0 + 1 ≤ k1 + m * (k0 + 2) := by nlinarith
      omega
    rw [this, perX, perY]; exact hk1
  classical
  set i0 := Nat.find hex with hi0
  have hP : X (k0 + 1 + i0) < Y (k0 + 1 + i0) := Nat.find_spec hex
  have hprev : Y (k0 + i0) < X (k0 + i0) := by
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · rw [h0, Nat.add_zero]; exact hk0
    · have hn := Nat.find_min hex (show i0 - 1 < i0 by omega)
      have e : k0 + 1 + (i0 - 1) = k0 + i0 := by omega
      rw [e] at hn
      rcases lt_or_gt_of_ne (hne (k0 + i0)) with h | h
      · exact absurd h hn
      · exact h
  set t := k0 + i0 with ht
  have ht1 : k0 + 1 + i0 = t + 1 := by omega
  rw [ht1] at hP
  by_cases htt : tile t
  · obtain ⟨hl, hxt, hyt⟩ := htile t htt
    have e1 : X (t + 1) = shortcutStep^[5] (X t) := by rw [hX, hl]
    have e2 : Y (t + 1) = shortcutStep^[5] (Y t) := by rw [hY, hl]
    exact no_turn53 hxt hyt (a := X t - Y t) (b := Y (t + 1) - X (t + 1))
      (by omega) (by omega) (by omega) (by rw [← e1, ← e2]; omega)
  · obtain ⟨w, hw, he⟩ := TurnFamily.split_of_mod (hfill t htt) hprev
    have := SignTurn.filler_lt (ℓ := len t) (y := Y t) hw
    rw [← he, ← hX, ← hY] at this
    omega

theorem no_cycle53 (m s : ℕ) (hm : 0 < m) (X len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k)) (hp : ∀ k, X (k + m) = X k)
    (hlen : ∀ k, len (k + s) = len k) (htl : ∀ k, tile (k + s) ↔ tile k)
    (htile : ∀ k, tile k → len k = 5 ∧ oddCount 5 (X k) = 3)
    (hfill : ∀ k, ¬ tile k → X k % 2 ^ len k = X (k + s) % 2 ^ len k)
    (hne : ∀ k, X k ≠ X (k + s)) : False := by
  have perX : ∀ k, X k = X (k % m) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k m]
    generalize k / m = q
    induction q with
    | zero => simp
    | succ q ih => rw [show k % m + m * (q + 1) = (k % m + m * q) + m by ring, hp, ih]
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  have hmax : ∀ k, X k ≤ X a := fun k => by
    rw [perX k]; exact hamax _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  have hmin : ∀ k, X b ≤ X k := fun k => by
    rw [perX k]; exact hbmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  refine no_walk53 m hm X (fun k => X (k + s)) len tile hX ?_ hp ?_ ?_ hfill hne ?_ ?_
  · intro k
    show X (k + 1 + s) = _
    rw [show k + 1 + s = (k + s) + 1 by ring, hX, hlen]
  · intro k
    show X (k + m + s) = X (k + s)
    rw [show k + m + s = (k + s) + m by ring, hp]
  · intro k hk
    obtain ⟨h1, h2⟩ := htile k hk
    exact ⟨h1, h2, (htile (k + s) ((htl k).mpr hk)).2⟩
  · exact ⟨a, lt_of_le_of_ne (hmax _) (fun h => hne a h.symm)⟩
  · exact ⟨b, lt_of_le_of_ne (hmin _) (hne b)⟩

end CollatzConjecture.Turn53
