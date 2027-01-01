import Mathlib
import Collatz.Community.Ledger.TurnFamily
import Collatz.Community.Ledger.BlockOrthogonal

/-!
# The window criterion for tile turns

For a tile type `(J, ℓ)` (`J` odd steps among `ℓ`), the offset `2^ℓ T^ℓ x - 3^J x` depends only on
`x mod 2^ℓ`. If over those residues it lies in `[Lo, Hi]` with `Hi - Lo < 3^J + 2^ℓ`, a difference
can never turn from `+a` to `-b` across such a tile (`no_turn_window`), so no primitive cycle has
an `s`-invariant structure of such tiles and common-string fillers (`no_cycle_window`).
Instances: `(2,4)` with window `[5,20]` and `(2,5)` with window `[5,40]`
(`(3,5)` is `Turn53`).
-/

namespace CollatzConjecture.WindowTurn


open CollatzConjecture.SignedPrefixGate

theorem window_bounds {ℓ J Lo Hi : ℕ}
    (hres : ∀ r < 2 ^ ℓ, oddCount ℓ r = J → 3 ^ J * r + Lo ≤ 2 ^ ℓ * shortcutStep^[ℓ] r ∧
      2 ^ ℓ * shortcutStep^[ℓ] r ≤ 3 ^ J * r + Hi)
    {x : ℕ} (h : oddCount ℓ x = J) :
    3 ^ J * x + Lo ≤ 2 ^ ℓ * shortcutStep^[ℓ] x ∧ 2 ^ ℓ * shortcutStep^[ℓ] x ≤ 3 ^ J * x + Hi := by
  have e : x % 2 ^ ℓ + 2 ^ ℓ * (x / 2 ^ ℓ) = x := Nat.mod_add_div x (2 ^ ℓ)
  have hr : oddCount ℓ (x % 2 ^ ℓ) = J := by
    rw [← BlockOrthogonal.oddCount_mod ℓ (x % 2 ^ ℓ) (x / 2 ^ ℓ), e]; exact h
  have hs := TerrasRounds.shift ℓ (x % 2 ^ ℓ) (x / 2 ^ ℓ)
  rw [e, hr] at hs
  obtain ⟨h1, h2⟩ := hres (x % 2 ^ ℓ) (Nat.mod_lt _ (by positivity)) hr
  have ex : 3 ^ J * x = 3 ^ J * (x % 2 ^ ℓ) + 3 ^ J * (2 ^ ℓ * (x / 2 ^ ℓ)) := by
    rw [← mul_add, e]
  rw [hs]
  constructor <;> nlinarith [ex]

theorem no_turn_window {ℓ J Lo Hi : ℕ}
    (hres : ∀ r < 2 ^ ℓ, oddCount ℓ r = J → 3 ^ J * r + Lo ≤ 2 ^ ℓ * shortcutStep^[ℓ] r ∧
      2 ^ ℓ * shortcutStep^[ℓ] r ≤ 3 ^ J * r + Hi) (hw : Hi < Lo + 3 ^ J + 2 ^ ℓ)
    {x y a b : ℕ} (hx : oddCount ℓ x = J) (hy : oddCount ℓ y = J)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : x = y + a)
    (hT : shortcutStep^[ℓ] y = shortcutStep^[ℓ] x + b) : False := by
  obtain ⟨hx1, -⟩ := window_bounds hres hx
  obtain ⟨-, hy2⟩ := window_bounds hres hy
  rw [hT] at hy2
  have hxa : 3 ^ J * x = 3 ^ J * y + 3 ^ J * a := by rw [hxy, mul_add]
  have hQ : 3 ^ J * 1 ≤ 3 ^ J * a := Nat.mul_le_mul_left _ ha
  have hP : 2 ^ ℓ * 1 ≤ 2 ^ ℓ * b := Nat.mul_le_mul_left _ hb
  nlinarith

theorem no_walk_window {ℓ J Lo Hi : ℕ}
    (hres : ∀ r < 2 ^ ℓ, oddCount ℓ r = J → 3 ^ J * r + Lo ≤ 2 ^ ℓ * shortcutStep^[ℓ] r ∧
      2 ^ ℓ * shortcutStep^[ℓ] r ≤ 3 ^ J * r + Hi) (hw : Hi < Lo + 3 ^ J + 2 ^ ℓ)
    (m : ℕ) (hm : 0 < m) (X Y len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k))
    (hY : ∀ k, Y (k + 1) = shortcutStep^[len k] (Y k))
    (hpX : ∀ k, X (k + m) = X k) (hpY : ∀ k, Y (k + m) = Y k)
    (htile : ∀ k, tile k → len k = ℓ ∧ oddCount ℓ (X k) = J ∧ oddCount ℓ (Y k) = J)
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
    have e1 : X (t + 1) = shortcutStep^[ℓ] (X t) := by rw [hX, hl]
    have e2 : Y (t + 1) = shortcutStep^[ℓ] (Y t) := by rw [hY, hl]
    exact no_turn_window hres hw hxt hyt (a := X t - Y t) (b := Y (t + 1) - X (t + 1))
      (by omega) (by omega) (by omega) (by rw [← e1, ← e2]; omega)
  · obtain ⟨w, hw, he⟩ := TurnFamily.split_of_mod (hfill t htt) hprev
    have := SignTurn.filler_lt (ℓ := len t) (y := Y t) hw
    rw [← he, ← hX, ← hY] at this
    omega

theorem no_cycle_window {ℓ J Lo Hi : ℕ}
    (hres : ∀ r < 2 ^ ℓ, oddCount ℓ r = J → 3 ^ J * r + Lo ≤ 2 ^ ℓ * shortcutStep^[ℓ] r ∧
      2 ^ ℓ * shortcutStep^[ℓ] r ≤ 3 ^ J * r + Hi) (hw : Hi < Lo + 3 ^ J + 2 ^ ℓ)
    (m s : ℕ) (hm : 0 < m) (X len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k)) (hp : ∀ k, X (k + m) = X k)
    (hlen : ∀ k, len (k + s) = len k) (htl : ∀ k, tile (k + s) ↔ tile k)
    (htile : ∀ k, tile k → len k = ℓ ∧ oddCount ℓ (X k) = J)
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
  refine no_walk_window hres hw m hm X (fun k => X (k + s)) len tile hX ?_ hp ?_ ?_ hfill hne ?_ ?_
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


theorem res24 : ∀ r < 2 ^ 4, oddCount 4 r = 2 → 3 ^ 2 * r + 5 ≤ 2 ^ 4 * shortcutStep^[4] r ∧
    2 ^ 4 * shortcutStep^[4] r ≤ 3 ^ 2 * r + 20 := by
  decide +kernel

theorem res25 : ∀ r < 2 ^ 5, oddCount 5 r = 2 → 3 ^ 2 * r + 5 ≤ 2 ^ 5 * shortcutStep^[5] r ∧
    2 ^ 5 * shortcutStep^[5] r ≤ 3 ^ 2 * r + 40 := by
  decide +kernel

theorem no_turn24 {x y a b : ℕ} (hx : oddCount 4 x = 2) (hy : oddCount 4 y = 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : x = y + a)
    (hT : shortcutStep^[4] y = shortcutStep^[4] x + b) : False :=
  no_turn_window res24 (by norm_num) hx hy ha hb hxy hT

theorem no_turn25 {x y a b : ℕ} (hx : oddCount 5 x = 2) (hy : oddCount 5 y = 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : x = y + a)
    (hT : shortcutStep^[5] y = shortcutStep^[5] x + b) : False :=
  no_turn_window res25 (by norm_num) hx hy ha hb hxy hT

end CollatzConjecture.WindowTurn
