import Collatz.Community.Ledger.DeepTowerJumpTwo

/-! # Adjacent-integer normal form of the tower jump family

`TowerJump G P`: `P (3^g w - 1) ↔ P (3^(g+1) w - 1)` for every `g ≥ G`, `w ≥ 1`.

* `ladder`: `P (2^g w - 1) ↔ P (3^g w - 1)` (`g` odd shortcut steps).
* `towerJump_iff_slice`: grades above `G` are the grade-`G` slice at cofactor `3^(g-G) w`.
* `towerJump_iff_adjacent_all`: for every `G`, `TowerJump G P` iff `P x ↔ P (x+1)` at every
  `x ≡ -2 mod 2^(G+1)`: write `x + 2 = 2^(G+1) u`; one halving and the ladder at `G` give
  `P x ↔ P (3^G u - 1)`, the ladder at `G+1` gives `P (x+1) ↔ P (3^(G+1) u - 1)`.
* `towerJump_iff_adjacent`: the same with `2 ≤ x`, for `G ≥ 1` (at `G = 0` the `x = 0`
  instance `P 0 ↔ P 1` is needed: `P n := n ≠ 0` is shortcut-invariant, has every
  adjacency at `x ≥ 2`, and fails `P 0 ↔ P 2`).
* `levelAt_iff_adjacent`: the landed forward family `DeepTowerJumpTwo.LevelAt G` is the
  forward adjacency `P x → P (x+1)` on the same residue class, `G ≥ 1`.
* `collatz_iff_adjacent_six_mod_eight`: with @matthewhart's `collatz_iff_level_two`, the
  conjecture is `ReachesOne x → ReachesOne (x+1)` for every `x ≥ 2`, `x ≡ 6 mod 8`.

Main theorems: `ladder`, `towerJump_iff_adjacent_all`, `towerJump_iff_adjacent`,
`levelAt_iff_adjacent`, `collatz_iff_adjacent_six_mod_eight`.

Credits: `DeepTowerJumpTwo` (@matthewhart, `LevelAt`, `collatz_iff_level_two`) and `TowerJumpIsCollatz`,
both landed and used unchanged.

Connection to Collatz: these are equivalences (reformulations), not a proof of the conjecture. They restate the tower-jump family, and via `DeepTowerJumpTwo` the whole conjecture (which gives `noDivergentOrbit` and `noNontrivialCycle` together), as an adjacency statement `ReachesOne x -> ReachesOne (x+1)` for `x = 6 mod 8`; the adjacency itself is not proved here.
-/

namespace CollatzConjecture.TowerJumpAdjacent

open TowerJumpIsCollatz

/-- **The tower-jump family at grades `≥ G`.** -/
def TowerJump (G : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ g w : ℕ, G ≤ g → 1 ≤ w → (P (3^g*w - 1) ↔ P (3^(g+1)*w - 1))

theorem two_le_pow_succ (G : ℕ) : 2 ≤ 2^(G+1) := by
  calc 2 = 2^1 := by norm_num
    _ ≤ 2^(G+1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem pow_succ_mul (G u : ℕ) : 2^(G+1)*u = 2*(2^G*u) := by
  rw [pow_succ]; ring

/-- The residue class `-2 mod M` is `{M u - 2 : u ≥ 1}`. -/
theorem residue_iff {M : ℕ} (hM : 2 ≤ M) (x : ℕ) :
    x % M = M - 2 ↔ ∃ u, 1 ≤ u ∧ x + 2 = M*u := by
  constructor
  · intro hr
    refine ⟨x/M + 1, Nat.le_add_left 1 _, ?_⟩
    have := Nat.div_add_mod x M
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rintro ⟨u, hu, e⟩
    obtain ⟨k, rfl⟩ : ∃ k, u = k+1 := ⟨u-1, by omega⟩
    rw [Nat.mul_add, Nat.mul_one] at e
    have hx : x = (M-2) + M*k := by omega
    rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Grades above `G` are instances of the grade-`G` slice. -/
theorem towerJump_iff_slice {P : ℕ → Prop} (G : ℕ) :
    TowerJump G P ↔ ∀ u, 1 ≤ u → (P (3^G*u - 1) ↔ P (3^(G+1)*u - 1)) := by
  constructor
  · intro t u hu
    exact t G u le_rfl hu
  · intro s g w hg hw
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
    have pos : 0 < 3^d*w := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have h := s (3^d*w) (by omega)
    rwa [show 3^G*(3^d*w) = 3^(G+d)*w by rw [pow_add (3:ℕ) G d]; ring,
      show 3^(G+1)*(3^d*w) = 3^(G+d+1)*w by
        rw [show G+d+1 = (G+1)+d by omega, pow_add (3:ℕ) (G+1) d]; ring] at h

section
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem halve (t : ℕ) : P (2*t) ↔ P t := by
  have e : shortcutStep (2*t) = t := by rw [ss_even _ (by omega)]; omega
  simpa only [e] using hp (2*t)

/-- **The ladder**: `g` odd shortcut steps take `2^g w - 1` to `3^g w - 1`. -/
theorem ladder (g w : ℕ) (hw : 1 ≤ w) : P (2^g*w - 1) ↔ P (3^g*w - 1) := by
  induction g generalizing w with
  | zero => simp
  | succ g ih =>
    have pos : 0 < 2^g*w := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have e : shortcutStep (2*(2^g*w) - 1) = 2^g*(3*w) - 1 := by
      rw [ss_odd _ (by omega), show 2^g*(3*w) = 3*(2^g*w) by ring]
      omega
    have run := hp (2*(2^g*w) - 1)
    rw [e] at run
    rw [show 2^(g+1)*w = 2*(2^g*w) by rw [pow_succ]; ring,
      show 3^(g+1)*w = 3^g*(3*w) by rw [pow_succ]; ring]
    exact run.trans (ih (3*w) (by omega))

/-- Both arms at `x = 2^(G+1) u - 2`. -/
theorem arms (G u : ℕ) (hu : 1 ≤ u) :
    (P (2^(G+1)*u - 2) ↔ P (3^G*u - 1)) ∧ (P (2^(G+1)*u - 1) ↔ P (3^(G+1)*u - 1)) := by
  refine ⟨?_, ladder hp (G+1) u hu⟩
  have pos : 0 < 2^G*u := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have h := halve hp (2^G*u - 1)
  rw [show 2*(2^G*u - 1) = 2^(G+1)*u - 2 by rw [pow_succ_mul]; omega] at h
  exact h.trans (ladder hp G u hu)

/-- **Adjacent-integer normal form**, every `G`. -/
theorem towerJump_iff_adjacent_all (G : ℕ) :
    TowerJump G P ↔ ∀ x, x % 2^(G+1) = 2^(G+1) - 2 → (P x ↔ P (x+1)) := by
  rw [towerJump_iff_slice G]
  have hM := two_le_pow_succ G
  constructor
  · intro s x hx
    obtain ⟨u, hu, e⟩ := (residue_iff hM x).mp hx
    obtain ⟨lo, hi⟩ := arms hp G u hu
    rw [show x = 2^(G+1)*u - 2 by omega, show 2^(G+1)*u - 2 + 1 = 2^(G+1)*u - 1 by omega]
    exact lo.trans ((s u hu).trans hi.symm)
  · intro a u hu
    obtain ⟨lo, hi⟩ := arms hp G u hu
    have big := Nat.mul_le_mul_left (2^(G+1)) hu
    have r := a (2^(G+1)*u - 2) ((residue_iff hM _).mpr ⟨u, hu, by omega⟩)
    rw [show 2^(G+1)*u - 2 + 1 = 2^(G+1)*u - 1 by omega] at r
    exact lo.symm.trans (r.trans hi)

/-- **Adjacent-integer normal form** (`G ≥ 1`, with `2 ≤ x`). -/
theorem towerJump_iff_adjacent (G : ℕ) (hG : 1 ≤ G) :
    TowerJump G P ↔ ∀ x, 2 ≤ x → x % 2^(G+1) = 2^(G+1) - 2 → (P x ↔ P (x+1)) := by
  rw [towerJump_iff_adjacent_all hp G]
  have h4 : 4 ≤ 2^(G+1) := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(G+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨fun h x _ hx => h x hx,
    fun h x hx => h x (by have := Nat.mod_le x (2^(G+1)); omega) hx⟩

/-- The landed forward family `DeepTowerJumpTwo.LevelAt G` in the same normal form. -/
theorem levelAt_iff_adjacent (G : ℕ) (hG : 1 ≤ G) :
    DeepTowerJumpTwo.LevelAt G P ↔
      ∀ x, 2 ≤ x → x % 2^(G+1) = 2^(G+1) - 2 → P x → P (x+1) := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression hp G hG]
  have hM := two_le_pow_succ G
  constructor
  · intro c x _ hx px
    obtain ⟨u, hu, e⟩ := (residue_iff hM x).mp hx
    have pos : 0 < 2^G*u := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have e2 := pow_succ_mul G u
    have hh : P (2^G*u - 1) := (halve hp _).mp (by rwa [show 2*(2^G*u - 1) = x by omega])
    have r := c u (by omega) hh
    rwa [show 2^(G+1)*u - 1 = x+1 by omega] at r
  · intro a u hu pu
    have pos : 0 < 2^G*u := Nat.mul_pos (pow_pos (by decide) _) hu
    have e2 := pow_succ_mul G u
    have h4 : 4 ≤ 2^(G+1) := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^(G+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have big := Nat.mul_le_mul_left (2^(G+1)) (show 1 ≤ u by omega)
    have px : P (2^(G+1)*u - 2) := by
      rw [show 2^(G+1)*u - 2 = 2*(2^G*u - 1) by omega]
      exact (halve hp _).mpr pu
    have r := a (2^(G+1)*u - 2) (by omega)
      ((residue_iff hM _).mpr ⟨u, by omega, by omega⟩) px
    rwa [show 2^(G+1)*u - 2 + 1 = 2^(G+1)*u - 1 by omega] at r

end

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- **Collatz is the adjacency `x → x + 1` on `x ≡ 6 mod 8`.** Composes
`levelAt_iff_adjacent` at `G = 2` with @matthewhart's landed
`DeepTowerJumpTwo.collatz_iff_level_two`: every positive integer reaches one iff, for every
`x ≥ 2` with `x % 8 = 6`, convergence of `x` transfers to `x + 1`. -/
theorem collatz_iff_adjacent_six_mod_eight :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ x, 2 ≤ x → x % 8 = 6 → ReachesOne x → ReachesOne (x+1) := by
  have h := levelAt_iff_adjacent (P := ReachesOne) reach_inv 2 (by decide)
  rw [show (2:ℕ)^(2+1) = 8 by norm_num, show (8:ℕ) - 2 = 6 by norm_num] at h
  exact DeepTowerJumpTwo.collatz_iff_level_two.trans h

#print axioms collatz_iff_adjacent_six_mod_eight
#print axioms ladder
#print axioms towerJump_iff_adjacent_all
#print axioms towerJump_iff_adjacent
#print axioms levelAt_iff_adjacent

end CollatzConjecture.TowerJumpAdjacent
