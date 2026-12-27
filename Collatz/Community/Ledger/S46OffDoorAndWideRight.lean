import Mathlib

/-!
# S46 off-door transfer, deep-tower CRT, wide-right ratios & 18,822-row bounds

Formalizes exact arithmetic from `n-49ceced265`, `n-cca3c7ead0`, `n-2efe14d60d`, and `n-6038ae4d78`.
`left`, `B_arm`, `C_arm` restate `left`, `B`, `C` of `Collatz.Ledger.PowerCofactorJoins` formula for
formula (checked against the landed source); `H = 9·2^80` is the join modulus there. The module is
not imported because its import chain currently times out on the build server.
No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace S46OffDoorAndWideRight

def H : ℕ := 9 * 2 ^ 80
def left (q : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * q - 7)
def B_arm (v : ℕ) : ℕ := 2 ^ 63 * v - 5
def C_arm (v : ℕ) : ℕ := 2 ^ 67 * v - 17

/-- Exact threshold of `n-49ceced265` step 2.
For `q ≥ 29` (the sharp threshold: `29 * 9 = 261 > 256`, whereas `28 * 9 = 252 < 256`),
`8 * left q < 2^48 * b` implies `2^43 < b`. -/
theorem off_door_left_implies_2pow43 {q b : ℕ} (hq : 29 ≤ q)
    (h : 8 * left q < 2 ^ 48 * b) : 2 ^ 43 < b := by
  have hl : left q + 2056814 = H * q := by unfold left H; norm_num; omega
  have h29 : 2 ^ 91 < 8 * left q := by
    have hmul : 8 * H * 29 ≤ 8 * H * q := Nat.mul_le_mul_left (8 * H) hq
    unfold left
    unfold H at hmul
    norm_num at hmul ⊢
    omega
  have hlt : 2 ^ 48 * 2 ^ 43 < 2 ^ 48 * b := by
    have : 2 ^ 48 * 2 ^ 43 = 2 ^ 91 := by norm_num
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Normalized off-door arm threshold (`n-49ceced265` §4).
If `b = 7570 + 294912 * t`, `m ≤ 1516 + 59049 * t`, and `59049 * 2^20 * q ≤ m`,
then `2^20 * q ≤ t` and `8 * left q < 2^48 * b`. -/
theorem off_door_normalized_arm_forces_t {q t m b : ℕ} (hq : 0 < q)
    (hb : b = 7570 + 294912 * t) (hm : m ≤ 1516 + 59049 * t)
    (hprice : 59049 * 2 ^ 20 * q ≤ m) :
    2 ^ 20 * q ≤ t ∧ 8 * left q < 2 ^ 48 * b := by
  have ht : 2 ^ 20 * q ≤ t := by
    norm_num at hm hprice ⊢
    omega
  refine ⟨ht, ?_⟩
  have hl : left q < H * q := by unfold left H; norm_num; omega
  have hscale : 8 * H * q = 2 ^ 48 * (294912 * (2 ^ 20 * q)) := by
    unfold H
    calc 8 * (9 * 2 ^ 80) * q = (2 ^ 48 * 294912 * 2 ^ 20) * q := by norm_num
      _ = 2 ^ 48 * (294912 * (2 ^ 20 * q)) := by ring
  have hmul : 294912 * (2 ^ 20 * q) ≤ 294912 * t := Nat.mul_le_mul_left 294912 ht
  rw [hb]
  have h2 : 8 * left q < 8 * H * q := by linarith
  rw [hscale] at h2
  have h3 : 2 ^ 48 * (294912 * (2 ^ 20 * q)) < 2 ^ 48 * (7570 + 294912 * t) := by
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  exact lt_trans h2 h3

/-- Deep-tower CRT identity and coprimality (`n-cca3c7ead0`). -/
theorem deep_tower_crt_identity (k R : ℕ) :
    27 * (10 + 144 * k) + 2 = 16 * (17 + 243 * k) ∧
    Nat.Coprime (2 ^ R) 243 := by
  refine ⟨by ring, ?_⟩
  exact Nat.Coprime.pow_left R (by decide : Nat.Coprime 2 243)

/-- Wide-right ratios, `B(v) < R` and `C(v) < R` index bounds,
and normalized off-door arm `Anchor.price` residues (`n-2efe14d60d`). -/
theorem wide_right_ratio_and_cofactor_bounds {u v a : ℕ} :
    let p0 := 4608 * 65537 * u
    let R := 2 ^ 40 * p0
    let x1 := 506 + 19683 * a
    let x2 := 1516 + 59049 * a
    ((59049 * 2 ^ 20 : ℚ) / 2 ^ 40 = 59049 / 1048576) ∧
    (B_arm v < R → 16384 * v ≤ 589833 * u ∧ v < p0) ∧
    (C_arm v < R → 262144 * v ≤ 589833 * u ∧ v < 3 * u) ∧
    (x2 = 3 * x1 - 2 ∧ x1 % 3 = 2 ∧ x2 % 3 = 1 ∧
      (x2 % 8 = 7 ↔ a % 8 = 3) ∧ (x2 % 32 = 27 ↔ a % 32 = 23)) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro hB
    unfold B_arm at hB
    norm_num at hB ⊢
    omega
  · intro hC
    unfold C_arm at hC
    norm_num at hC ⊢
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Extremal actual `paperRequests` row bounds verified from
`TriplingMersenneSupport.lean` (SHA-256 `43684ded...e5`, `n-6038ae4d78`):
row `#5052` (min slope `27/128`) and row `#18717` (max slope `196608 < 196609`). -/
theorem one_family_min_max_slope_bounds :
    (104976 : ℚ) / 497664 = 27 / 128 ∧
    27 * 741423 ≤ 128 * 156394 ∧
    (21134460321792 : ℚ) / 107495424 = 196608 ∧
    (22412235390346 : ℕ) < 196609 * 113994523 := by
  norm_num

end S46OffDoorAndWideRight
