import Collatz.Community.Ledger.TriplingProfile214TowerExclusion
import Collatz.Community.Ledger.Arm9013TowerExits

/-!
# Sharp post-tower halving threshold and the height-only clock obstruction

Part lean-9e0a7e5b5cdd, source note n-ecdf96b540. Notation: `C = 3^(h+2)`, `D = 2^(h+4)`,
`B = (D w - 2) / 27`, `w` with `2^h w ≡ 17 mod 243` (so `B = 10 + 144 k` where `243 k + 17 = 2^h w`),
`N = C w - 1`, `e = v₂(N)` written as `N = 2^e q` with `q` odd.

* `halving_threshold` : for odd `K` (in particular `K = 1` and `K = 196609`),
  `K * (N / 2^e) < B ↔ 27 K C < 2^e D` (a tie is impossible by parity).
* `node_clear` : on `C w ≡ -1 mod 2^(L+5)`, the nodes `T^(h+4+i) (9B-1)`, `1 ≤ i ≤ L+1`
  (the `L+1` forward nodes after `N`, which `child_orbit` reaches from `9B-1` in `h+4` steps)
  all exceed `B`, are `15 mod 16`, hence are neither `10 mod 144` (lower gate) nor
  `89 mod 1296` (upper gate).
* `ray_exists` : for every `h` and `L` there is a positive CRT ray `w0 + 243 * 2^(L+5) * t` on which
  both congruences hold.
* `height_only_clock_obstruction` : the two combined.
-/

namespace CollatzConjecture
namespace PostTowerHalvingThreshold

open Arm9013TowerExits

theorem B_eq (h w k : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) : (2 ^ (h + 4) * w - 2) / 27 = 10 + 144 * k := by
  have : 2 ^ (h + 4) * w = 16 * (2 ^ h * w) := by rw [pow_add]; ring
  rw [this, ← hX]
  omega

theorem twentyseven_C (h : ℕ) : 2 * 2 ^ (h + 4) + 23 ≤ 27 * 3 ^ (h + 2) := by
  have h1 : 2 ^ (h + 2) ≤ 3 ^ (h + 2) := Nat.pow_le_pow_left (by norm_num) _
  have h2 : 2 ^ 2 ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (h + 4) = 4 * 2 ^ (h + 2) := by
    rw [show h + 4 = (h + 2) + 2 by ring, pow_add]; ring
  norm_num at h2
  omega

/-- Statement 1 of the part (sharp initial exit), for every odd `K`. -/
theorem halving_threshold (h w K e q : ℕ) (hw : 2 ^ h * w % 243 = 17)
    (hK : K % 2 = 1) (hq : 3 ^ (h + 2) * w - 1 = 2 ^ e * q) (hq2 : q % 2 = 1) :
    K * ((3 ^ (h + 2) * w - 1) / 2 ^ e) < (2 ^ (h + 4) * w - 2) / 27 ↔
      27 * K * 3 ^ (h + 2) < 2 ^ e * 2 ^ (h + 4) := by
  have hP : 0 < 2 ^ e := by positivity
  rw [hq, Nat.mul_div_cancel_left q hP]
  have hbig := twentyseven_C h
  have hDeven : 2 ^ (h + 4) % 2 = 0 := by
    rw [pow_succ]; exact Nat.mul_mod_left _ _
  have hCodd : 3 ^ (h + 2) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hDw : 2 ^ (h + 4) * w = 16 * (2 ^ h * w) := by rw [pow_add]; ring
  rw [hDw]
  generalize hMdef : 2 ^ h * w = M at *
  have hwpos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hMdef; omega
    · exact h0
  generalize hBdef : (16 * M - 2) / 27 = B
  have hB27 : 16 * M = 27 * B + 2 := by omega
  have hBeven : B % 2 = 0 := by omega
  generalize hC : 3 ^ (h + 2) = C at *
  generalize hD : 2 ^ (h + 4) = D at *
  generalize hPd : 2 ^ e = P at *
  have hC1 : 1 ≤ C := by omega
  have hCw1 : 1 ≤ C * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hCw : C * w = P * q + 1 := by omega
  have hKq : (K * q) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr hK).mul (Nat.odd_iff.mpr hq2))
  have hodd : (27 * K * C) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd (27 : ℕ) by decide).mul (Nat.odd_iff.mpr hK)).mul (Nat.odd_iff.mpr hCodd))
  have heven : (P * D) % 2 = 0 :=
    Nat.even_iff.mp ((Nat.even_iff.mpr hDeven).mul_left P)
  have hnotie : 27 * K * C ≠ P * D := by omega
  have eA : 27 * K * C * w = 27 * (P * (K * q)) + 27 * K := by
    rw [show 27 * K * C * w = 27 * K * (C * w) by ring, hCw]; ring
  have eB : P * D * w = 27 * (P * B) + 2 * P := by
    rw [show P * D * w = P * (D * w) by ring, hDw, hB27]; ring
  constructor
  · intro hlt
    by_contra hle
    push_neg at hle
    have hlt2 : P * D + 1 ≤ 27 * K * C := by omega
    by_cases hPK : P ≤ K
    · have h1 : P * q ≤ K * q := Nat.mul_le_mul_right q hPK
      have h2 : (2 * D + 23) * w ≤ 27 * C * w := Nat.mul_le_mul_right w hbig
      have e1 : 27 * C * w = 27 * (P * q) + 27 := by
        rw [show 27 * C * w = 27 * (C * w) by ring, hCw]; ring
      have e2 : (2 * D + 23) * w = 2 * (D * w) + 23 * w := by ring
      omega
    · push_neg at hPK
      have key : (P * D + 1) * w ≤ 27 * K * C * w := Nat.mul_le_mul_right w hlt2
      have hmul : P * (K * q + 1) ≤ P * B := Nat.mul_le_mul_left P hlt
      have e3 : (P * D + 1) * w = P * D * w + w := by ring
      have e4 : P * (K * q + 1) = P * (K * q) + P := by ring
      omega
  · intro hlt
    have key : (27 * K * C + 1) * w ≤ P * D * w := Nat.mul_le_mul_right w hlt
    have e3 : (27 * K * C + 1) * w = 27 * K * C * w + w := by ring
    by_contra hge
    push_neg at hge
    have hge2 : B + 1 ≤ K * q := by omega
    have hmul : P * (B + 1) ≤ P * (K * q) := Nat.mul_le_mul_left P hge2
    have e4 : P * (B + 1) = P * B + P := by ring
    omega

/-- The two named prices of the part. -/
theorem halving_threshold_one (h w e q : ℕ) (hw : 2 ^ h * w % 243 = 17)
    (hq : 3 ^ (h + 2) * w - 1 = 2 ^ e * q) (hq2 : q % 2 = 1) :
    1 * ((3 ^ (h + 2) * w - 1) / 2 ^ e) < (2 ^ (h + 4) * w - 2) / 27 ↔
      27 * 1 * 3 ^ (h + 2) < 2 ^ e * 2 ^ (h + 4) :=
  halving_threshold h w 1 e q hw (by norm_num) hq hq2

theorem halving_threshold_paid (h w e q : ℕ) (hw : 2 ^ h * w % 243 = 17)
    (hq : 3 ^ (h + 2) * w - 1 = 2 ^ e * q) (hq2 : q % 2 = 1) :
    196609 * ((3 ^ (h + 2) * w - 1) / 2 ^ e) < (2 ^ (h + 4) * w - 2) / 27 ↔
      27 * 196609 * 3 ^ (h + 2) < 2 ^ e * 2 ^ (h + 4) :=
  halving_threshold h w 196609 e q hw (by norm_num) hq hq2

/-! ## The height-only clock obstruction -/

theorem odd_climb : ∀ (j A : ℕ), 1 ≤ A → shortcutStep^[j] (2 ^ j * A - 1) = 3 ^ j * A - 1
  | 0, A, _ => by simp
  | j + 1, A, hA => by
    have hY : 1 ≤ 2 ^ j * A := Nat.mul_pos (by positivity) hA
    have e : 2 ^ (j + 1) * A = 2 * (2 ^ j * A) := by rw [pow_succ]; ring
    have hstep : shortcutStep (2 ^ (j + 1) * A - 1) = 2 ^ j * (3 * A) - 1 :=
      T_odd' (by rw [e, show 2 ^ j * (3 * A) = 3 * (2 ^ j * A) by ring]; omega) (by rw [e]; omega)
    rw [Function.iterate_succ_apply, hstep, odd_climb j (3 * A) (by omega)]
    congr 1
    ring

/-- The exact node value on the ray. -/
theorem node_value (h L k w b i : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) (hw : 0 < w)
    (hb : 3 ^ (h + 2) * w + 1 = 2 ^ (L + 5) * b) (hi1 : 1 ≤ i) (hiL : i ≤ L + 1) :
    shortcutStep^[h + 4 + i] (89 + 1296 * k) = 3 ^ (i - 1) * (2 ^ (L + 5 - i) * b) - 1 := by
  have horb := TriplingProfile214TowerExclusion.child_orbit k h w (h + 2) hX hw le_rfl
  rw [show h + 2 + 2 = h + 4 by ring, Nat.sub_self, pow_zero, mul_one] at horb
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at hb
    · exact h0
  have hV : 2 ^ (L + 5) * b = 2 * (2 ^ (L + 4) * b) := by
    rw [show L + 5 = (L + 4) + 1 by ring, pow_succ]; ring
  have hV1 : 1 ≤ 2 ^ (L + 4) * b := Nat.mul_pos (by positivity) hb1
  have hT1 : shortcutStep (3 ^ (h + 2) * w - 1) = 2 ^ (L + 4) * b - 1 := T_even' (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hsplit : 2 ^ (L + 4) * b = 2 ^ j * (2 ^ (L + 5 - (j + 1)) * b) := by
    rw [← mul_assoc, ← pow_add, show j + (L + 5 - (j + 1)) = L + 4 by omega]
  have hA : 1 ≤ 2 ^ (L + 5 - (j + 1)) * b := Nat.mul_pos (by positivity) hb1
  rw [show h + 4 + (j + 1) = j + 1 + (h + 4) by ring, Function.iterate_add_apply, horb,
    Function.iterate_succ_apply, hT1, hsplit, odd_climb j _ hA, show j + 1 - 1 = j by omega]

/-- The forward nodes `T^(h+4+i) (9B-1)`, `1 ≤ i ≤ L+1`, on `C w ≡ -1 mod 2^(L+5)`:
above `B = 10 + 144 k`, `15 mod 16`, not a lower gate (`10 mod 144`), not an upper gate
(`89 mod 1296`). -/
theorem node_clear (h L k w b i : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) (hw : 0 < w)
    (hb : 3 ^ (h + 2) * w + 1 = 2 ^ (L + 5) * b) (hi1 : 1 ≤ i) (hiL : i ≤ L + 1) :
    10 + 144 * k < shortcutStep^[h + 4 + i] (89 + 1296 * k) ∧
      shortcutStep^[h + 4 + i] (89 + 1296 * k) % 16 = 15 ∧
      shortcutStep^[h + 4 + i] (89 + 1296 * k) % 144 ≠ 10 ∧
      shortcutStep^[h + 4 + i] (89 + 1296 * k) % 1296 ≠ 89 := by
  rw [node_value h L k w b i hX hw hb hi1 hiL]
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at hb
    · exact h0
  have h16 : 3 ^ (i - 1) * (2 ^ (L + 5 - i) * b) = 16 * (3 ^ (i - 1) * (2 ^ (L + 1 - i) * b)) := by
    rw [show L + 5 - i = (L + 1 - i) + 4 by omega, pow_add]; ring
  have hZ : 1 ≤ 3 ^ (i - 1) * (2 ^ (L + 1 - i) * b) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hb1)
  -- size: the node is at least 2^(L+4) b - 1 = (C w - 1)/2, and C w ≥ 9 * 2^h w
  have hge : 2 ^ (L + 4) * b ≤ 3 ^ (i - 1) * (2 ^ (L + 5 - i) * b) := by
    have e : 2 ^ (L + 4) * b = 2 ^ (i - 1) * (2 ^ (L + 5 - i) * b) := by
      rw [← mul_assoc, ← pow_add, show i - 1 + (L + 5 - i) = L + 4 by omega]
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
  have hV : 2 ^ (L + 5) * b = 2 * (2 ^ (L + 4) * b) := by
    rw [show L + 5 = (L + 4) + 1 by ring, pow_succ]; ring
  have hC9 : 9 * (2 ^ h * w) ≤ 3 ^ (h + 2) * w := by
    have h23 : 2 ^ h * w ≤ 3 ^ h * w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) h)
    have e : 3 ^ (h + 2) * w = 9 * (3 ^ h * w) := by rw [pow_add]; ring
    omega
  omega

/-- A positive CRT ray of `w` with both congruences, for every `h` and `L`. -/
theorem ray_exists (h L : ℕ) : ∃ w0, 0 < w0 ∧ ∀ t,
    2 ^ h * (w0 + 243 * 2 ^ (L + 5) * t) % 243 = 17 ∧
      (3 ^ (h + 2) * (w0 + 243 * 2 ^ (L + 5) * t) + 1) % 2 ^ (L + 5) = 0 := by
  have hM1 : 2 ≤ 2 ^ (L + 5) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (L + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize hMd : 2 ^ (L + 5) = M at *
  have cop2 : Nat.Coprime (3 ^ (h + 2)) M := by
    rw [← hMd]; exact Nat.Coprime.pow _ _ (by norm_num)
  have cop3 : Nat.Coprime (2 ^ h) 243 := Nat.Coprime.pow_left _ (by norm_num)
  have cop : Nat.Coprime 243 M := by
    rw [← hMd]; exact Nat.Coprime.pow_right _ (by norm_num)
  have e2 := Nat.ModEq.pow_totient cop2
  have e3 := Nat.ModEq.pow_totient cop3
  have hφM : 0 < Nat.totient M := Nat.totient_pos.mpr (by omega)
  have hφ3 : 0 < Nat.totient 243 := Nat.totient_pos.mpr (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, Nat.totient M = a + 1 := ⟨Nat.totient M - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, Nat.totient 243 = c + 1 := ⟨Nat.totient 243 - 1, by omega⟩
  rw [ha] at e2
  rw [hc] at e3
  have h2 : 3 ^ (h + 2) * ((M - 1) * (3 ^ (h + 2)) ^ a) ≡ M - 1 [MOD M] := by
    have : 3 ^ (h + 2) * ((M - 1) * (3 ^ (h + 2)) ^ a) = (M - 1) * (3 ^ (h + 2)) ^ (a + 1) := by
      ring
    rw [this]
    calc (M - 1) * (3 ^ (h + 2)) ^ (a + 1) ≡ (M - 1) * 1 [MOD M] := Nat.ModEq.mul_left _ e2
      _ = M - 1 := mul_one _
  have h3 : 2 ^ h * (17 * (2 ^ h) ^ c) ≡ 17 [MOD 243] := by
    have : 2 ^ h * (17 * (2 ^ h) ^ c) = 17 * (2 ^ h) ^ (c + 1) := by ring
    rw [this]
    calc 17 * (2 ^ h) ^ (c + 1) ≡ 17 * 1 [MOD 243] := Nat.ModEq.mul_left _ e3
      _ = 17 := mul_one _
  obtain ⟨w1, hw1a, hw1b⟩ := Nat.chineseRemainder cop
    (17 * (2 ^ h) ^ c) ((M - 1) * (3 ^ (h + 2)) ^ a)
  refine ⟨w1 + 243 * M, by positivity, fun t => ⟨?_, ?_⟩⟩
  · have hshift : w1 + 243 * M + 243 * M * t ≡ w1 [MOD 243] := by
      unfold Nat.ModEq
      rw [show w1 + 243 * M + 243 * M * t = w1 + 243 * (M + M * t) by ring, Nat.add_mul_mod_self_left]
    have := (Nat.ModEq.mul_left (2 ^ h) (hshift.trans hw1a)).trans h3
    unfold Nat.ModEq at this
    rw [this]
  · have hshift : w1 + 243 * M + 243 * M * t ≡ w1 [MOD M] := by
      unfold Nat.ModEq
      rw [show w1 + 243 * M + 243 * M * t = w1 + M * (243 + 243 * t) by ring, Nat.add_mul_mod_self_left]
    have := Nat.ModEq.add_right 1 ((Nat.ModEq.mul_left (3 ^ (h + 2)) (hshift.trans hw1b)).trans h2)
    unfold Nat.ModEq at this
    rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- Statement 2 of the part: for every height `h` and every finite clock `L` there is a positive
CRT ray of `w` on which the `L+1` forward nodes after `N = 3^(h+2) w - 1` (reached from `9B-1` in
`h+4` steps) all exceed `B` and avoid both gate residues. -/
theorem height_only_clock_obstruction (h L : ℕ) : ∃ w0, 0 < w0 ∧ ∀ t, ∃ k,
    243 * k + 17 = 2 ^ h * (w0 + 243 * 2 ^ (L + 5) * t) ∧
    (2 ^ (h + 4) * (w0 + 243 * 2 ^ (L + 5) * t) - 2) / 27 = 10 + 144 * k ∧
    ∀ i, 1 ≤ i → i ≤ L + 1 →
      10 + 144 * k < shortcutStep^[h + 4 + i] (89 + 1296 * k) ∧
      shortcutStep^[h + 4 + i] (89 + 1296 * k) % 16 = 15 ∧
      shortcutStep^[h + 4 + i] (89 + 1296 * k) % 144 ≠ 10 ∧
      shortcutStep^[h + 4 + i] (89 + 1296 * k) % 1296 ≠ 89 := by
  obtain ⟨w0, hw0, hray⟩ := ray_exists h L
  refine ⟨w0, hw0, fun t => ?_⟩
  obtain ⟨h243, hM⟩ := hray t
  generalize hwd : w0 + 243 * 2 ^ (L + 5) * t = w at *
  have hwpos : 0 < w := by rw [← hwd]; omega
  have hX : 243 * (2 ^ h * w / 243) + 17 = 2 ^ h * w := by omega
  obtain ⟨b, hb⟩ : ∃ b, 3 ^ (h + 2) * w + 1 = 2 ^ (L + 5) * b :=
    ⟨(3 ^ (h + 2) * w + 1) / 2 ^ (L + 5), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hM)).symm⟩
  exact ⟨2 ^ h * w / 243, hX, B_eq h w _ hX, fun i hi1 hiL => node_clear h L _ w b i hX hwpos hb hi1 hiL⟩

end PostTowerHalvingThreshold
end CollatzConjecture

#print axioms CollatzConjecture.PostTowerHalvingThreshold.halving_threshold
#print axioms CollatzConjecture.PostTowerHalvingThreshold.halving_threshold_paid
#print axioms CollatzConjecture.PostTowerHalvingThreshold.node_clear
#print axioms CollatzConjecture.PostTowerHalvingThreshold.height_only_clock_obstruction
