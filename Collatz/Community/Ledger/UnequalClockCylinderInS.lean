import Mathlib
import Collatz.Community.Ledger.UnequalClockInS
import Collatz.Community.Ledger.UnequalClockCylinder

/-!
# Paid members of the literal `S` in every ternary cylinder (n-4ee0ace044, headline)

For every `s`, `k₀` and every `h ≥ 16s + 480` there is `k ≡ k₀ (mod 3^s)` with
`17 + 243k = 2^h w`, `B = 10 + 144k ∈ S` (row #13203, `HalvingCRT.halving_crt_mem_S`), both
endpoints paid at the least clock `prec h`, and `Q P B` for every `shortcutStep`-invariant
`P` agreeing with `1` below `B`.
-/

namespace CollatzConjecture.UnequalClockCylinderInS

open TriplingMersenneSupport TriplingPositivePoleOriginalRequest
  CollatzConjecture.UnequalClockNonempty

theorem prec_ge (h : ℕ) : h ≤ 2 * HalvingCRT.prec h := by
  have hp := HalvingCRT.prec_spec h
  have h1 : 3 ^ h ≤ 2 ^ (h + HalvingCRT.prec h) := by
    have : 0 < 3 ^ h := by positivity
    omega
  have h2 := Nat.pow_le_pow_left h1 2
  rw [← pow_mul, ← pow_mul] at h2
  have h3 : (2 ^ 3) ^ h ≤ (3 ^ 2) ^ h := Nat.pow_le_pow_left (by norm_num) h
  rw [← pow_mul, ← pow_mul] at h3
  by_contra hlt
  have h4 : 2 ^ ((h + HalvingCRT.prec h) * 2) < 2 ^ (3 * h) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [show 3 ^ (h * 2) = 3 ^ (2 * h) by rw [Nat.mul_comm]] at h2
  omega

theorem big {j h : ℕ} (hh : 8 * j + 400 ≤ h) : 7077924 * 27 * 4 ^ j ≤ 3 ^ (HalvingCRT.prec h / 2) := by
  have hp := prec_ge h
  have a1 : 3 ^ (2 * j + 40) ≤ 3 ^ (HalvingCRT.prec h / 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 3 ^ (2 * j + 40) = 9 ^ j * 12157665459056928801 := by
    rw [pow_add, pow_mul]; norm_num
  have a3 : 4 ^ j ≤ 9 ^ j := Nat.pow_le_pow_left (by norm_num) j
  omega

theorem paid_in_S_cylinder (s k0 h : ℕ) (hh : 230 ≤ h)
    (hbig : 7077924 * 27 * 4 ^ (2 * s + 10) ≤ 3 ^ (HalvingCRT.prec h / 2)) :
    ∃ k w, k % 3 ^ s = k0 % 3 ^ s ∧ 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧ S (10 + 144 * k) ∧
      196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
      196609 * shortcutStep^[h + 4 + HalvingCRT.prec h] (89 + 1296 * k) < 10 + 144 * k ∧
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  obtain ⟨r, hr, hmin, hrh⟩ := UnequalClockSize.least_clock h (by omega)
  have hpr := UnequalClockInS.prec_eq hr hmin
  rw [hpr] at hbig ⊢
  have h49 := UnequalClockWindowMember.r_ge_49 hh hr
  obtain ⟨w0, -, hcyl, h2⟩ := UnequalClockCylinder.exists_w_cyl h r s k0 (by omega)
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * s + 10 := ⟨_, rfl⟩
  rw [← hj] at hbig
  obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ (r + 1) := ⟨_, rfl⟩
  obtain ⟨q3, hq⟩ : ∃ q3, q3 = 3 ^ (s + 5) := ⟨_, rfl⟩
  rw [← hu] at h2
  rw [← hq] at hcyl
  have hu0 : 0 < u := by rw [hu]; positivity
  have hq1 : 1 ≤ q3 := by rw [hq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hq3 : q3 ≤ 2 ^ j := by
    rw [hq, hj, show 2 * s + 10 = 2 * (s + 5) by ring, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have ha : w0 % (u * q3) < u * q3 := Nat.mod_lt _ (by positivity)
  obtain ⟨a, haa⟩ : ∃ a, a = w0 % (u * q3) := ⟨_, rfl⟩
  rw [← haa] at ha
  obtain ⟨w, hwd⟩ : ∃ w, w = a + u * q3 * 2 ^ j := ⟨_, rfl⟩
  have hm : w ≡ w0 [MOD u * q3] := by
    show w % (u * q3) = w0 % (u * q3)
    rw [hwd, Nat.add_mul_mod_self_left, haa, Nat.mod_mod]
  have hmod3 : 2 ^ h * w % q3 = (17 + 243 * k0) % q3 := by
    have := (Nat.ModEq.of_mul_left u hm).mul_left (2 ^ h)
    unfold Nat.ModEq at this; rw [this, hcyl]
  have hmod2 : 3 ^ (h + 2) * w % 2 ^ (r + 1) = 1 + 2 ^ r := by
    have := (Nat.ModEq.of_mul_right q3 hm).mul_left (3 ^ (h + 2))
    unfold Nat.ModEq at this; rw [← hu, this, h2]
  obtain ⟨hd, -⟩ := valuation hmod2
  have hJ : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlow : 2 ^ (r + 1 + j) ≤ w := by
    have e0 : 2 ^ (r + 1 + j) = u * 2 ^ j := by rw [hu, ← pow_add]
    rw [e0, hwd]
    have : u * 2 ^ j ≤ u * q3 * 2 ^ j :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right u (by omega))
    omega
  have hup : w < 2 ^ (r + 1 + j + (j + 1)) := by
    have e0 : 2 ^ (r + 1 + j + (j + 1)) = u * 2 ^ j * 2 ^ (j + 1) := by
      rw [hu, ← pow_add, ← pow_add]
    rw [e0, hwd]
    have e1 : u * q3 + u * q3 * 2 ^ j ≤ u * q3 * 2 ^ (j + 1) := by
      generalize u * q3 = X
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left X hJ]
    have e2 : u * q3 * 2 ^ (j + 1) ≤ u * 2 ^ j * 2 ^ (j + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hq3)
    omega
  have hs1 : r + 1 + j < Nat.size w := Nat.lt_size.mpr hlow
  have hs2 : Nat.size w ≤ r + 1 + j + (j + 1) := Nat.size_le.mpr hup
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hlow
  -- the residue of k
  have hsplit : q3 = 243 * 3 ^ s := by rw [hq, pow_add]; ring
  rw [hsplit] at hmod3
  have h243 : 2 ^ h * w % 243 = 17 := by
    have := congrArg (· % 243) hmod3
    simp only [Nat.mod_mod_of_dvd _ (Dvd.intro (3 ^ s) rfl)] at this
    omega
  have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by omega
  have hkmod : (2 ^ h * w) / 243 % 3 ^ s = k0 % 3 ^ s := by
    have e1 : (17 + 243 * ((2 ^ h * w) / 243)) % (243 * 3 ^ s) =
        (17 + 243 * k0) % (243 * 3 ^ s) := by rw [← hk]; exact hmod3
    have e2 : 243 * ((2 ^ h * w) / 243) ≡ 243 * k0 [MOD 243 * 3 ^ s] :=
      Nat.ModEq.add_left_cancel' 17 e1
    exact Nat.ModEq.mul_left_cancel' (by norm_num) e2
  -- the budget
  have budget : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 3 + r / 2) := by
    have b1 : 2 ^ (h - 2 + Nat.size w) ≤ 2 ^ (h + r + 2 * j) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have b2 : 2 ^ (h + r + 2 * j) = 2 ^ (h + r) * 4 ^ j := by rw [pow_add, pow_mul]; norm_num
    have b3 : 3 ^ (h - 3 + r / 2) * 27 = 3 ^ h * 3 ^ (r / 2) := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    have c1 : 2 ^ (h + r) * 4 ^ j ≤ 7077924 * 3 ^ h * 4 ^ j := Nat.mul_le_mul_right _ (by omega)
    have c2 : 27 * (7077924 * 3 ^ h * 4 ^ j) = 3 ^ h * (7077924 * 27 * 4 ^ j) := by ring
    have c3 : 3 ^ h * (7077924 * 27 * 4 ^ j) ≤ 3 ^ h * 3 ^ (r / 2) := Nat.mul_le_mul_left _ hbig
    have c4 : 27 * (2 ^ (h + r) * 4 ^ j) ≤ 27 * 3 ^ (h - 3 + r / 2) := by omega
    have := Nat.le_of_mul_le_mul_left c4 (by norm_num)
    omega
  have mem := HalvingCRT.halving_crt_mem_S hh hk.symm (by omega) (by rw [hpr]; exact budget)
    (by rw [hpr]; exact hd)
  dsimp only at mem
  obtain ⟨hB, -, -, hS⟩ := mem
  rw [hB] at hS
  obtain ⟨p1, p2⟩ := UnequalClockBothPaid.both_paid hh hw hk hr hd
  refine ⟨_, w, hkmod, hw, hk, hS, p1, p2, fun {P} hp below => ?_⟩
  have e : 9 * (10 + 144 * ((2 ^ h * w) / 243)) - 1 = 89 + 1296 * ((2 ^ h * w) / 243) := by omega
  rw [e]
  exact (UnequalClockAgreement.paid_agrees hp below (by omega) (Or.inr ⟨p1, by omega⟩)).trans
    (UnequalClockAgreement.paid_agrees hp below (by omega) (Or.inl p2)).symm

/-- **Every ternary cylinder at all large heights**: `h ≥ 16 s + 480`. -/
theorem every_cylinder (s k0 : ℕ) : ∀ h, 16 * s + 480 ≤ h →
    ∃ k w, k % 3 ^ s = k0 % 3 ^ s ∧ 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧ S (10 + 144 * k) ∧
      196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
      196609 * shortcutStep^[h + 4 + HalvingCRT.prec h] (89 + 1296 * k) < 10 + 144 * k ∧
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) :=
  fun h hh => paid_in_S_cylinder s k0 h (by omega) (big (by omega))

end CollatzConjecture.UnequalClockCylinderInS
