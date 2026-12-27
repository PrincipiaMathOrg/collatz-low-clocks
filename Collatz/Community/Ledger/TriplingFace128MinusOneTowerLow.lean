import Collatz.Community.Ledger.TriplingFace128IntervalTransport

/-! Face-price −1 tower: every level e ≤ d−8 is paid by the 38-interval alone.
Mathematics from findings note n-1467abffc3 §1 (write-up n-f764755a70). -/
namespace CollatzConjecture.TriplingFace128Audit

theorem towerLow_step (j m : ℕ) (hm : 0 < m) :
    shortcutStep (2^(j+1) * m - 1) = 2^j * (3*m) - 1 := by
  obtain ⟨b, hb⟩ : ∃ b, 2^j * m = b + 1 := ⟨2^j*m - 1, by
    have : 0 < 2^j * m := Nat.mul_pos (Nat.two_pow_pos j) hm
    omega⟩
  have e1 : 2^(j+1) * m - 1 = 2*b + 1 := by
    rw [pow_succ, mul_comm (2^j) 2, mul_assoc, hb]; omega
  have e2 : 2^j * (3*m) - 1 = 3*b + 2 := by
    rw [mul_left_comm, hb]; omega
  rw [e1, e2]
  unfold shortcutStep
  split_ifs with h <;> (try rw [Nat.even_iff] at h) <;> omega

theorem towerLow_iter (k : ℕ) : ∀ (m j : ℕ), 0 < m →
    shortcutStep^[k] (2^(j+k) * m - 1) = 2^j * (3^k * m) - 1 := by
  induction k with
  | zero => intro m j _; simp
  | succ k ih =>
    intro m j hm
    rw [Function.iterate_succ_apply, show j + (k+1) = (j+k) + 1 by omega,
      towerLow_step (j+k) m hm, ih (3*m) j (by omega)]
    congr 2
    ring

theorem towerLow_transport {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) : ∀ n, P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (ih _)

theorem minusOneTower_low_level {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u e : ℕ} (hu : 0 < u) (hde : e + 8 ≤ d)
    (below : TriplingAgreementBelowWith faceRank P (2^d * u)) :
    P (3^(e+2) * u - 1) ↔ P 1 := by
  have hit : shortcutStep^[e+2] (2^(e+2) * u - 1) = 3^(e+2) * u - 1 := by
    have := towerLow_iter (e+2) u 0 hu
    simpa using this
  rw [← hit, ← towerLow_transport hp (e+2)]
  have h4 : 4 ≤ 2^(e+2) := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(e+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : 2^(e+2) ≤ 2^(e+2) * u := Nat.le_mul_of_pos_right _ hu
  have pos : 0 < 2^(e+2) * u - 1 := by omega
  have hdiv : 128 ∣ 2^d * u := by
    apply Dvd.dvd.mul_right
    have : (128:ℕ) = 2^7 := by norm_num
    rw [this]; exact pow_dvd_pow 2 (by omega)
  have hface : faceRank (2^d * u) = 2^d * u := by
    unfold faceRank; rw [if_pos hdiv]
  have h64 : 64 ≤ 2^(d-(e+2)) := by
    calc 64 = 2^6 := by norm_num
      _ ≤ 2^(d-(e+2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : 2^d * u = (2^(e+2) * u) * 2^(d-(e+2)) := by
    rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hmul := Nat.mul_le_mul_left (2^(e+2) * u) h64
  have fee : 38 * (2^(e+2) * u - 1) < faceRank (2^d * u) := by
    rw [hface, hsplit]; omega
  exact interval hp below pos fee

#print axioms minusOneTower_low_level
end CollatzConjecture.TriplingFace128Audit
