import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

private theorem depthZeroLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (h : shortcutStep^[j] a = b) : P a ↔ P b := by
  subst b
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem depthZeroOddParent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a : ℕ} (ha : Odd a) : P a ↔ P (3 * a + 1) := by
  have he : Even (3 * a + 1) := Nat.even_iff.mpr (by have h := Nat.odd_iff.mp ha; omega)
  have h : shortcutStep a = shortcutStep (3 * a + 1) := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr ha, he]
  have hpa := hp a
  rw [h] at hpa
  exact hpa.trans (hp (3 * a + 1)).symm

private theorem depthZeroTwoSteps (x : ℕ) : shortcutStep^[2] (1 + 4 * x) = 1 + 3 * x := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
    show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]

private theorem depthZeroThreeSteps (q : ℕ) : shortcutStep^[3] (1 + 24 * q) = 27 * q + 2 := by
  rw [show 1 + 24 * q = 1 + 2 ^ 3 * (3 * q) by ring, shortcutIterate_add_pow,
    show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
  ring

private theorem depthZeroPhaseEnter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {q : ℕ} (hq : Odd q)
    (ha : P (1 + 12 * q) ↔ P (9 * (1 + 12 * q) - 1)) :
    P (3 * q) ↔ P (27 * q + 2) := by
  have hleft := depthZeroTwoSteps (3 * q)
  rw [show 4 * (3 * q) = 12 * q by ring, show 1 + 3 * (3 * q) = 3 * (3 * q) + 1 by ring] at hleft
  rw [show 9 * (1 + 12 * q) - 1 = 2 ^ 2 * (27 * q + 2) by omega] at ha
  exact (depthZeroOddParent hp ((by decide : Odd 3).mul hq)).trans
    ((depthZeroLabel hp hleft).symm.trans (ha.trans (depthZeroLabel hp (shortcutFork_halvings 2 _))))

private theorem depthZeroPhaseLeave {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {q : ℕ} (hq : Odd q)
    (hb : P (1 + 24 * q) ↔ P (9 * (1 + 24 * q) - 1)) :
    P (27 * q + 2) ↔ P (9 * q) := by
  rw [show 9 * (1 + 24 * q) - 1 = 2 ^ 3 * (3 * (9 * q) + 1) by omega] at hb
  exact (depthZeroLabel hp (depthZeroThreeSteps q)).symm.trans
    (hb.trans ((depthZeroLabel hp (shortcutFork_halvings 3 _)).trans
      (depthZeroOddParent hp ((by decide : Odd 9).mul hq)).symm))

private theorem depthZeroReplay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k X : ℕ) : P (1 + 4 ^ k * X) ↔ P (1 + 3 ^ k * X) := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    have h := depthZeroTwoSteps (4 ^ k * X)
    rw [show 4 * (4 ^ k * X) = 4 ^ (k + 1) * X by rw [pow_succ]; ring,
      show 3 * (4 ^ k * X) = 4 ^ k * (3 * X) by ring] at h
    rw [show 3 ^ (k + 1) * X = 3 ^ k * (3 * X) by rw [pow_succ]; ring]
    exact (depthZeroLabel hp h).trans (ih (3 * X))

private theorem depthZeroEnd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k e E v : ℕ) (he : e ≤ 1) (hv : Odd v)
    (hlink : P (3 * (3 ^ (k + E) * v)) ↔ P (27 * (3 ^ (k + E) * v) + 2)) :
    P (1 + 4 ^ (k + 2) * (2 ^ e * (3 ^ E * v))) ↔ P (3 * (3 ^ (k + E) * v)) := by
  have h := depthZeroReplay hp (k + 2) (2 ^ e * (3 ^ E * v))
  have hq : Odd (3 ^ (k + E) * v) := ((by decide : Odd 3).pow).mul hv
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · have ho := depthZeroOddParent hp ((by decide : Odd 3).mul hq)
    rw [show 1 + 3 ^ (k + 2) * (2 ^ 0 * (3 ^ E * v)) =
      3 * (3 * (3 ^ (k + E) * v)) + 1 by simp only [pow_add]; ring] at h
    exact h.trans ho.symm
  · have hn : shortcutStep^[1] (1 + 2 ^ 1 * (3 ^ (k + 2) * (3 ^ E * v))) =
        27 * (3 ^ (k + E) * v) + 2 := by
      rw [shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
        show shortcutSlope 1 1 = 3 by decide]
      simp only [pow_add]
      ring
    rw [show 3 ^ (k + 2) * (2 ^ 1 * (3 ^ E * v)) = 2 ^ 1 * (3 ^ (k + 2) * (3 ^ E * v)) by ring] at h
    exact h.trans ((depthZeroLabel hp hn).trans hlink.symm)

/-- Enter the highest phase using only its lower comparison. The upper comparison is used strictly below it. -/
theorem triplingMixedPositiveEndpointsWithTightBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b j k e e' E E' v : ℕ} (hj : 0 < j) (hk : 0 < k)
    (he : e ≤ 1) (he' : e' ≤ 1) (hv : Odd v)
    (hlarge : 1048576 * (1 + 12 * (3 ^ max (k + E) (j + E') * v)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 4 ^ (k + 2) * (2 ^ e * (3 ^ E * v))) ↔
      P (1 + 4 ^ (j + 2) * (2 ^ e' * (3 ^ E' * v))) := by
  let J := max (k + E) (j + E')
  have hlink (i : ℕ) (hi : 0 < i) (hiJ : i ≤ J) :
      (P (3 * (3 ^ i * v)) ↔ P (27 * (3 ^ i * v) + 2)) ∧
        (i < J → (P (27 * (3 ^ i * v) + 2) ↔ P (9 * (3 ^ i * v)))) := by
    let q := 3 ^ i * v
    have hOdd : Odd q := ((by decide : Odd 3).pow).mul hv
    have hq3 : 3 ∣ q := by
      have hdiv := pow_dvd_pow (3 : ℕ) (show 1 ≤ i by omega)
      exact dvd_mul_of_dvd_left (by simpa using hdiv) v
    have hqm : q % 3 = 0 := Nat.mod_eq_zero_of_dvd hq3
    have hqs : q ≤ 3 ^ J * v := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) hiJ)
    have hs12 : 1 + 12 * q ≤ 1 + 12 * (3 ^ J * v) := Nat.add_le_add_left (Nat.mul_le_mul_left 12 hqs) 1
    have hc12 := ((hW.2.1 (1 + 12 * q)).trans (Nat.mul_le_mul_left 1048576 hs12)).trans_lt hlarge
    refine ⟨depthZeroPhaseEnter hp hOdd (hbelow _ (by omega) (by omega) hc12), ?_⟩
    intro hiJ'
    have h3 : 3 * q ≤ 3 ^ J * v := by
      dsimp only [q]
      rw [← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) hiJ')
    have hs24 : 1 + 24 * q ≤ 1 + 12 * (3 ^ J * v) := by omega
    have hc24 := ((hW.2.1 (1 + 24 * q)).trans (Nat.mul_le_mul_left 1048576 hs24)).trans_lt hlarge
    exact depthZeroPhaseLeave hp hOdd (hbelow _ (by omega) (by omega) hc24)
  have htop (i : ℕ) (hi : 0 < i) (hiJ : i ≤ J) : P (3 * (3 ^ i * v)) ↔ P (3 * (3 ^ J * v)) := by
    have hchain (r : ℕ) (hr : i + r ≤ J) : P (3 * (3 ^ i * v)) ↔ P (3 * (3 ^ (i + r) * v)) := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hs := hlink (i + r) (by omega) (by omega)
        rw [show 3 * (3 ^ (i + (r + 1)) * v) = 9 * (3 ^ (i + r) * v) by
          rw [show i + (r + 1) = (i + r) + 1 by omega, pow_succ]; ring]
        exact (ih (by omega)).trans (hs.1.trans (hs.2 (by omega)))
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hiJ
    rw [hr]
    exact hchain r (by omega)
  have hkJ : k + E ≤ J := le_max_left _ _
  have hjJ : j + E' ≤ J := le_max_right _ _
  have hl := depthZeroEnd hp k e E v he hv (hlink _ (by omega) hkJ).1
  have hr := depthZeroEnd hp j e' E' v he' hv (hlink _ (by omega) hjJ).1
  exact hl.trans ((htop _ (by omega) hkJ).trans ((htop _ (by omega) hjJ).symm.trans hr.symm))

/-- Two translated positive-cycle phases can be compared under the original budget. -/
theorem triplingMixedPositiveEndpointsWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b j k e e' E E' v : ℕ} (hj : 0 < j) (hk : 0 < k)
    (he : e ≤ 1) (he' : e' ≤ 1) (hv : Odd v)
    (hlarge : 1048576 * (1 + 24 * (3 ^ max (k + E) (j + E') * v)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 4 ^ (k + 2) * (2 ^ e * (3 ^ E * v))) ↔
      P (1 + 4 ^ (j + 2) * (2 ^ e' * (3 ^ E' * v))) :=
  triplingMixedPositiveEndpointsWithTightBudget hp hW hj hk he he' hv (by omega) hbelow

/-- The positive replay can start with independent parity and odd-count excess on each arm. -/
theorem triplingAgreement_of_mixedUpperHalvingEndpoints {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c j k e e' E E' v : ℕ} (hj : 0 < j) (hk : 0 < k)
    (he : e ≤ 1) (he' : e' ≤ 1) (hv : Odd v)
    (hcpos : 0 < c) (hc9 : c % 9 = 1) (hcsmall : W c < W b)
    (hlarge : 1048576 * (1 + 24 * (3 ^ max (k + E) (j + E') * v)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b)
    (hlb : P b ↔ P (1 + 4 ^ (k + 2) * (2 ^ e * (3 ^ E * v))))
    (hlc : P c ↔ P (1 + 4 ^ (j + 2) * (2 ^ e' * (3 ^ E' * v))))
    (hupper : P (9 * c - 1) ↔ P (9 * b - 1)) : P b ↔ P (9 * b - 1) := by
  have hlink := triplingMixedPositiveEndpointsWith hp hW hj hk he he' hv hlarge hbelow
  exact hlb.trans (hlink.trans (hlc.symm.trans ((hbelow c hcpos hc9 hcsmall).trans hupper)))

/-- The largest paid phase is affordable with a uniform upper run of at least 720 halvings. -/
theorem triplingUpperHalving_depthZeroPositiveBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {D J g v b : ℕ} (hD : D ≤ 42) (hg : 720 ≤ g) (hJ : J ≤ g / 2 + 5)
    (hv : 0 < v) (hb : 2 ^ g * v < 3 ^ D * b) :
    1048576 * (1 + 24 * (3 ^ J * v)) < W b := by
  let K := g / 2
  have hK : 360 ≤ K := by dsimp [K]; omega
  have hpow : 2 ^ 120 * 3 ^ K ≤ 4 ^ K := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hK
    have hab : 2 ^ 120 * 3 ^ 360 ≤ (4 : ℕ) ^ 360 := by
      rw [show 360 = 3 * 120 by decide]
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    rw [hr, pow_add, pow_add]
    calc
      _ = (2 ^ 120 * 3 ^ 360) * 3 ^ r := by rw [mul_assoc]
      _ ≤ 4 ^ 360 * 4 ^ r := Nat.mul_le_mul hab (Nat.pow_le_pow_left (by decide) r)
  have hq : 0 < 3 ^ J * v := by positivity
  have h25 : 1 + 24 * (3 ^ J * v) ≤ 25 * (3 ^ J * v) := by omega
  have hDpow : 3 ^ D ≤ (3 : ℕ) ^ 42 := Nat.pow_le_pow_right (by decide) hD
  have hJpow : 3 ^ J ≤ (3 : ℕ) ^ (K + 5) := Nat.pow_le_pow_right (by decide) hJ
  have hKpow : 4 ^ K ≤ 2 ^ g := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [K]; omega)
  have hconstant : 1048576 * 25 * 3 ^ 42 * 3 ^ 5 ≤ (2 : ℕ) ^ 120 := by decide
  have hl : 3 ^ D * (1048576 * (1 + 24 * (3 ^ J * v))) < 3 ^ D * b := by
    calc
      _ ≤ 3 ^ D * (1048576 * (25 * (3 ^ J * v))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h25)
      _ = (1048576 * 25 * 3 ^ D) * (3 ^ J * v) := by ring
      _ ≤ (1048576 * 25 * 3 ^ 42) * (3 ^ (K + 5) * v) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hDpow) (Nat.mul_le_mul_right _ hJpow)
      _ = (1048576 * 25 * 3 ^ 42 * 3 ^ 5) * (3 ^ K * v) := by rw [pow_add]; ring
      _ ≤ (2 ^ 120 * 3 ^ K) * v := by
        simpa only [mul_assoc] using Nat.mul_le_mul_right (3 ^ K * v) hconstant
      _ ≤ 2 ^ g * v := Nat.mul_le_mul_right _ (hpow.trans hKpow)
      _ < 3 ^ D * b := hb
  exact (Nat.lt_of_mul_lt_mul_left hl).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

/-- The depth-zero helper fits the global budget even when it is charged. -/
theorem triplingUpperHalving_depthZeroHelperBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {D L g v b c : ℕ} (hD : D ≤ 42) (hL : 108 ≤ L) (hLg : L ≤ g)
    (hv : 0 < v) (hc : 9 * c = 1 + 2 ^ (g - L) * v) (hb : 2 ^ g * v < 3 ^ D * b) :
    W c < W b := by
  let x := 2 ^ (g - L) * v
  have hx : 0 < x := by dsimp [x]; positivity
  have hfab : 2 ^ L * x = 2 ^ g * v := by
    dsimp [x]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hLg]
  have hDpow : 3 ^ D ≤ (3 : ℕ) ^ 42 := Nat.pow_le_pow_right (by decide) hD
  have hLpow : (2 : ℕ) ^ 108 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  have hconst : 3 ^ 42 * 2097152 ≤ (2 : ℕ) ^ 108 := by decide
  have hsub : 3 ^ D * (9 * (1048576 * c)) < 3 ^ D * b := by
    calc
      _ = 3 ^ D * (1048576 * (9 * c)) := by ring
      _ = 3 ^ D * (1048576 * (1 + x)) := by rw [hc]
      _ ≤ 3 ^ D * (2097152 * x) := Nat.mul_le_mul_left _ (by omega)
      _ = (3 ^ D * 2097152) * x := by ring
      _ ≤ (3 ^ 42 * 2097152) * x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDpow)
      _ ≤ 2 ^ L * x := Nat.mul_le_mul_right _ (hconst.trans hLpow)
      _ < 3 ^ D * b := by rwa [hfab]
  have hl := Nat.lt_of_mul_lt_mul_left hsub
  exact (hW.2.1 c).trans_lt ((show 1048576 * c < b by omega).trans_le
    ((extendedTriplingWeight_ge b).trans (hW.1 b)))

#print axioms triplingAgreement_of_mixedUpperHalvingEndpoints
#print axioms triplingMixedPositiveEndpointsWith
#print axioms triplingMixedPositiveEndpointsWithTightBudget
#print axioms triplingUpperHalving_depthZeroPositiveBudget
#print axioms triplingUpperHalving_depthZeroHelperBudget

end CollatzConjecture
