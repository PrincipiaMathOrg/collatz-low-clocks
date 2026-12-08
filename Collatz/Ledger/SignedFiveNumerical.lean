import Collatz.Ledger.SignedFiveAdaptive
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.GapTwoTernaryCenter

namespace CollatzConjecture

open Function

private theorem fiveNumerical_endpoint {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a b n : ℕ}
    (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Repeated ternary-center comparisons spend powers of three while preserving
a bound on the bases at the final ternary depths. -/
theorem shortcutInvariant_gapTwo_of_ternaryBudget {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {s u L : ℕ} (hs : 0 < s) (hu : 0 < u)
    (hbudget : 2 * (8 ^ s * u ^ 2) ≤ L ^ 2)
    (hbelow : ∀ w < L, w % 3 = 2 → (P w ↔ P (9 * w + 2))) :
    P (3 ^ s * u - 1) ↔ P (9 * (3 ^ s * u - 1) + 2) := by
  induction s using Nat.strong_induction_on generalizing u with
  | ind s ih =>
    by_cases hlow : s < 4
    · have hnum : (9 : ℕ) ^ s ≤ 2 * 8 ^ s := by interval_cases s <;> decide
      have hsq : (3 ^ s * u) ^ 2 ≤ L ^ 2 := by
        calc
          _ = 9 ^ s * u ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm s 2, pow_mul]; rfl
          _ ≤ 2 * (8 ^ s * u ^ 2) := by
            simpa only [mul_assoc] using Nat.mul_le_mul_right (u ^ 2) hnum
          _ ≤ _ := hbudget
      have hl : 3 ^ s * u ≤ L := by
        by_contra! hlt
        exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left hlt (by decide))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      simp only [Nat.succ_eq_add_one] at hl ⊢
      have hd : 3 ∣ (3 : ℕ) ^ (j + 1) * u := by
        rw [pow_succ', mul_assoc]
        exact dvd_mul_right 3 _
      have hm := Nat.mod_eq_zero_of_dvd hd
      have hpos : 0 < 3 ^ (j + 1) * u := by positivity
      exact hbelow _ (by omega) (by omega)
    · let d := s - 4
      have hsd : s = d + 4 := by dsimp only [d]; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 3 ^ d * u ≠ 0 by positivity)
      have hform (e a C : ℕ) (hC : 0 < C) (ha : 3 ^ e * a = C) :
          3 ^ (d + e) * (a * u) - 1 = (C - 1) + C * k := by
        rw [show 3 ^ (d + e) * (a * u) = (3 ^ e * a) * (3 ^ d * u) by rw [pow_add]; ring,
          ha, hk, Nat.succ_eq_add_one, mul_add, mul_one]
        omega
      have hpay (e a : ℕ) (he : 8 ^ e * a ^ 2 ≤ 8 ^ 4) :
          2 * (8 ^ (d + e) * (a * u) ^ 2) ≤ L ^ 2 := by
        calc
          _ = 2 * ((8 ^ d * u ^ 2) * (8 ^ e * a ^ 2)) := by rw [pow_add]; ring
          _ ≤ 2 * ((8 ^ d * u ^ 2) * 8 ^ 4) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ he)
          _ = 2 * (8 ^ s * u ^ 2) := by rw [hsd, pow_add]; ring
          _ ≤ _ := hbudget
      have ha := ih (d + 3) (by omega) (u := 2 * u) (by omega) (by positivity) (hpay 3 2 (by decide))
      have hb := ih (d + 1) (by omega) (u := 16 * u) (by omega) (by positivity) (hpay 1 16 (by decide))
      have hc := ih (d + 2) (by omega) (u := 8 * u) (by omega) (by positivity) (hpay 2 8 (by decide))
      rw [hform 3 2 54 (by decide) (by decide)] at ha
      rw [hform 1 16 48 (by decide) (by decide)] at hb
      rw [hform 2 8 72 (by decide) (by decide)] at hc
      have hz : 3 ^ s * u - 1 = 80 + 81 * k := by
        rw [hsd]
        simpa only [one_mul] using hform 4 1 81 (by decide) (by decide)
      rw [hz]
      obtain ⟨_, _, _, _, _, _, hA, hB, hBA, hCZ⟩ := shortcut_gapTwo_ternaryCenter k
      exact (fiveNumerical_endpoint hp hA).symm.trans (ha.trans
        ((fiveNumerical_endpoint hp hBA).symm.trans (hb.symm.trans
          ((fiveNumerical_endpoint hp hB).trans (hc.trans (fiveNumerical_endpoint hp hCZ))))))

private abbrev fiveNumerical_phase (n t : ℕ) : ℕ := 3 ^ n * t - 1

private theorem fiveNumerical_minusOneReplay {A h k p u : ℕ} (hA : A ≤ 2 ^ h)
    (hT : shortcutStep^[h] (2 ^ h - A) = 3 ^ k - 1) (hS : shortcutSlope h (2 ^ h - A) = 3 ^ k)
    (hp : h ≤ p) (hu : 0 < u) :
    shortcutStep^[p] (2 ^ p * u - A) = fiveNumerical_phase (p - h + k) u := by
  let j := p - h
  let V := 2 ^ j * u
  have hj : p = j + h := by dsimp only [j]; omega
  have hV : 0 < V := by dsimp only [V]; positivity
  have hk : 0 < 3 ^ k := by positivity
  have hF : 2 ^ p * u = 2 ^ h * V := by rw [hj, pow_add]; dsimp only [V]; ring
  have hIn : 2 ^ p * u - A = (2 ^ h - A) + 2 ^ h * (V - 1) := by
    rw [hF]
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hV.ne'
    rw [hv, Nat.succ_eq_add_one, show v + 1 - 1 = v by omega, Nat.mul_add, Nat.mul_one]
    omega
  have hMid : shortcutStep^[h] (2 ^ p * u - A) = 2 ^ j * (3 ^ k * u) - 1 := by
    rw [hIn, shortcutIterate_add_pow, hT, hS,
      show 2 ^ j * (3 ^ k * u) = 3 ^ k * V by dsimp only [V]; ring]
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hV.ne'
    rw [hv, Nat.succ_eq_add_one, show v + 1 - 1 = v by omega, Nat.mul_add, Nat.mul_one]
    omega
  calc
    _ = shortcutStep^[j] (shortcutStep^[h] (2 ^ p * u - A)) := by
      rw [← iterate_add_apply]
      exact congrArg (fun n : ℕ => shortcutStep^[n] (2 ^ p * u - A)) hj
    _ = _ := by
      rw [hMid, adaptive_odd_shift _ _ (by positivity)]
      change 3 ^ j * (3 ^ k * u) - 1 = 3 ^ (j + k) * u - 1
      rw [pow_add, mul_assoc]

private theorem fiveNumerical_upperReplay {A h k p t : ℕ} (hA : 0 < A) (hM : A ≤ 2 ^ p * t)
    (hB : 9 * A - 2 ≤ 2 ^ h)
    (hT : shortcutStep^[h] (2 ^ h - (9 * A - 2)) = 3 ^ k - 1)
    (hS : shortcutSlope h (2 ^ h - (9 * A - 2)) = 3 ^ k)
    (hp : h ≤ p) (ht : 0 < t) :
    shortcutStep^[p] (9 * (2 ^ p * t - A) + 2) = fiveNumerical_phase (p - h + k + 2) t := by
  rw [show 9 * (2 ^ p * t - A) + 2 = 2 ^ p * (9 * t) - (9 * A - 2) by
    rw [show 2 ^ p * (9 * t) = 9 * (2 ^ p * t) by ring]
    omega, fiveNumerical_minusOneReplay hB hT hS hp (by positivity)]
  dsimp only [fiveNumerical_phase]
  rw [show (3 : ℕ) ^ (p - h + k + 2) = 3 ^ (p - h + k) * 9 by
    simp only [pow_add, show (3 : ℕ) ^ 2 = 9 by decide], mul_assoc]

private theorem fiveNumerical_phaseStep {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {H t i : ℕ} (hto : Odd t) (hunit : ¬ 3 ∣ t) (hi : 7 ≤ i) (hcap : i + 6 ≤ H)
    (hbelow : ∀ a < 2 ^ H * t - 5, a % 3 = 2 → (P a ↔ P (9 * a + 2))) :
    P (fiveNumerical_phase i t) ↔ P (fiveNumerical_phase (i + 1) t) := by
  have ht : 0 < t := by have := Nat.odd_iff.mp hto; omega
  have hfree {j : ℕ} (h : (3 ^ j * t) % 4 = 3) :
      P (fiveNumerical_phase j t) ↔ P (fiveNumerical_phase (j + 1) t) := by
    simpa only [fiveNumerical_phase, pow_succ', mul_assoc] using adaptive_free_phase hp h
  by_cases h4 : (3 ^ i * t) % 4 = 3
  · exact hfree h4
  have hodd : Odd (3 ^ i * t) := ((by decide : Odd (3 : ℕ)).pow).mul hto
  have h4' : (3 ^ i * t) % 4 = 1 := by have := Nat.odd_iff.mp hodd; omega
  let D := 2 ^ i * t
  have hD : 128 ≤ D := by
    dsimp only [D]
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hi).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ i) (show 1 ≤ t by omega))
  have hD3 : D % 3 ≠ 0 := by
    intro h
    apply hunit
    have hd : 3 ∣ 2 ^ i * t := Nat.dvd_of_mod_eq_zero h
    exact (Nat.prime_three.dvd_mul.mp hd).resolve_left fun hpow =>
      (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hpow)
  have hscale {p : ℕ} (h : p ≤ H) : 2 ^ p * t ≤ 2 ^ H * t :=
    Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide) h)
  by_cases hv : D % 3 = 1
  · let p := i + 2
    let a := 2 ^ p * t - 2
    have hF : 2 ^ p * t = 4 * D := by dsimp only [p, D]; rw [pow_add]; ring
    have hcost : 8 * D ≤ 2 ^ H * t := by
      have hh := hscale (show i + 3 ≤ H by omega)
      rwa [pow_add, show (2 : ℕ) ^ i * 2 ^ 3 * t = 8 * D by dsimp only [D]; ring] at hh
    have hA : a < 2 ^ H * t - 5 := by dsimp only [a]; omega
    have hA3 : a % 3 = 2 := by dsimp only [a]; omega
    have hL := fiveNumerical_minusOneReplay (A := 2) (h := 1) (k := 0) (p := p) (u := t)
      (by decide) (by decide) (by decide) (by dsimp only [p]; omega) ht
    have hR := fiveNumerical_upperReplay (A := 2) (h := 4) (k := 0) (p := p) (t := t)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by dsimp only [p]; omega) ht
    rw [show p - 1 + 0 = i + 1 by dsimp only [p]; omega] at hL
    rw [show p - 4 + 0 + 2 = i by dsimp only [p]; omega] at hR
    exact (fiveNumerical_endpoint hp hR).symm.trans
      ((hbelow a hA hA3).symm.trans (fiveNumerical_endpoint hp hL))
  · let p := i + 6
    let a := 2 ^ p * t - 12
    have hF : 2 ^ p * t = 64 * D := by dsimp only [p, D]; rw [pow_add]; ring
    have hcost : 2 ^ p * t ≤ 2 ^ H * t := hscale hcap
    have hA : a < 2 ^ H * t - 5 := by dsimp only [a]; omega
    have hA3 : a % 3 = 2 := by dsimp only [a]; omega
    have hL := fiveNumerical_minusOneReplay (A := 12) (h := 5) (k := 1) (p := p) (u := t)
      (by decide) (by decide) (by decide) (by dsimp only [p]; omega) ht
    have hR := fiveNumerical_upperReplay (A := 12) (h := 13) (k := 4) (p := p) (t := t)
      (by decide) (by omega) (by decide)
      (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff]) (by dsimp only [p]; omega) ht
    rw [show p - 5 + 1 = i + 2 by dsimp only [p]; omega] at hL
    rw [show p - 13 + 4 + 2 = i - 1 by dsimp only [p]; omega] at hR
    have hprev : (3 ^ (i - 1) * t) % 4 = 3 := by
      have he : (3 : ℕ) ^ i * t = 3 * (3 ^ (i - 1) * t) := by
        rw (occs := .pos [1]) [show i = (i - 1) + 1 by omega]
        rw [pow_succ', mul_assoc]
      omega
    have hnext : (3 ^ (i + 1) * t) % 4 = 3 := by rw [pow_succ', mul_assoc]; omega
    have ha' := (fiveNumerical_endpoint hp hR).symm.trans
      ((hbelow a hA hA3).symm.trans (fiveNumerical_endpoint hp hL))
    have hprev' := hfree hprev
    rw [show i - 1 + 1 = i by omega] at hprev'
    exact hprev'.symm.trans (ha'.trans (hfree hnext).symm)

private theorem fiveNumerical_phaseJoin {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {H t j : ℕ} (hto : Odd t) (hH : 24 ≤ H) (hM3 : (2 ^ H * t) % 3 = 1)
    (hj : 7 ≤ j) (hjH : j + 5 ≤ H)
    (hbelow : ∀ a < 2 ^ H * t - 5, a % 3 = 2 → (P a ↔ P (9 * a + 2))) :
    P (fiveNumerical_phase j t) ↔ P (fiveNumerical_phase (H - 4) t) := by
  have ht : 0 < t := by have := Nat.odd_iff.mp hto; omega
  have hunit : ¬ 3 ∣ t := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h (2 ^ H))
    omega
  have hM : 24 ≤ 2 ^ H * t := by
    calc
      _ ≤ 2 ^ 24 := by decide
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hH
      _ ≤ _ := by simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ H) (show 1 ≤ t by omega)
  let a := 2 ^ H * t - 11
  have ha := hbelow a (by dsimp only [a]; omega) (by dsimp only [a]; omega)
  have hL := fiveNumerical_minusOneReplay (A := 11) (h := 5) (k := 1) (p := H) (u := t)
    (by decide) (by decide) (by decide) (by omega) ht
  have hR := fiveNumerical_upperReplay (A := 11) (h := 24) (k := 11) (p := H) (t := t)
    (by decide) (by omega) (by decide)
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff]) hH ht
  rw [show H - 5 + 1 = H - 4 by omega] at hL
  rw [show H - 24 + 11 + 2 = H - 11 by omega] at hR
  have htop := (fiveNumerical_endpoint hp hL).symm.trans (ha.trans (fiveNumerical_endpoint hp hR))
  have hchain (lo span : ℕ) (hlo : 7 ≤ lo) (hcap : lo + span + 5 ≤ H) :
      P (fiveNumerical_phase lo t) ↔ P (fiveNumerical_phase (lo + span) t) := by
    induction span with
    | zero => simp
    | succ s ih =>
      exact (ih (by omega)).trans (by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
          fiveNumerical_phaseStep hp hto hunit (i := lo + s) (by omega) (by omega) hbelow)
  have hj' := hchain j (H - 5 - j) hj (by omega)
  have hl' := hchain (H - 11) 6 (by omega) (by omega)
  rw [show j + (H - 5 - j) = H - 5 by omega] at hj'
  rw [show H - 11 + 6 = H - 5 by omega] at hl'
  exact hj'.trans (hl'.symm.trans htop.symm)

set_option maxHeartbeats 650000 in
private theorem fiveNumerical_leftPhase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {H t : ℕ} (hH : 24 ≤ H) (ht : 0 < t)
    (hbelow : ∀ a < 2 ^ H * t - 5, a % 3 = 2 → (P a ↔ P (9 * a + 2))) :
    ∃ j, 7 ≤ j ∧ j + 5 ≤ H ∧ (P (2 ^ H * t - 5) ↔ P (fiveNumerical_phase j t)) := by
  let q := H / 3 - 2
  let r := H % 3
  let M := 2 ^ H * t
  let N := 3 ^ (2 * q + 4) * t
  let V := 3 ^ (2 * q + 3) * t
  have hq : 6 ≤ q := by dsimp only [q]; omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp only [r]; omega
  have hf : H = 3 * q + 6 + r := by dsimp only [q, r]; omega
  have hMr : M = 2 ^ (3 * (q + 2)) * (2 ^ r * t) := by
    dsimp only [M]
    rw [hf, show 3 * q + 6 = 3 * (q + 2) by omega, pow_add, mul_assoc]
  have hMv : M = 64 * (8 ^ q * t) * 2 ^ r := by
    dsimp only [M]
    rw [hf, pow_add, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide,
      show (2 : ℕ) ^ 6 = 64 by decide]
    ring
  have hM : 24 ≤ M := by
    calc
      _ ≤ 2 ^ 24 := by decide
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hH
      _ ≤ _ := by simpa only [mul_one, M] using Nat.mul_le_mul_left (2 ^ H) (show 1 ≤ t by omega)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hNV : N = 3 * V := by
    dsimp only [N, V]
    rw [show 2 * q + 4 = (2 * q + 3) + 1 by omega, pow_succ', mul_assoc]
  have hcut (s u : ℕ) (hs : 0 < s) (hu : 0 < u) (hB : M ^ 2 = 32 * (8 ^ s * u ^ 2)) :
      P (3 ^ s * u - 1) ↔ P (9 * (3 ^ s * u - 1) + 2) := by
    have hsq : M ^ 2 ≤ 4 * (M - 5) ^ 2 := by
      simpa only [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using
        Nat.pow_le_pow_left (show M ≤ 2 * (M - 5) by omega) 2
    exact shortcutInvariant_gapTwo_of_ternaryBudget hp (L := M - 5) hs hu (by omega) hbelow
  have hBase : shortcutStep^[3 * (q + 2)] (M - 5) = 2 ^ r * N - 5 := by
    rw [hMr, shortcut_signedFive_periods_of_positive (by omega) (by positivity)]
    dsimp only [N]
    rw [show 2 * (q + 2) = 2 * q + 4 by omega]
    congr 1
    ring
  have hLeft : P (M - 5) ↔ P (shortcutStep^[r] (2 ^ r * N - 5)) :=
    (fiveNumerical_endpoint hp hBase).trans (fiveNumerical_endpoint hp rfl)
  have hPow : (8 : ℕ) ^ (2 * q) = (8 ^ q) ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
  rcases hr with hr | hr | hr
  · have hcmp := hcut (2 * q + 1) (4 * t) (by omega) (by positivity) (by
      rw [hMv, hr, pow_zero, mul_one, pow_add, hPow]
      ring)
    let U := 3 ^ (2 * q + 1) * t
    let a := 4 * U - 1
    have hU : 0 < U := by dsimp only [U]; positivity
    have hNU : N = 27 * U := by
      dsimp only [N, U]
      rw [show 2 * q + 4 = (2 * q + 1) + 3 by omega, pow_add]
      ring
    have hA : 3 ^ (2 * q + 1) * (4 * t) - 1 = a := by dsimp only [U, a]; ring_nf
    rw [hA] at hcmp
    have hAleft : shortcutStep^[2] a = fiveNumerical_phase (2 * q + 3) t := by
      rw [show a = 2 ^ 2 * U - 1 by rfl, adaptive_odd_shift _ _ hU]
      dsimp only [fiveNumerical_phase, U]
      rw [show 2 * q + 3 = (2 * q + 1) + 2 by omega, pow_add]
      ring_nf
    have hAright : shortcutStep^[2] (9 * a + 2) = N - 5 := by
      rw [show 9 * a + 2 = 1 + 2 ^ 2 * (9 * U - 2) by dsimp only [a]; omega,
        shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
        show shortcutSlope 2 1 = 3 by decide, hNU]
      omega
    simp only [hr, pow_zero, one_mul, iterate_zero, id_eq] at hLeft
    exact ⟨2 * q + 3, by omega, by omega, hLeft.trans
      ((fiveNumerical_endpoint hp hAright).symm.trans (hcmp.symm.trans (fiveNumerical_endpoint hp hAleft)))⟩
  · have hcmp := hcut (2 * q + 3) t (by omega) ht (by
      rw [hMv, hr, pow_add, hPow]
      ring)
    have hfirst : shortcutStep^[1] (2 * N - 5) = 3 * N - 7 := by
      rw [show 2 * N - 5 = 1 + 2 ^ 1 * (N - 3) by omega, shortcutIterate_add_pow,
        show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide]
      omega
    rw [hr, show (2 : ℕ) ^ 1 = 2 by decide, hfirst, hNV] at hLeft
    have hForm : 3 * (3 * V) - 7 = 9 * (V - 1) + 2 := by omega
    rw [hForm] at hLeft
    exact ⟨2 * q + 3, by omega, by omega, hLeft.trans hcmp.symm⟩
  · have hcmp := hcut (2 * q + 3) (2 * t) (by omega) (by positivity) (by
      rw [hMv, hr, pow_add, hPow]
      ring)
    let a := 2 * V - 1
    have hForm : 3 ^ (2 * q + 3) * (2 * t) - 1 = a := by dsimp only [a, V]; ring_nf
    rw [hForm] at hcmp
    have hAleft : shortcutStep^[1] a = fiveNumerical_phase (2 * q + 4) t := by
      rw [show a = 2 ^ 1 * V - 1 by rfl, adaptive_odd_shift _ _ hV]
      change 3 * V - 1 = N - 1
      rw [hNV]
    have hAright : shortcutStep^[1] (9 * a + 2) = 9 * N - 10 := by
      rw [show 9 * a + 2 = 1 + 2 ^ 1 * (9 * V - 4) by dsimp only [a]; omega,
        shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
        show shortcutSlope 1 1 = 3 by decide, hNV]
      omega
    have hfirst : shortcutStep^[2] (4 * N - 5) = 9 * N - 10 := by
      rw [show 4 * N - 5 = 3 + 2 ^ 2 * (N - 2) by omega, shortcutIterate_add_pow,
        show shortcutStep^[2] 3 = 8 by decide, show shortcutSlope 2 3 = 9 by decide]
      omega
    rw [hr, show (2 : ℕ) ^ 2 = 4 by decide, hfirst] at hLeft
    exact ⟨2 * q + 4, by omega, by omega, hLeft.trans
      ((fiveNumerical_endpoint hp hAright).symm.trans (hcmp.symm.trans (fiveNumerical_endpoint hp hAleft)))⟩

/-- Every deep comparison centered at minus five follows from strictly
smaller admissible bases in numerical order. -/
theorem shortcutInvariant_gapTwo_of_deepMinusFive {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {m : ℕ} (hm : m % 3 = 2) (hd : 2 ^ 24 ∣ m + 5)
    (hbelow : ∀ a < m, a % 3 = 2 → (P a ↔ P (9 * a + 2))) : P m ↔ P (9 * m + 2) := by
  obtain ⟨H, t, hfac, hto⟩ := adaptive_exists_odd_part (m + 5) (by positivity)
  have hH : 24 ≤ H := by
    by_contra! h
    exact adaptive_not_dvd_of_short h hto (hfac ▸ hd)
  clear hd
  have ht : 0 < t := by have := Nat.odd_iff.mp hto; omega
  have hM : m = 2 ^ H * t - 5 := by omega
  have hmod : (2 ^ H * t) % 3 = 1 := by omega
  have hsub : 5 ≤ 2 ^ H * t := by omega
  rw [hM] at hbelow ⊢
  obtain ⟨j, hj, hjH, hsmall⟩ := fiveNumerical_leftPhase hp hH ht hbelow
  have hlink := fiveNumerical_phaseJoin hp hto hH hmod hj hjH hbelow
  have hR := fiveNumerical_upperReplay (A := 5) (h := 7) (k := 1) (p := H) (t := t)
    (by decide) hsub (by decide) (by decide) (by decide) (by omega) ht
  rw [show H - 7 + 1 + 2 = H - 4 by omega] at hR
  exact hsmall.trans (hlink.trans (fiveNumerical_endpoint hp hR).symm)

#print axioms shortcutInvariant_gapTwo_of_ternaryBudget
#print axioms shortcutInvariant_gapTwo_of_deepMinusFive

end CollatzConjecture
