import Collatz.Ledger.TriplingJointRank

namespace CollatzConjecture

open Function

private theorem minusSeventeenLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (h : shortcutStep^[j] a = b) : P a ↔ P b := by
  subst b
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem minusSeventeenAffine (j a u x v stride k : ℕ)
    (hstride : 2 ^ j * u = stride) (hstart : shortcutStep^[j] a = x)
    (hslope : shortcutSlope j a * u = v) :
    shortcutStep^[j] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, hstart, ← mul_assoc, hslope]

private theorem minusSeventeenAvoid {n d m r : ℕ} (hd : d ∣ m)
    (hne : n % d ≠ r % d) : n % m ≠ r := by
  intro h
  apply hne
  rw [← Nat.mod_mod_of_dvd n hd, h]

private theorem minusSeventeenCompare {P : ℕ → Prop} {W : ℕ → ℕ} {b c : ℕ}
    (hcontract : ∀ x, jointTriplingWeight x = x → x % 16 ≠ 1 → x % 8192 ≠ 2031 →
      x < b → W x < W b)
    (hbelow : ∀ x, 0 < x → x % 9 = 1 → W x < W b → (P x ↔ P (9 * x - 1)))
    (hpos : 0 < c) (h9 : c % 9 = 1) (hsmall : c < b)
    (hbin : c % 8 = 5 ∨ c % 16 = 9 ∨ c % 32 = 12)
    (hplus : c % 4782969 ≠ 1) (hminus : c % 4782969 ≠ 4782952) :
    P c ↔ P (9 * c - 1) := by
  have hbin' : c % 1099511627776 ≠ 0 ∧ c % 1099511627776 ≠ 1099511627775 ∧
      c % 1099511627776 ≠ 1099511627768 ∧ c % 1099511627776 ≠ 1099511627759 ∧
      c % 16 ≠ 1 ∧ c % 8192 ≠ 2031 := by
    rcases hbin with h | h | h
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        apply minusSeventeenAvoid (d := 8) (by decide) <;> rw [h] <;> decide
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        apply minusSeventeenAvoid (d := 16) (by decide) <;> rw [h] <;> decide
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (apply minusSeventeenAvoid (d := 32) (by decide); rw [h]; decide)
        | (rw [← Nat.mod_mod_of_dvd c (show 16 ∣ 32 by decide), h]; decide)
  obtain ⟨h0, h1, h8, h17, h16, h8192⟩ := hbin'
  have hw : jointTriplingWeight c = c := by
    simp [jointTriplingWeight, h0, h1, h8, h17, hplus, hminus]
  exact hbelow c hpos h9 (hcontract c hw h16 h8192 hsmall)

private theorem minusSeventeenOddPart (n : ℕ) (hn : 0 < n) :
    ∃ j s : ℕ, s % 2 = 1 ∧ (n = 4 ^ j * s ∨ n = 4 ^ j * (2 * s)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : n % 4 = 0
    · obtain ⟨j, s, hs, he | he⟩ := ih (n / 4) (by omega) (by omega)
      · refine ⟨j + 1, s, hs, Or.inl ?_⟩
        rw [pow_succ, show 4 ^ j * 4 * s = 4 * (4 ^ j * s) by ring, ← he]
        omega
      · refine ⟨j + 1, s, hs, Or.inr ?_⟩
        rw [pow_succ, show 4 ^ j * 4 * (2 * s) = 4 * (4 ^ j * (2 * s)) by ring, ← he]
        omega
    · by_cases h2 : n % 2 = 1
      · exact ⟨0, n, h2, Or.inl (by simp)⟩
      · exact ⟨0, n / 2, by omega, Or.inr (by simp; omega)⟩

private theorem minusSeventeenReplay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) :
    (P (1 + 4 ^ j * t) ↔ P (1 + 3 ^ j * t)) ∧
    (P (2 + 4 ^ j * t) ↔ P (2 + 3 ^ j * t)) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have h1 := minusSeventeenAffine 2 1 1 1 3 4 (4 ^ j * t)
      (by decide) (by decide) (by decide)
    have h2 := minusSeventeenAffine 2 2 1 2 3 4 (4 ^ j * t)
      (by decide) (by decide) (by decide)
    have h4 : 4 ^ (j + 1) * t = 4 * (4 ^ j * t) := by rw [pow_succ]; ring
    have h3 : 3 ^ (j + 1) * t = 3 ^ j * (3 * t) := by rw [pow_succ]; ring
    rw [h4, h3]
    have hs : 3 * (4 ^ j * t) = 4 ^ j * (3 * t) := by ring
    rw [hs] at h1 h2
    exact ⟨(minusSeventeenLabel hp h1).trans (ih (3 * t)).1,
      (minusSeventeenLabel hp h2).trans (ih (3 * t)).2⟩

private theorem minusSeventeenTerminal {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (hL : L % 2 = 1) :
    ((P (1 + 4 * L) ↔ P (9 * (1 + 4 * L) - 1)) →
      (P (1 + 6 * L) ↔ P (2 + 6 * L))) ∧
    ((P (1 + 8 * L) ↔ P (9 * (1 + 8 * L) - 1)) →
      (P (1 + 9 * L) ↔ P (2 + 9 * L))) := by
  let t := L / 2
  have hLt : L = 1 + 2 * t := by omega
  rw [hLt]
  have l1 := minusSeventeenAffine 2 7 3 17 27 12 t (by decide) (by decide) (by decide)
  have r1 := minusSeventeenAffine 2 8 3 2 3 12 t (by decide) (by decide) (by decide)
  have c1 := minusSeventeenAffine 3 5 1 2 3 8 t (by decide) (by decide) (by decide)
  have q1 := minusSeventeenAffine 3 44 9 17 27 72 t (by decide) (by decide) (by decide)
  have l2 := minusSeventeenAffine 1 10 9 5 9 18 t (by decide) (by decide) (by decide)
  have r2 := minusSeventeenAffine 1 11 9 17 27 18 t (by decide) (by decide) (by decide)
  have c2 := minusSeventeenAffine 4 9 1 17 27 16 t (by decide) (by decide) (by decide)
  have q2 := minusSeventeenAffine 4 80 9 5 9 144 t (by decide) (by decide) (by decide)
  constructor
  · intro h
    rw [show 1 + 4 * (1 + 2 * t) = 5 + 8 * t by omega,
      show 9 * (5 + 8 * t) - 1 = 44 + 72 * t by omega] at h
    rw [show 1 + 6 * (1 + 2 * t) = 7 + 12 * t by omega,
      show 2 + 6 * (1 + 2 * t) = 8 + 12 * t by omega]
    exact (minusSeventeenLabel hp l1).trans ((minusSeventeenLabel hp q1).symm.trans
      (h.symm.trans ((minusSeventeenLabel hp c1).trans (minusSeventeenLabel hp r1).symm)))
  · intro h
    rw [show 1 + 8 * (1 + 2 * t) = 9 + 16 * t by omega,
      show 9 * (9 + 16 * t) - 1 = 80 + 144 * t by omega] at h
    rw [show 1 + 9 * (1 + 2 * t) = 10 + 18 * t by omega,
      show 2 + 9 * (1 + 2 * t) = 11 + 18 * t by omega]
    exact (minusSeventeenLabel hp l2).trans ((minusSeventeenLabel hp q2).symm.trans
      (h.symm.trans ((minusSeventeenLabel hp c2).trans (minusSeventeenLabel hp r2).symm)))

private theorem minusSeventeenAttach {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (ht : P (172 + 4194304 * t) ↔ P (9 * (172 + 4194304 * t) - 1)) :
    P (1 + 19683 * t) ↔ P (9 * (1 + 19683 * t) - 1) := by
  have hl := minusSeventeenAffine 22 172 1 1 19683 4194304 t
    (by decide) (by decide) (by decide)
  have hr := minusSeventeenAffine 22 1547 9 8 177147 37748736 t
    (by decide) (by decide) (by decide)
  rw [show 9 * (172 + 4194304 * t) - 1 = 1547 + 37748736 * t by omega] at ht
  rw [show 9 * (1 + 19683 * t) - 1 = 8 + 177147 * t by omega]
  exact (minusSeventeenLabel hp hl).symm.trans (ht.trans (minusSeventeenLabel hp hr))

set_option maxHeartbeats 900000 in
private theorem minusSeventeenBudget {P : ℕ → Prop} {W : ℕ → ℕ} {b : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hcontract : ∀ x, jointTriplingWeight x = x → x % 16 ≠ 1 → x % 8192 ≠ 2031 →
      x < b → W x < W b)
    (hbelow : ∀ x, 0 < x → x % 9 = 1 → W x < W b → (P x ↔ P (9 * x - 1)))
    (D j s z : ℕ) (hD : D = 4 ∨ D = 8) (hs : s % 2 = 1)
    (hz : z = 32 * D * 4 ^ j * s) (hz81 : z % 81 = 74) (hsize : 2 * z < b) :
    P (1 + D * 3 ^ (j + 2) * s) ↔ P (9 * (1 + D * 3 ^ (j + 2) * s) - 1) := by
  let c := 1 + D * 3 ^ (j + 2) * s
  have hspos : 0 < s := by omega
  have hDpos : 0 < D := by omega
  have hpowers (k : ℕ) : 3 ^ k * s ≤ 4 ^ k * s :=
    Nat.mul_le_mul_right s (Nat.pow_le_pow_left (by decide) _)
  change P c ↔ P (9 * c - 1)
  by_cases hcut : j < 12
  · have hcform : c = 1 + 9 * (D * (3 ^ j * s)) := by dsimp [c]; rw [pow_add]; norm_num; ring
    have hc9 : c % 9 = 1 := by rw [hcform]; omega
    have hzform : z = 32 * (D * (4 ^ j * s)) := by rw [hz]; ring
    have hpz : 0 < D * (4 ^ j * s) := by positivity
    have hcsize : c < b := by
      have := Nat.mul_le_mul_left D (hpowers j)
      omega
    have hL : (3 ^ (j + 2) * s) % 2 = 1 :=
      Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hs))
    have hbin : c % 8 = 5 ∨ c % 16 = 9 ∨ c % 32 = 12 := by
      have hc' : c = 1 + D * (3 ^ (j + 2) * s) := by dsimp [c]; ring
      rw [hc']
      rcases hD with rfl | rfl
      · left; omega
      · right; left; omega
    have hs3 : s % 3 ≠ 0 := by
      intro he
      have hsform : s = 3 * (s / 3) := by omega
      have hzdvd : 3 ∣ z := by
        refine ⟨32 * D * 4 ^ j * (s / 3), ?_⟩
        calc
          z = 32 * D * 4 ^ j * s := hz
          _ = 32 * D * 4 ^ j * (3 * (s / 3)) := congrArg (fun x => 32 * D * 4 ^ j * x) hsform
          _ = _ := by ring
      have h3 := Nat.mod_eq_zero_of_dvd hzdvd
      rw [← Nat.mod_mod_of_dvd z (show 3 ∣ 81 by decide), hz81] at h3
      norm_num at h3
    have hplus : c % 4782969 ≠ 1 := by
      intro hcharge
      have hdiv : 3 ^ 14 ∣ D * 3 ^ (j + 2) * s := by
        refine ⟨c / 4782969, ?_⟩
        change D * 3 ^ (j + 2) * s = 4782969 * (c / 4782969)
        have hdiv' := Nat.mod_add_div c 4782969
        rw [hcharge] at hdiv'
        have hc : c = 1 + D * 3 ^ (j + 2) * s := rfl
        omega
      have hdiv' := (pow_dvd_pow (3 : ℕ) (show j + 2 + 1 ≤ 14 by omega)).trans hdiv
      rw [pow_succ, show D * 3 ^ (j + 2) * s = 3 ^ (j + 2) * (D * s) by ring] at hdiv'
      have h3 : 3 ∣ D * s := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv'
      have hD3 : ¬ 3 ∣ D := by rcases hD with rfl | rfl <;> decide
      exact hs3 (Nat.mod_eq_zero_of_dvd ((Nat.prime_three.dvd_mul.mp h3).resolve_left hD3))
    have hminus : c % 4782969 ≠ 4782952 := by
      cases j with
      | zero =>
        apply minusSeventeenAvoid (d := 81) (by decide)
        have hc' : c = 1 + 9 * D * s := by dsimp [c]; ring
        rcases hD with rfl | rfl
        · have hz' : z = 128 * s := by simpa using hz
          rw [hc']; omega
        · have hz' : z = 256 * s := by simpa using hz
          rw [hc']; omega
      | succ j =>
        apply minusSeventeenAvoid (d := 27) (by decide)
        have hc' : c = 1 + 27 * (D * 3 ^ j * s) := by
          dsimp [c]
          rw [show j + 1 + 2 = j + 3 by omega, pow_add]
          norm_num
          ring
        rw [hc']; omega
    exact minusSeventeenCompare hcontract hbelow (by dsimp [c]; omega) hc9 hcsize
      hbin hplus hminus
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 12 ≤ j by omega)
    let t := D * 3 ^ (r + 5) * s
    let d := 172 + 4194304 * t
    have htf : t = 243 * (D * (3 ^ r * s)) := by dsimp [t]; rw [pow_add]; norm_num; ring
    have hcf : c = 1 + 19683 * t := by
      dsimp [c, t]
      rw [hr, show 12 + r + 2 = 9 + (r + 5) by omega, pow_add]
      simp only [show (3 : ℕ) ^ 9 = 19683 by decide]
      ring
    have hz' : z = 536870912 * (D * (4 ^ r * s)) := by
      rw [hz, hr, pow_add]
      simp only [show (4 : ℕ) ^ 12 = 16777216 by decide]
      ring
    have hdp : d = 172 + 1019215872 * (D * (3 ^ r * s)) := by
      change 172 + 4194304 * t = _
      rw [htf]
      ring
    have hds : d < b := by
      have hp := Nat.mul_le_mul_left D (hpowers r)
      have hpos : 0 < D * (4 ^ r * s) := by positivity
      omega
    have hdt : d % 81 = 10 := by rw [hdp]; omega
    have hd9 : d % 9 = 1 := by rw [hdp]; omega
    have hd32 : d % 32 = 12 := by rw [hdp]; omega
    have hdc := minusSeventeenCompare hcontract hbelow (c := d) (by dsimp [d]; omega)
      hd9 hds (Or.inr (Or.inr hd32))
      (minusSeventeenAvoid (d := 81) (by decide) (by rw [hdt]; decide))
      (minusSeventeenAvoid (d := 81) (by decide) (by rw [hdt]; decide))
    rw [hcf]
    exact minusSeventeenAttach hp t hdc

/-- The depth-eleven exit near −17 under any induction weight that strictly orders its
    smaller, qualified helpers below the target. -/
theorem triplingAgreement_of_minusSeventeenExit_of_contraction {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : b % 2359296 = 718831)
    (hcontract : ∀ x, jointTriplingWeight x = x → x % 16 ≠ 1 → x % 8192 ≠ 2031 →
      x < b → W x < W b)
    (hbelow : ∀ x, 0 < x → x % 9 = 1 → W x < W b → (P x ↔ P (9 * x - 1))) :
    P b ↔ P (9 * b - 1) := by
  let k := b / 2359296
  let z := 255872 + 839808 * k
  have hb' : b = 718831 + 2359296 * k := by
    dsimp [k]
    have h := Nat.mod_add_div b 2359296
    omega
  have hz81 : z % 81 = 74 := by dsimp [z]; omega
  have hzsize : 2 * z < b := by rw [hb']; dsimp [z]; omega
  have htz : z = 128 * (1999 + 6561 * k) := by dsimp [z]; omega
  have hleft := minusSeventeenAffine 12 718831 576 383810 1259712 2359296 k
    (by decide) (by decide) (by decide)
  have hright := minusSeventeenAffine 12 6469478 5184 127937 419904 21233664 k
    (by decide) (by decide) (by decide)
  have hl := minusSeventeenAffine 1 255873 419904 383810 1259712 839808 k
    (by decide) (by decide) (by decide)
  have hr := minusSeventeenAffine 1 255874 419904 127937 419904 839808 k
    (by decide) (by decide) (by decide)
  have hjoinl : P b ↔ P (1 + z) := by
    rw [hb', show 1 + z = 255873 + 839808 * k by dsimp [z]; omega]
    exact (minusSeventeenLabel hp hleft).trans (minusSeventeenLabel hp hl).symm
  have hjoinr : P (9 * b - 1) ↔ P (2 + z) := by
    rw [hb', show 9 * (718831 + 2359296 * k) - 1 = 6469478 + 21233664 * k by omega,
      show 2 + z = 255874 + 839808 * k by dsimp [z]; omega]
    exact (minusSeventeenLabel hp hright).trans (minusSeventeenLabel hp hr).symm
  obtain ⟨j, s, hs, he | he⟩ := minusSeventeenOddPart (1999 + 6561 * k) (by omega)
  · have hz' : z = 32 * 4 * 4 ^ j * s := by rw [htz, he]; ring
    have hzj : z = 4 ^ (j + 3) * (2 * s) := by rw [hz', pow_add]; ring
    have hterm : 3 ^ (j + 3) * (2 * s) = 6 * (3 ^ (j + 2) * s) := by
      rw [show j + 3 = j + 2 + 1 by omega, pow_succ]
      ring
    have hL : (3 ^ (j + 2) * s) % 2 = 1 :=
      Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hs))
    have hc := minusSeventeenBudget hp hcontract hbelow 4 j s z (Or.inl rfl) hs hz' hz81 hzsize
    rw [show 1 + 4 * 3 ^ (j + 2) * s = 1 + 4 * (3 ^ (j + 2) * s) by ring] at hc
    have ht := (minusSeventeenTerminal hp hL).1 hc
    have hreplay := minusSeventeenReplay hp (j + 3) (2 * s)
    rw [← hzj, hterm] at hreplay
    exact hjoinl.trans (hreplay.1.trans (ht.trans (hreplay.2.symm.trans hjoinr.symm)))
  · have hz' : z = 32 * 8 * 4 ^ j * s := by rw [htz, he]; ring
    have hzj : z = 4 ^ (j + 4) * s := by rw [hz', pow_add]; ring
    have hterm : 3 ^ (j + 4) * s = 9 * (3 ^ (j + 2) * s) := by
      rw [show j + 4 = j + 2 + 2 by omega, pow_add]
      ring
    have hL : (3 ^ (j + 2) * s) % 2 = 1 :=
      Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hs))
    have hc := minusSeventeenBudget hp hcontract hbelow 8 j s z (Or.inr rfl) hs hz' hz81 hzsize
    rw [show 1 + 8 * 3 ^ (j + 2) * s = 1 + 8 * (3 ^ (j + 2) * s) by ring] at hc
    have ht := (minusSeventeenTerminal hp hL).2 hc
    have hreplay := minusSeventeenReplay hp (j + 4) s
    rw [← hzj, hterm] at hreplay
    exact hjoinl.trans (hreplay.1.trans (ht.trans (hreplay.2.symm.trans hjoinr.symm)))

/-- The original uncharged-helper criterion for the paired return. -/
theorem triplingAgreement_of_minusSeventeenExit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : b % 2359296 = 718831)
    (hbase : b ≤ W b)
    (hweight : ∀ x, jointTriplingWeight x = x → x % 16 ≠ 1 → x % 8192 ≠ 2031 → W x ≤ x)
    (hbelow : ∀ x, 0 < x → x % 9 = 1 → W x < W b → (P x ↔ P (9 * x - 1))) :
    P b ↔ P (9 * b - 1) := by
  exact triplingAgreement_of_minusSeventeenExit_of_contraction hp hb
    (fun x hw h16 h8192 hsmall => (hweight x hw h16 h8192).trans_lt (hsmall.trans_le hbase)) hbelow

#print axioms triplingAgreement_of_minusSeventeenExit_of_contraction
#print axioms triplingAgreement_of_minusSeventeenExit

end CollatzConjecture
