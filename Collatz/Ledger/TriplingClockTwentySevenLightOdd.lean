import Collatz.Ledger.TriplingClockTwentySevenHighOdd

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def triplingPositiveNineteenFlatBase (t k : ℕ) : ℕ :=
  triplingPositiveNineteenBase (k / 2 - 5) (k % 2) t

private theorem clock27NineteenFlatEdge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b t k : ℕ} (ht : Odd t) (hk : 14 ≤ k)
    (hprice : W (triplingPositiveNineteenFlatBase t k) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel t ((k - 1) / 2) ((k - 1) % 2)) ↔
      P (triplingMixedPhaseLabel t (k / 2) (k % 2)) := by
  have h := triplingPositive_nineteenBridge hp (m := k / 2 - 5) (e := k % 2)
    (by omega) (by omega) ht hprice hbelow
  rw [show k / 2 - 5 + 5 = k / 2 by omega, show k / 2 - 5 + 4 + k % 2 = (k - 1) / 2 by omega,
    show 1 - k % 2 = (k - 1) % 2 by omega] at h
  exact h.symm

/-- Each 19/170 comparison joins consecutive flattened positive indices. -/
theorem triplingPositive_nineteenFlatWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b t a z : ℕ} (ht : Odd t) (ha : 13 ≤ a) (haz : a ≤ z)
    (hprice : ∀ k, a < k → k ≤ z → W (triplingPositiveNineteenFlatBase t k) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel t (a / 2) (a % 2)) ↔ P (triplingMixedPhaseLabel t (z / 2) (z % 2)) := by
  let Q (k : ℕ) := P (triplingMixedPhaseLabel t (k / 2) (k % 2))
  have hpath (n : ℕ) (hn : a + n ≤ z) : Q a ↔ Q (a + n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := clock27NineteenFlatEdge hp ht (k := a + n + 1) (by omega)
        (hprice _ (by omega) (by omega)) hbelow
      rw [show a + n + 1 - 1 = a + n by omega] at h
      exact (ih (by omega)).trans h
  simpa only [Nat.add_sub_of_le haz, Q] using hpath (z - a) (by omega)

private theorem clock27AvoidResidue {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  exact hr ((Nat.mod_mod_of_dvd c hm).symm.trans (congrArg (· % n) he))

private theorem clock27LightRank {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 3 ∨ c % 16 = 4)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c ≤ c := by
  have avoid {m r : ℕ} (hm : 16 ∣ m) (hr : r % 16 ≠ 3 ∧ r % 16 ≠ 4) : c % m ≠ r := by
    apply clock27AvoidResidue hm
    rcases h16 with h | h
    · rw [h]; exact hr.1.symm
    · rw [h]; exact hr.2.symm
  have h0 : c % 1099511627776 ≠ 0 := avoid (by decide) (by decide)
  have h8 : c % 1099511627776 ≠ 1099511627768 := avoid (by decide) (by decide)
  have hb1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hb17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := avoid (by decide) (by decide)
  have h16' : c % 16 ≠ 1 := by rcases h16 with h | h <;> rw [h] <;> decide
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)]
    rcases h16 with h | h <;> rw [h] <;> decide
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h0, h8, hb1, hb17, h16', h13, h1, h17, ite_false, one_mul]
  exact hW.2.2 c he (Or.inl h4) h18

private theorem clock27LightShapeResidue {c v n A B r : ℕ} (hv : v % 2187 = 1540)
    (hshape : 2 ^ n * c = 2 ^ n * A + B * (v + 1))
    (hrow : Nat.ModEq 2187 (2 ^ n * r) (2 ^ n * A + B * 1541))
    (hr : r < 2187) (h1 : r ≠ 1) (h17 : r ≠ 2170) :
    c % 4782969 ≠ 1 ∧ c % 4782969 ≠ 4782952 := by
  have hv' : Nat.ModEq 2187 v 1540 := hv.trans (by decide : 1540 % 2187 = 1540).symm
  have h := ((hv'.add_right 1).mul_left B).add_left (2 ^ n * A)
  rw [← hshape] at h
  have hcop : Nat.Coprime (2 ^ n) 2187 := ((by decide : Nat.Coprime 2 2187).pow_left n)
  have hm : c % 2187 = r % 2187 := (h.trans hrow.symm).cancel_left_of_coprime hcop.symm
  have hc : c % 2187 = r := hm.trans (Nat.mod_eq_of_lt hr)
  exact ⟨clock27AvoidResidue (by decide : 2187 ∣ 4782969) (by rw [hc]; exact h1),
    clock27AvoidResidue (by decide : 2187 ∣ 4782969) (by rw [hc]; exact h17)⟩

private def clock27ShortNineteenResidue : ℕ → ℕ
  | 9 => 973 | 10 => 496 | 11 => 1351 | 12 => 685 | 13 => 352 | 14 => 1279 | 15 => 649 | _ => 0

private theorem clock27ShortNineteenTable : ∀ n : Fin 16, 9 ≤ n.val →
    let r := clock27ShortNineteenResidue n.val
    Nat.ModEq 2187 (2 ^ n.val * r) (2 ^ n.val * 19 + 9 * 1541) ∧
      r < 2187 ∧ r ≠ 1 ∧ r ≠ 2170 := by decide

private def clock27ShortFourResidue : ℕ → ℕ
  | 0 => 1882 | 1 => 955 | _ => 1621

private theorem clock27ShortFourTable : ∀ j : Fin 3,
    let r := clock27ShortFourResidue j.val
    Nat.ModEq 2187 (2 ^ (14 - 2 * j.val) * r) (2 ^ (14 - 2 * j.val) * 4 + 3 * 1541) ∧
      r < 2187 ∧ r ≠ 1 ∧ r ≠ 2170 := by decide

private theorem clock27NineteenFlatMonoStep (t k : ℕ) (hk : 14 ≤ k) :
    triplingPositiveNineteenFlatBase t k ≤ triplingPositiveNineteenFlatBase t (k + 1) := by
  unfold triplingPositiveNineteenFlatBase triplingPositiveNineteenBase
  by_cases h : k % 2 = 0
  · rw [h, show (k + 1) % 2 = 1 by omega, show (k + 1) / 2 = k / 2 by omega]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _
  · rw [show k % 2 = 1 by omega, show (k + 1) % 2 = 0 by omega,
      show (k + 1) / 2 - 5 = k / 2 - 5 + 1 by omega,
      show (3 : ℕ) ^ (k / 2 - 5 + 1) = 3 ^ (k / 2 - 5) * 3 by rw [pow_succ]]
    rw [show 2 ^ (14 + 0) * ((3 ^ (k / 2 - 5) * 3) * t) = (2 ^ 14 * 3) * (3 ^ (k / 2 - 5) * t) by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _

private theorem clock27NineteenFlatJump (t k : ℕ) (hk : 14 ≤ k) :
    triplingPositiveNineteenFlatBase t (k + 2) ≤ 3 * triplingPositiveNineteenFlatBase t k := by
  unfold triplingPositiveNineteenFlatBase triplingPositiveNineteenBase
  rw [show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 - 5 = k / 2 - 5 + 1 by omega, pow_succ]
  ring_nf
  omega

private theorem clock27LightPriceCoefficient (n : ℕ) :
    3 * triplingPositiveNineteenFlatBase 1 (21 + n) + 2 < 2 ^ (25 + n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [show 21 + (n + 2) = (21 + n) + 2 by omega,
      show 25 + (n + 2) = (25 + n) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
    calc
      _ ≤ 3 * (3 * triplingPositiveNineteenFlatBase 1 (21 + n)) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (clock27NineteenFlatJump _ _ (by omega))) _
      _ ≤ 3 * (3 * triplingPositiveNineteenFlatBase 1 (21 + n) + 2) := by ring_nf; omega
      _ < 3 * 2 ^ (25 + n) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ _ := by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by decide)

private theorem clock27NineteenNumericalPrice {b h k v t : ℕ}
    (hh : 24 ≤ h) (ht : 0 < t) (hk : 14 ≤ k) (hk' : k ≤ h - 3)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b) :
    triplingPositiveNineteenFlatBase t k < b := by
  have hcoef := clock27LightPriceCoefficient (h - 24)
  rw [show 21 + (h - 24) = h - 3 by omega, show 25 + (h - 24) = h + 1 by omega] at hcoef
  have hmono (l : ℕ) : triplingPositiveNineteenFlatBase t k ≤ triplingPositiveNineteenFlatBase t (k + l) := by
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact ih.trans (clock27NineteenFlatMonoStep t (k + l) (by omega))
  have hupper : triplingPositiveNineteenFlatBase t k ≤ triplingPositiveNineteenFlatBase 1 (h - 3) * t := by
    have h := hmono (h - 3 - k)
    rw [Nat.add_sub_of_le hk'] at h
    refine h.trans ?_
    unfold triplingPositiveNineteenFlatBase triplingPositiveNineteenBase
    rw [mul_one, add_mul, mul_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
  have hm : 3 * triplingPositiveNineteenFlatBase t k + 2 < 2 ^ (h + 1) * t := by
    calc
      _ ≤ 3 * (triplingPositiveNineteenFlatBase 1 (h - 3) * t) + 2 * t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hupper) (by omega)
      _ = (3 * triplingPositiveNineteenFlatBase 1 (h - 3) + 2) * t := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hcoef ht
  rw [show (2 : ℕ) ^ (h + 1) * t = 2 * (2 ^ h * t) by rw [pow_succ]; ring, ← hshape] at hm
  omega

private theorem clock27NineteenRank {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {h t v k : ℕ} (hh : 24 ≤ h) (hv : v % 2187 = 1540)
    (hshape : v + 1 = 2 ^ h * t) (hk : 14 ≤ k) (hhi : h - 16 < k) :
    W (triplingPositiveNineteenFlatBase t k) ≤ triplingPositiveNineteenFlatBase t k := by
  let c := triplingPositiveNineteenFlatBase t k
  let m := k / 2 - 5
  let e := k % 2
  have hc : c = 19 + 2 ^ (14 + e) * (3 ^ m * t) := rfl
  have h16 : c % 16 = 3 := by
    obtain ⟨z, hz⟩ := show 16 ∣ (2 : ℕ) ^ (14 + e) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 14 + e)
    rw [hc, hz, mul_assoc, Nat.add_mul_mod_self_left]
  have hsafe : c % 4782969 ≠ 1 ∧ c % 4782969 ≠ 4782952 := by
    by_cases hm : 3 ≤ m
    · obtain ⟨z, hz⟩ := show 27 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm
      have h27 : c % 27 = 19 := by
        rw [hc, hz, show 2 ^ (14 + e) * ((27 * z) * t) = 27 * (2 ^ (14 + e) * (z * t)) by ring,
          Nat.add_mul_mod_self_left]
      exact ⟨clock27AvoidResidue (by decide : 27 ∣ 4782969) (by rw [h27]; decide),
        clock27AvoidResidue (by decide : 27 ∣ 4782969) (by rw [h27]; decide)⟩
    · have hm2 : m = 2 := by dsimp only [m]; omega
      let n := h - (14 + e)
      have hn : 9 ≤ n ∧ n < 16 := by dsimp only [n, e, m] at *; omega
      have hexp : n + (14 + e) = h := by dsimp only [n, e]; omega
      have hcshape : 2 ^ n * c = 2 ^ n * 19 + 9 * (v + 1) := by
        rw [hc, hm2, mul_add, ← mul_assoc, ← pow_add, hexp, hshape]
        ring
      obtain ⟨hr, hb, h1, h17⟩ := clock27ShortNineteenTable ⟨n, hn.2⟩ hn.1
      exact clock27LightShapeResidue hv hcshape hr hb h1 h17
  exact clock27LightRank hW (Or.inl h16) hsafe.1 hsafe.2

private theorem clock27FourEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t v : ℕ} (hh : 24 ≤ h) (hhi : h ≤ 28) (ht : Odd t) (hv : v % 2187 = 1540)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel t ((h - 16) / 2) ((h - 16) % 2)) ↔
      P (triplingMixedPhaseLabel t ((14 - h % 2) / 2) ((14 - h % 2) % 2)) := by
  let a := (h - 16) / 2
  let e := h % 2
  let z := (14 - e) / 2
  have he : e ≤ 1 := by dsimp only [e]; omega
  have ha : 4 ≤ a := by dsimp only [a]; omega
  have ha' : a ≤ z := by dsimp only [a, z, e]; omega
  have hp0 : h = 2 * a + e + 16 := by dsimp only [a, e]; omega
  have hv3 : (v + 1) % 3 = 2 := by
    have h := Nat.mod_mod_of_dvd v (by decide : 3 ∣ 2187)
    rw [hv] at h
    rw [Nat.add_mod, ← h]
  have hmod3 : (2 ^ e * t) % 3 = 2 := by
    have htwo (k : ℕ) : (2 : ℕ) ^ (2 * k) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod, show (2 : ℕ) ^ 2 % 3 = 1 by decide, one_pow]
      decide
    have hpow : (2 : ℕ) ^ (2 * a + 16) % 3 = 1 := by
      rw [show 2 * a + 16 = 2 * (a + 8) by omega, htwo]
    have hs : 2 ^ h * t = 2 ^ (2 * a + 16) * (2 ^ e * t) := by
      rw [show h = (2 * a + 16) + e by omega, pow_add, mul_assoc]
    rw [hshape, hs, Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at hv3
    exact hv3
  have hpath (j : ℕ) (hj : a + j ≤ z) :
      P (triplingMixedPhaseLabel t a e) ↔ P (triplingMixedPhaseLabel t (a + j) e) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj3 : j < 3 := by dsimp only [a, z, e] at hj ⊢; omega
      let c := triplingPositivePhasedFourBase (a + j) e t
      let H := 2 * (a + j) + 2 + e
      have hc : c = 4 + 2 ^ H * (3 * t) := rfl
      have h16 : c % 16 = 4 := by
        obtain ⟨q, hq⟩ := show 16 ∣ (2 : ℕ) ^ H from Nat.pow_dvd_pow 2 (by dsimp only [H]; omega : 4 ≤ H)
        rw [hc, hq, mul_assoc, Nat.add_mul_mod_self_left]
      have hrel : 2 ^ (14 - 2 * j) * c = 2 ^ (14 - 2 * j) * 4 + 3 * (v + 1) := by
        rw [hc, mul_add, ← mul_assoc, ← pow_add,
          show 14 - 2 * j + H = h by dsimp only [H]; omega, hshape]
        ring
      obtain ⟨hr, hb, h1, h17⟩ := clock27ShortFourTable ⟨j, hj3⟩
      obtain ⟨h01, h017⟩ := clock27LightShapeResidue hv hrel hr hb h1 h17
      have hpow : (2 : ℕ) ^ H ≤ 32768 := by
        have hH : H ≤ 15 := by dsimp only [H, z] at *; omega
        exact Nat.pow_le_pow_right (by decide) hH
      have hsize : c ≤ 98308 * t := by
        rw [hc]
        calc
          _ ≤ 4 * t + 32768 * (3 * t) := Nat.add_le_add (Nat.le_mul_of_pos_right _ ht.pos)
            (Nat.mul_le_mul_right _ hpow)
          _ = _ := by ring
      have hvbig : 16777216 * t ≤ v + 1 := by
        rw [hshape]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hh)
      have htpos := ht.pos
      have hcraw : c < b := hsize.trans_lt (by omega)
      have hcost := (clock27LightRank hW (Or.inr h16) h01 h017).trans_lt
        (hcraw.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
      have h := triplingPositive_nextPhase_fromFour hp (by omega : 4 ≤ a + j) he ht hmod3 hcost hbelow
      exact (ih (by omega)).trans h
  have heq : (h - 16) % 2 = e := by dsimp only [e]; omega
  have heq' : (14 - h % 2) % 2 = e := by dsimp only [e]; omega
  rw [heq, heq']
  simpa only [Nat.add_sub_of_le ha', z, e] using hpath (z - a) (by omega)

/-- The exact congruence of the clock-27 cofactor protects the narrow early
19/170 edges. The 4/35 prefix serves either parity below flattened index 13. -/
theorem triplingClockTwentySevenLightOddWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t v : ℕ} (hh : 24 ≤ h) (ht : Odd t) (hv : v % 2187 = 1540)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel t ((h - 16) / 2) ((h - 16) % 2)) ↔
      P (triplingMixedPhaseLabel t ((h - 3) / 2) ((h - 3) % 2)) := by
  let a := max (h - 16) (14 - h % 2)
  have ha : 13 ≤ a := by dsimp only [a]; omega
  have haz : a ≤ h - 3 := by dsimp only [a]; omega
  have has : h - 16 ≤ a := le_max_left _ _
  have hentry : P (triplingMixedPhaseLabel t ((h - 16) / 2) ((h - 16) % 2)) ↔
      P (triplingMixedPhaseLabel t (a / 2) (a % 2)) := by
    by_cases he : 14 - h % 2 ≤ h - 16
    · simp only [a, max_eq_left he]
    · have hhi : h ≤ 28 := by omega
      simpa only [a, max_eq_right (by omega : h - 16 ≤ 14 - h % 2)] using
        clock27FourEntry hp hW hh hhi ht hv hshape hraw hbelow
  have hwindow := triplingPositive_nineteenFlatWindow hp ht ha haz (fun k hk hz => by
    have hrank := clock27NineteenRank hW hh hv hshape (k := k) (by omega) (by omega)
    have hprice := clock27NineteenNumericalPrice hh ht.pos (by omega) hz hshape hraw
    exact hrank.trans_lt (hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))) hbelow
  exact hentry.trans hwindow

theorem triplingAgreement_of_clockTwentySevenLightOddCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t v : ℕ} (hh : 24 ≤ h) (ht : Odd t) (hres : v % 411782264189298 = 67965474175291)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 * v + 2) := by
  have hv : v % 2187 = 1540 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 2187 ∣ 411782264189298), hres]
  exact triplingAgreement_of_clockTwentySevenHighOddCofactorByWindow hp hW (by omega) ht hres hshape hraw
    (triplingClockTwentySevenLightOddWindow hp hW hh ht hv hshape hraw hbelow) hbelow

theorem triplingAgreement_of_clockTwentySevenLightOddReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hdeep : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ D = 42))
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hh : 24 ≤ h) (ht : Odd t) (hrun : v + 1 = 2 ^ h * t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) :=
  triplingAgreement_of_clockTwentySevenTopReturnWith hp hW hdeep hshape hv hadm
    (fun hr hprice => triplingAgreement_of_clockTwentySevenLightOddCofactor hp hW hh ht hr hrun hprice hbelow) hbelow

#print axioms triplingPositive_nineteenFlatWindow
#print axioms triplingClockTwentySevenLightOddWindow
#print axioms triplingAgreement_of_clockTwentySevenLightOddCofactor
#print axioms triplingAgreement_of_clockTwentySevenLightOddReturn

end CollatzConjecture
