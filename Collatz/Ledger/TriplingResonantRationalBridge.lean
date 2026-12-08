import Collatz.Ledger.GapTwoRationalRestart
import Collatz.Ledger.TriplingResonantShortPhase

namespace CollatzConjecture

open Function

private theorem rationalPhaseLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A signed rational prefix that reaches minus one determines a phase
for every sufficiently precise positive integer lift of its start. -/
theorem triplingRationalMinusOne_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m H p u x t o : ℕ} {z : ℤ} (ht : t ≤ H) (ho : m ≤ p + o) (hu : 0 < u)
    (hx : (3 : ℤ) ^ m * x = z + 2 ^ H * (3 ^ p * u))
    (hland : (shortcutRationalNumeratorStep (3 ^ m))^[t] z = -(3 : ℤ) ^ m)
    (hodd : shortcutRationalOddCount (3 ^ m) t z = o) :
    P x ↔ P (3 ^ (H - t + (p + o - m)) * u - 1) := by
  let D : ℤ := 3 ^ m
  let a : ℕ := 2 ^ (H - t) * (3 ^ (p + o - m) * u)
  have hpar (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hrepr : D * (x : ℤ) = z + 2 ^ t * (2 ^ (H - t) * (3 ^ p * u)) := by
    change (3 : ℤ) ^ m * x = _
    have hh : (2 : ℤ) ^ H = 2 ^ t * 2 ^ (H - t) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    rw [hx, hh]
    ring
  have hscaled : D * (shortcutStep^[t] x : ℤ) = D * ((a : ℤ) - 1) := by
    rw [← shortcutRationalNumeratorIterate_mul_nat (hpar m), hrepr,
      shortcutRationalNumeratorIterate_add_pow, hland, hodd]
    have hsum : m + (p + o - m) = o + p := by omega
    dsimp [D, a]
    have heq : (3 : ℤ) ^ m * 3 ^ (p + o - m) = 3 ^ o * 3 ^ p := by
      rw [← pow_add, ← pow_add, hsum]
    calc
      _ = (3 ^ o * 3 ^ p) * (2 ^ (H - t) * (u : ℤ)) - 3 ^ m := by ring
      _ = (3 ^ m * 3 ^ (p + o - m)) * (2 ^ (H - t) * (u : ℤ)) - 3 ^ m := by rw [heq]
      _ = _ := by ring
  have hcancel := mul_left_cancel₀ (by dsimp [D]; positivity : D ≠ 0) hscaled
  have ha : 1 ≤ a := Nat.succ_le_of_lt (by dsimp [a]; positivity)
  have hT : shortcutStep^[t] x = a - 1 := by
    have hc : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by simp [Nat.cast_sub ha]
    exact_mod_cast hcancel.trans hc.symm
  refine (rationalPhaseLabel hp hT).trans ?_
  have hrun := adaptive_odd_shift (H - t) (3 ^ (p + o - m) * u) (by positivity)
  rw [show 3 ^ (H - t) * (3 ^ (p + o - m) * u) =
    3 ^ (H - t + (p + o - m)) * u by rw [← mul_assoc, ← pow_add]] at hrun
  exact rationalPhaseLabel hp hrun

/-- The two finite signed replays of an admissible rational comparison. -/
structure TriplingRationalMinusOneBridge (m L A : ℕ) where
  lowerClock : ℕ
  upperClock : ℕ
  lowerOdds : ℕ
  upperOdds : ℕ
  lowerLanding : (shortcutRationalNumeratorStep (3 ^ m))^[lowerClock] (-(A : ℤ)) = -(3 : ℤ) ^ m
  upperLanding : (shortcutRationalNumeratorStep (3 ^ m))^[upperClock]
    (-(9 * (A : ℤ) + 3 ^ m)) = -(3 : ℤ) ^ m
  lowerCount : shortcutRationalOddCount (3 ^ m) lowerClock (-(A : ℤ)) = lowerOdds
  upperCount : shortcutRationalOddCount (3 ^ m) upperClock (-(9 * (A : ℤ) + 3 ^ m)) = upperOdds
  lowerIntegral : m ≤ lowerOdds
  upperIntegral : m ≤ upperOdds + 2

/-- The exact reference, lift precision, and price can all be varied
without changing the comparison argument. -/
theorem triplingRationalMinusOneBridge_agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {m L A b c g u : ℕ}
    (r : TriplingRationalMinusOneBridge m L A) (hu : 0 < u)
    (hl : r.lowerClock ≤ g + L) (hr : r.upperClock ≤ g + L)
    (hshape : 3 ^ m * c + A = 2 ^ (g + L) * u) (hc : 0 < c) (hadm : c % 9 = 1)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P (3 ^ (g + L - r.lowerClock + (r.lowerOdds - m)) * u - 1) ↔
      P (3 ^ (g + L - r.upperClock + (2 + r.upperOdds - m)) * u - 1)) := by
  have hf : (3 : ℤ) ^ m * c + A = 2 ^ (g + L) * u := by exact_mod_cast hshape
  have hL : (3 : ℤ) ^ m * c = -(A : ℤ) + 2 ^ (g + L) * (3 ^ (0 : ℕ) * u) := by
    simp only [pow_zero, one_mul]
    linarith only [hf]
  have hR : (3 : ℤ) ^ m * ((9 * c - 1 : ℕ) : ℤ) =
      -(9 * (A : ℤ) + 3 ^ m) + 2 ^ (g + L) * (3 ^ (2 : ℕ) * u) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    linear_combination 9 * hf
  have hLeft := triplingRationalMinusOne_label hp hl (by simpa using r.lowerIntegral) hu
    hL r.lowerLanding r.lowerCount
  have hRight := triplingRationalMinusOne_label hp hr (by simpa [Nat.add_comm] using r.upperIntegral) hu
    hR r.upperLanding r.upperCount
  simpa only [Nat.zero_add] using hLeft.symm.trans ((hbelow c hc hadm hprice).trans hRight)

private theorem rationalResonantPrice_of_evenLight {W : ℕ → ℕ}
    (hlight : ∀ c, Even c → extendedTriplingWeight c = c → W c ≤ c)
    {c b : ℕ} (h : c % 32 = 6 ∨ c % 32 = 10 ∨ c % 32 = 12 ∨ c % 32 = 16)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) (hcb : c < W b) :
    W c < W b := by
  have avoid {m j : ℕ} (hm : 32 ∣ m) (hj : j % 32 = 0 ∨ j % 32 = 15 ∨
      j % 32 = 24 ∨ j % 32 = 31) : c % m ≠ j := by
    intro heq
    have hh : c % 32 = j % 32 := by rw [← Nat.mod_mod_of_dvd c hm, heq]
    omega
  have hA : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have hB : c % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32)]
    rcases h with h | h | h | h <;> simp [h]
  have hC : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have hD : c % 1099511627776 ≠ 1099511627768 := avoid (by decide) (by decide)
  have hE : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hF : c % 1099511627776 ≠ 0 := avoid (by decide) (by decide)
  have hEven : Even c := by
    rw [Nat.even_iff, ← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 32)]
    rcases h with h | h | h | h <;> simp [h]
  have hc : extendedTriplingWeight c = c := by
    simp [extendedTriplingWeight, hA, hB, h1, h17, hC, hD, hE, hF]
  exact (hlight c hEven hc).trans_lt hcb

private theorem rationalResonantPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c b : ℕ} (h : c % 32 = 6 ∨ c % 32 = 10 ∨ c % 32 = 12 ∨ c % 32 = 16)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) (hcb : c < W b) :
    W c < W b := by
  apply rationalResonantPrice_of_evenLight (W := W) ?_ h h1 h17 hcb
  intro x hx hweight
  have h2 := Nat.even_iff.mp hx
  have avoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : x % m ≠ r := by
    intro hbad
    rw [← Nat.mod_mod_of_dvd x hm, hbad, hr] at h2
    contradiction
  exact hW.2.2 x hweight (Or.inl (avoid (by decide) (by decide))) (avoid (by decide) (by decide))

private theorem rationalResonantTernary {c : ℕ}
    (h : c % 81 = 28 ∨ c % 81 = 46 ∨ c % 81 = 55 ∨ c % 81 = 73 ∨ c % 81 = 37 ∨ c % 81 = 19) :
    c % 4782969 ≠ 1 ∧ c % 4782969 ≠ 4782952 := by
  constructor <;> intro hc <;>
    have hm := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969) <;>
    rw [hc] at hm <;> rcases h with h | h | h | h | h | h <;> simp [h] at hm

private def rationalResonantIntegral : TriplingRationalMinusOneBridge 0 4 16 :=
  ⟨4, 23, 0, 10, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def rationalResonantThird : TriplingRationalMinusOneBridge 1 3 28 :=
  ⟨6, 19, 2, 8, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def rationalResonantStandard : TriplingRationalMinusOneBridge 1 7 34 :=
  ⟨5, 13, 1, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def rationalResonantExceptional : TriplingRationalMinusOneBridge 6 15 14602 :=
  ⟨13, 15, 6, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem rationalResonantPhaseResidue {g u : ℕ} (hg : 2 ≤ g) (hu : Odd u)
    (h : (3 ^ (g + 1) * u) % 4 ≠ 3) :
    (3 ^ g * u) % 4 = 3 ∧ (3 ^ (g - 2) * u) % 4 = 3 := by
  have ht := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul hu : Odd (3 ^ g * u))
  have hnext : 3 ^ (g + 1) * u = 3 * (3 ^ g * u) := by rw [pow_succ]; ring
  have hnow : (3 ^ g * u) % 4 = 3 := by rw [hnext] at h; omega
  have hprev : 3 ^ g * u = 9 * (3 ^ (g - 2) * u) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← mul_assoc, ← pow_add,
      show 2 + (g - 2) = g by omega]
  rw [hprev] at hnow
  exact ⟨by rw [hprev]; exact hnow, by omega⟩

private theorem rationalResonantScale {X g L u : ℕ} (hX : X = 2 ^ g * u) :
    2 ^ (g + L) * u = 2 ^ L * X := by
  rw [hX, pow_add]
  ring

private theorem rationalResonantMod {m n a d : ℕ} (hd : m ∣ d) :
    (a + d * n) % m = a % m := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right _ _)), add_zero, Nat.mod_mod]

private theorem rationalResonantResidue {g u : ℕ} (hg : 2 ≤ g) :
    4 ∣ 2 ^ g * u := by
  exact (pow_dvd_pow (2 : ℕ) hg).trans (dvd_mul_right _ _)

private theorem rationalResonantLowerEdges {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {g u n b : ℕ} (hg : 40 ≤ g) (hu : 0 < u) (hX : 689 + 729 * n = 2 ^ g * u)
    (hsize : 48 * (689 + 729 * n) < b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ g * u - 1) ↔ P (3 ^ (g - 2) * u - 1) := by
  let a := 11008 + 11664 * n
  let c := 1828 + 1944 * n
  have ha : 3 ^ 0 * a + 16 = 2 ^ (g + 4) * u := by
    rw [rationalResonantScale hX]
    dsimp [a]
    ring
  have hc : 3 ^ 1 * c + 28 = 2 ^ (g + 3) * u := by
    rw [rationalResonantScale hX]
    dsimp [c]
    ring
  obtain ⟨j, hj⟩ := rationalResonantResidue (u := u) (by omega : 2 ≤ g)
  have hX4 := hX.trans hj
  have ha32 : a % 32 = 16 := by dsimp only [a]; omega
  have hc32 : c % 32 = 12 := by dsimp only [c]; omega
  have ha81 : a % 81 = 73 := by
    change (11008 + 11664 * n) % 81 = 73
    rw [rationalResonantMod (by decide : 81 ∣ 11664)]
  have hc81 : c % 81 = 46 := by
    change (1828 + 1944 * n) % 81 = 46
    rw [rationalResonantMod (by decide : 81 ∣ 1944)]
  have haT := rationalResonantTernary (Or.inr (Or.inr (Or.inr (Or.inl ha81))))
  have hcT := rationalResonantTernary (Or.inr (Or.inl hc81))
  have hPA := rationalResonantPrice hW (Or.inr (Or.inr (Or.inr ha32))) haT.1 haT.2
    ((by dsimp only [a]; omega : a < b).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hPC := rationalResonantPrice hW (Or.inr (Or.inr (Or.inl hc32))) hcT.1 hcT.2
    ((by dsimp only [c]; omega : c < b).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have ha9 : a % 9 = 1 := by
    change (11008 + 11664 * n) % 9 = 1
    rw [rationalResonantMod (by decide : 9 ∣ 11664)]
  have hc9 : c % 9 = 1 := by
    change (1828 + 1944 * n) % 9 = 1
    rw [rationalResonantMod (by decide : 9 ∣ 1944)]
  have hE0 := triplingRationalMinusOneBridge_agreement hp rationalResonantIntegral hu
    (by change 4 ≤ g + 4; omega) (by change 23 ≤ g + 4; omega)
    ha (by dsimp [a]; positivity) ha9 hPA hbelow
  have hE1 := triplingRationalMinusOneBridge_agreement hp rationalResonantThird hu
    (by change 6 ≤ g + 3; omega) (by change 19 ≤ g + 3; omega)
    hc (by dsimp [c]; positivity) hc9 hPC hbelow
  change P (3 ^ (g + 4 - 4 + (0 - 0)) * u - 1) ↔
    P (3 ^ (g + 4 - 23 + (2 + 10 - 0)) * u - 1) at hE0
  change P (3 ^ (g + 3 - 6 + (2 - 1)) * u - 1) ↔
    P (3 ^ (g + 3 - 19 + (2 + 8 - 1)) * u - 1) at hE1
  rw [show g + 4 - 4 + (0 - 0) = g by omega,
    show g + 4 - 23 + (2 + 10 - 0) = g - 7 by omega] at hE0
  rw [show g + 3 - 6 + (2 - 1) = g - 2 by omega,
    show g + 3 - 19 + (2 + 8 - 1) = g - 7 by omega] at hE1
  exact hE0.trans hE1.symm

private theorem rationalResonantStandardEdge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {g u n b : ℕ} (hg : 40 ≤ g) (hu : 0 < u) (hX : 689 + 729 * n = 2 ^ g * u)
    (hsize : 48 * (689 + 729 * n) < b) (hcharge : (29386 + 31104 * n) % 4782969 ≠ 4782952)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (g + 2) * u - 1) ↔ P (3 ^ (g - 1) * u - 1) := by
  let e := 29386 + 31104 * n
  have he : 3 ^ 1 * e + 34 = 2 ^ (g + 7) * u := by
    rw [rationalResonantScale hX]
    dsimp [e]
    ring
  have he32 : e % 32 = 10 := by
    change (29386 + 31104 * n) % 32 = 10
    rw [rationalResonantMod (by decide : 32 ∣ 31104)]
  have he81 : e % 81 = 64 := by
    change (29386 + 31104 * n) % 81 = 64
    rw [rationalResonantMod (by decide : 81 ∣ 31104)]
  have heT : e % 4782969 ≠ 1 := by
    intro hm
    have hh := Nat.mod_mod_of_dvd e (by decide : 81 ∣ 4782969)
    rw [hm, he81] at hh
    contradiction
  have hPrice := rationalResonantPrice hW (Or.inr (Or.inl he32))
    heT hcharge ((by dsimp only [e]; omega : e < b).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have he9 : e % 9 = 1 := by
    change (29386 + 31104 * n) % 9 = 1
    rw [rationalResonantMod (by decide : 9 ∣ 31104)]
  have hh := triplingRationalMinusOneBridge_agreement hp rationalResonantStandard hu
    (by change 5 ≤ g + 7; omega) (by change 13 ≤ g + 7; omega)
    he (by dsimp [e]; positivity) he9 hPrice hbelow
  change P (3 ^ (g + 7 - 5 + (1 - 1)) * u - 1) ↔
    P (3 ^ (g + 7 - 13 + (2 + 4 - 1)) * u - 1) at hh
  rw [show g + 7 - 5 + (1 - 1) = g + 2 by omega,
    show g + 7 - 13 + (2 + 4 - 1) = g - 1 by omega] at hh
  exact hh

private theorem rationalResonantExceptionalEdge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {g u n b : ℕ} (hg : 40 ≤ g) (hu : 0 < u) (hX : 689 + 729 * n = 2 ^ g * u)
    (hsize : 48 * (689 + 729 * n) < b) (hcharge : (29386 + 31104 * n) % 4782969 = 4782952)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (g + 1) * u - 1) ↔ P (3 ^ (g + 2) * u - 1) := by
  let q := (29386 + 31104 * n) / 4782969
  let c := 5038822 + 5038848 * q
  have hq := Nat.mod_add_div (29386 + 31104 * n) 4782969
  rw [hcharge] at hq
  have hform : 729 * c + 14602 = 32768 * (689 + 729 * n) := by
    dsimp only [c, q]
    omega
  have hc : 3 ^ 6 * c + 14602 = 2 ^ (g + 15) * u := by
    rw [rationalResonantScale hX]
    exact hform
  have hc32 : c % 32 = 6 := by
    change (5038822 + 5038848 * q) % 32 = 6
    rw [rationalResonantMod (by decide : 32 ∣ 5038848)]
  have hc81 : c % 81 = 55 := by
    change (5038822 + 5038848 * q) % 81 = 55
    rw [rationalResonantMod (by decide : 81 ∣ 5038848)]
  have hcT := rationalResonantTernary (Or.inr (Or.inr (Or.inl hc81)))
  have hPrice := rationalResonantPrice hW (Or.inl hc32) hcT.1 hcT.2
    ((by omega : c < b).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hc9 : c % 9 = 1 := by
    change (5038822 + 5038848 * q) % 9 = 1
    rw [rationalResonantMod (by decide : 9 ∣ 5038848)]
  have hh := triplingRationalMinusOneBridge_agreement hp rationalResonantExceptional hu
    (by change 13 ≤ g + 15; omega) (by change 15 ≤ g + 15; omega)
    hc (by dsimp [c]; positivity) hc9 hPrice hbelow
  change P (3 ^ (g + 15 - 13 + (6 - 6)) * u - 1) ↔
    P (3 ^ (g + 15 - 15 + (2 + 5 - 6)) * u - 1) at hh
  rw [show g + 15 - 13 + (6 - 6) = g + 2 by omega,
    show g + 15 - 15 + (2 + 5 - 6) = g + 1 by omega] at hh
  exact hh.symm

/-- All sufficiently long synchronized histories of the short depth-one
phase-three branch settle by four exact references. The exceptional
ternary charge has its own admissible rational comparison. -/
theorem triplingAgreement_of_resonantDepthOneRational {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b k g u : ℕ} (hb : b = 2 * (3 + 1024 * (1 + 2 * k))) (hadm : b % 9 = 1)
    (hg : 40 ≤ g) (hu : Odd u) (hshape : 41 + 81 * k = 2 ^ g * u)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hk : k = 8 + 9 * (k / 9) := by omega
  let n := k / 9
  have hX : 689 + 729 * n = 2 ^ g * u := by
    rw [← hshape]
    dsimp only [n]
    omega
  have hsize : 48 * (689 + 729 * n) < b := by dsimp only [n]; omega
  have hphase : 3 ^ g * (3 * u) = 3 ^ (g + 1) * u := by rw [pow_succ]; ring
  have hinput : 123 + 243 * k = 2 ^ g * (3 * u) := by
    rw [show 2 ^ g * (3 * u) = 3 * (2 ^ g * u) by ring, ← hshape]
    ring
  by_cases hfree : (3 ^ (g + 1) * u) % 4 = 3
  · rw [hb, show (2 : ℕ) = 2 ^ 1 by decide]
    exact triplingAgreement_of_resonantShortPhaseFree hp (Or.inr rfl)
      (by have := hu.pos; positivity) hinput (by rwa [hphase])
  have hParity := rationalResonantPhaseResidue (by omega) hu hfree
  have hfree0 := adaptive_free_phase hp hParity.1
  have hfree2 := adaptive_free_phase hp hParity.2
  rw [show 3 * (3 ^ g * u) = 3 ^ (g + 1) * u by rw [pow_succ]; ring] at hfree0
  rw [show 3 * (3 ^ (g - 2) * u) = 3 ^ (g - 1) * u by
    rw [show g - 1 = (g - 2) + 1 by omega, pow_succ]; ring] at hfree2
  have result : P (3 ^ (g + 1) * u - 1) ↔ P (3 ^ (g + 2) * u - 1) := by
    by_cases hcharge : (29386 + 31104 * n) % 4782969 = 4782952
    · exact rationalResonantExceptionalEdge hp hW hg hu.pos hX hsize hcharge hbelow
    · have hl := rationalResonantLowerEdges hp hW hg hu.pos hX hsize hbelow
      have he := rationalResonantStandardEdge hp hW hg hu.pos hX hsize hcharge hbelow
      exact hfree0.symm.trans (hl.trans (hfree2.trans he.symm))
  rw [hb, show (2 : ℕ) = 2 ^ 1 by decide]
  apply (triplingResonantShortPhase_gap hp (Or.inr rfl) k).mpr
  apply (triplingShortPhaseRun hp (by have := hu.pos; positivity)
    (x := 122 + 243 * k) (by omega : 122 + 243 * k + 1 = 2 ^ g * (3 * u))).mpr
  rw [hphase]
  have hnext : 3 * (3 ^ (g + 1) * u - 1) + 2 = 3 ^ (g + 2) * u - 1 := by
    have hp' : 0 < 3 ^ (g + 1) * u := by have := hu.pos; positivity
    have hm : 3 ^ (g + 2) * u = 3 * (3 ^ (g + 1) * u) := by
      rw [show g + 2 = (g + 1) + 1 by omega, pow_succ]
      ring
    rw [hm]
    omega
  simpa only [hnext] using result

def TriplingResonantDepthOneRationalCovered (b : ℕ) : Prop :=
  ∃ k g u : ℕ, b = 2 * (3 + 1024 * (1 + 2 * k)) ∧
    40 ≤ g ∧ Odd u ∧ 41 + 81 * k = 2 ^ g * u

theorem triplingAgreement_of_resonantDepthOneRationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (hc : TriplingResonantDepthOneRationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, g, u, hb, hg, hu, hshape⟩ := hc
  exact triplingAgreement_of_resonantDepthOneRational hp hW hb hadm hg hu hshape hbelow

private theorem rationalResonantD0Dyadic {n j : ℕ} (h : 41 + 729 * n = 4 * j) :
    (640 + 11664 * n) % 32 = 16 ∧ (100 + 1944 * n) % 32 = 12 := by
  have hn : n = 3 + 4 * (n / 4) := by omega
  have ha : 640 + 11664 * n = 35632 + 46656 * (n / 4) := by nth_rw 1 [hn]; ring
  have hc : 100 + 1944 * n = 5932 + 7776 * (n / 4) := by nth_rw 1 [hn]; ring
  exact ⟨by rw [ha, rationalResonantMod (by decide : 32 ∣ 46656)],
    by rw [hc, rationalResonantMod (by decide : 32 ∣ 7776)]⟩

private theorem rationalResonantPhasePath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b g u a c e : ℕ}
    (hbelow : TriplingAgreementBelowWith W P b) (hg : 19 ≤ g) (hu : Odd u)
    (hfree : (3 ^ (g + 1) * u) % 4 ≠ 3)
    (ha : 3 ^ 0 * a + 16 = 2 ^ (g + 4) * u) (hc : 3 ^ 1 * c + 28 = 2 ^ (g + 3) * u)
    (he : 3 ^ 1 * e + 34 = 2 ^ (g + 7) * u)
    (haPos : 0 < a) (hcPos : 0 < c) (hePos : 0 < e)
    (ha9 : a % 9 = 1) (hc9 : c % 9 = 1) (he9 : e % 9 = 1)
    (hpa : W a < W b) (hpc : W c < W b) (hpE : W e < W b) :
    P (3 ^ (g + 1) * u - 1) ↔ P (3 ^ (g + 2) * u - 1) := by
  have hA := triplingRationalMinusOneBridge_agreement hp rationalResonantIntegral hu.pos
    (by change 4 ≤ g + 4; omega) (by change 23 ≤ g + 4; omega)
    ha haPos ha9 hpa hbelow
  have hC := triplingRationalMinusOneBridge_agreement hp rationalResonantThird hu.pos
    (by change 6 ≤ g + 3; omega) (by change 19 ≤ g + 3; omega)
    hc hcPos hc9 hpc hbelow
  have hE := triplingRationalMinusOneBridge_agreement hp rationalResonantStandard hu.pos
    (by change 5 ≤ g + 7; omega) (by change 13 ≤ g + 7; omega)
    he hePos he9 hpE hbelow
  change (P (3 ^ (g + 4 - 4 + (0 - 0)) * u - 1) ↔
    P (3 ^ (g + 4 - 23 + (2 + 10 - 0)) * u - 1)) at hA
  change (P (3 ^ (g + 3 - 6 + (2 - 1)) * u - 1) ↔
    P (3 ^ (g + 3 - 19 + (2 + 8 - 1)) * u - 1)) at hC
  change (P (3 ^ (g + 7 - 5 + (1 - 1)) * u - 1) ↔
    P (3 ^ (g + 7 - 13 + (2 + 4 - 1)) * u - 1)) at hE
  rw [show g + 4 - 4 + (0 - 0) = g by omega,
    show g + 4 - 23 + (2 + 10 - 0) = g - 7 by omega] at hA
  rw [show g + 3 - 6 + (2 - 1) = g - 2 by omega,
    show g + 3 - 19 + (2 + 8 - 1) = g - 7 by omega] at hC
  rw [show g + 7 - 5 + (1 - 1) = g + 2 by omega,
    show g + 7 - 13 + (2 + 4 - 1) = g - 1 by omega] at hE
  have hParity := rationalResonantPhaseResidue (by omega) hu hfree
  have hfree0 := adaptive_free_phase hp hParity.1
  have hfree2 := adaptive_free_phase hp hParity.2
  rw [show 3 * (3 ^ g * u) = 3 ^ (g + 1) * u by rw [pow_succ]; ring] at hfree0
  rw [show 3 * (3 ^ (g - 2) * u) = 3 ^ (g - 1) * u by
    rw [show g - 1 = (g - 2) + 1 by omega, pow_succ]; ring] at hfree2
  exact hfree0.symm.trans (hA.trans (hC.symm.trans (hfree2.trans hE.symm)))

private theorem rationalResonantDepthZeroPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hlight : ∀ c, Even c → extendedTriplingWeight c = c → W c ≤ c)
    {b n g u : ℕ} (hbk : b = 1027 + 18432 * n) (hX : 41 + 729 * n = 2 ^ g * u)
    (hg : 19 ≤ g) (hu : Odd u) (hfree : (3 ^ (g + 1) * u) % 4 ≠ 3)
    (hprice : 27 * b + 79 < 16 * W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (g + 1) * u - 1) ↔ P (3 ^ (g + 2) * u - 1) := by
  let a := 640 + 11664 * n
  let c := 100 + 1944 * n
  let e := 1738 + 31104 * n
  have ha : 3 ^ 0 * a + 16 = 2 ^ (g + 4) * u := by
    rw [rationalResonantScale hX]; dsimp [a]; ring
  have hc : 3 ^ 1 * c + 28 = 2 ^ (g + 3) * u := by
    rw [rationalResonantScale hX]; dsimp [c]; ring
  have he : 3 ^ 1 * e + 34 = 2 ^ (g + 7) * u := by
    rw [rationalResonantScale hX]; dsimp [e]; ring
  obtain ⟨j, hj⟩ := rationalResonantResidue (u := u) (by omega : 2 ≤ g)
  obtain ⟨ha32, hc32⟩ := rationalResonantD0Dyadic (hX.trans hj)
  have haf : a % 81 = 73 := by
    change (640 + 11664 * n) % 81 = 73
    rw [rationalResonantMod (by decide : 81 ∣ 11664)]
  have hcf : c % 81 = 19 := by
    change (100 + 1944 * n) % 81 = 19
    rw [rationalResonantMod (by decide : 81 ∣ 1944)]
  have hef : e % 81 = 37 := by
    change (1738 + 31104 * n) % 81 = 37
    rw [rationalResonantMod (by decide : 81 ∣ 31104)]
  have haT := rationalResonantTernary (Or.inr (Or.inr (Or.inr (Or.inl haf))))
  have hcT := rationalResonantTernary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcf)))))
  have heT := rationalResonantTernary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hef)))))
  have heb : 16 * e = 27 * b + 79 := by rw [hbk]; dsimp [e]; ring
  have hpe : e < W b := by omega
  have he32 : e % 32 = 10 := by
    change (1738 + 31104 * n) % 32 = 10
    rw [rationalResonantMod (by decide : 32 ∣ 31104)]
  have hpa := rationalResonantPrice_of_evenLight hlight (Or.inr (Or.inr (Or.inr ha32))) haT.1 haT.2
    ((by dsimp only [a, e]; omega : a < e).trans hpe)
  have hpc := rationalResonantPrice_of_evenLight hlight (Or.inr (Or.inr (Or.inl hc32))) hcT.1 hcT.2
    ((by dsimp only [c, e]; omega : c < e).trans hpe)
  have hpE := rationalResonantPrice_of_evenLight hlight (Or.inr (Or.inl he32)) heT.1 heT.2 hpe
  have hmod {x : ℕ} (hx : x % 81 = 73 ∨ x % 81 = 19 ∨ x % 81 = 37) : x % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 9 ∣ 81)]
    rcases hx with h | h | h <;> rw [h]
  exact rationalResonantPhasePath hp hbelow hg hu hfree ha hc he
    (by dsimp [a]; positivity) (by dsimp [c]; positivity) (by dsimp [e]; positivity)
    (hmod (Or.inl haf)) (hmod (Or.inr (Or.inl hcf))) (hmod (Or.inr (Or.inr hef))) hpa hpc hpE

/-- The depth-zero phase path uses the same three replays as depth one.
The guard buys the largest helper at its exact numerical price. -/
theorem triplingAgreement_of_resonantDepthZeroRationalWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hlight : ∀ c, Even c → extendedTriplingWeight c = c → W c ≤ c)
    {b k g u : ℕ} (hb : b = 3 + 1024 * (1 + 2 * k)) (hadm : b % 9 = 1)
    (hg : 19 ≤ g) (hu : Odd u) (hshape : 41 + 81 * k = 2 ^ g * u)
    (hprice : 27 * b + 79 < 16 * W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  have hk : k = 9 * (k / 9) := by omega
  let n := k / 9
  have hX : 41 + 729 * n = 2 ^ g * u := by rw [← hshape]; dsimp [n]; omega
  have hinput : 123 + 243 * k = 2 ^ g * (3 * u) := by rw [← mul_left_comm, ← hshape]; ring
  have hseed : 3 ^ g * (3 * u) = 3 ^ (g + 1) * u := by rw [pow_succ]; ring
  have hraw : b = 2 ^ 0 * (3 + 1024 * (1 + 2 * k)) := by simpa using hb
  by_cases hfree : (3 ^ (g + 1) * u) % 4 = 3
  · rw [hraw]
    exact triplingAgreement_of_resonantShortPhaseFree hp (Or.inl rfl)
      (by have := hu.pos; positivity) hinput (by rwa [hseed])
  have hbk : b = 1027 + 18432 * n := by dsimp only [n]; omega
  have hresult := rationalResonantDepthZeroPath hp hlight hbk hX hg hu hfree hprice hbelow
  rw [hraw]
  apply (triplingResonantShortPhase_gap hp (Or.inl rfl) k).mpr
  apply (triplingShortPhaseRun hp (by have := hu.pos; positivity)
    (x := 122 + 243 * k) (by omega : 122 + 243 * k + 1 = 2 ^ g * (3 * u))).mpr
  rw [hseed]
  have hnext : 3 * (3 ^ (g + 1) * u - 1) + 2 = 3 ^ (g + 2) * u - 1 := by
    have hp' : 0 < 3 ^ (g + 1) * u := by have := hu.pos; positivity
    have hm : 3 ^ (g + 2) * u = 3 * (3 ^ (g + 1) * u) := by
      rw [show g + 2 = (g + 1) + 1 by omega, pow_succ]
      ring
    rw [hm]
    omega
  simpa only [hnext] using hresult

#print axioms triplingAgreement_of_resonantDepthZeroRationalWithBudget

#print axioms triplingRationalMinusOne_label
#print axioms triplingRationalMinusOneBridge_agreement
#print axioms triplingAgreement_of_resonantDepthOneRational
#print axioms triplingAgreement_of_resonantDepthOneRationalCovered

end CollatzConjecture
