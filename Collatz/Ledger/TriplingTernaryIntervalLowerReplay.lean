import Collatz.Ledger.TriplingRationalFiveCycle
import Collatz.Ledger.TriplingTernaryIntervalRetime

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

private theorem ternaryLowerReplay_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem ternaryLowerReplay_positivePairs (m t : ℕ) :
    shortcutStep^[2 * m] (1 + 4 ^ m * t) = 1 + 3 ^ m * t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, iterate_add_apply,
      show 1 + 4 ^ (m + 1) * t = 1 + 2 ^ 2 * (4 ^ m * t) by rw [pow_succ]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide,
      show 3 * (4 ^ m * t) = 4 ^ m * (3 * t) by ring, ih, pow_succ]
    ring

/-- A rational reference that reaches one can use its remaining dyadic precision
on the positive two-cycle. -/
theorem triplingRationalReference_landOneThenCycles {p k e m x t : ℕ} {a : ℤ}
    (he : p ≤ e) (hshape : (3 : ℤ) ^ p * (x : ℤ) = a + 2 ^ (k + 2 * m) * (t : ℤ))
    (hlanding : (shortcutRationalNumeratorStep ((3 : ℤ) ^ p))^[k] a = 3 ^ p)
    (hodd : shortcutRationalOddCount ((3 : ℤ) ^ p) k a = e) :
    shortcutStep^[k + 2 * m] x = 1 + 3 ^ (e - p + m) * t := by
  have hD : (3 : ℤ) ^ p % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have hlift := shortcutRational_lift_numerator hD hshape hlanding hodd
  have hfactor : (3 : ℤ) ^ e = 3 ^ p * 3 ^ (e - p) := by rw [← pow_add, Nat.add_sub_of_le he]
  have hcast : (3 : ℤ) ^ p * (shortcutStep^[k] x : ℤ) =
      (3 : ℤ) ^ p * ((1 + 4 ^ m * (3 ^ (e - p) * t) : ℕ) : ℤ) := by
    rw [hlift, hfactor, pow_mul]
    push_cast
    ring
  have hfirst : shortcutStep^[k] x = 1 + 4 ^ m * (3 ^ (e - p) * t) := by
    exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℤ) ^ p ≠ 0) hcast
  rw [Nat.add_comm k (2 * m), iterate_add_apply, hfirst, ternaryLowerReplay_positivePairs]
  rw [← mul_assoc, ← pow_add, Nat.add_comm m (e - p)]

/-- The two short ternary indices have the same positive-cycle terminal. -/
theorem triplingTernaryInterval_smallIndexReplay {j m z t : ℕ} (hj : j = 0 ∨ j = 1)
    (hshape : 2 ^ (4 + 6 * j + 2 * m) * t = 3 ^ (j + 3) * z + 7) :
    shortcutStep^[4 + 6 * j + 2 * m] z = 1 + 3 ^ (2 * j + m) * t := by
  have hcast : (3 : ℤ) ^ (j + 3) * (z : ℤ) = -7 + 2 ^ (4 + 6 * j + 2 * m) * (t : ℤ) := by
    have h : (2 : ℤ) ^ (4 + 6 * j + 2 * m) * (t : ℤ) = (3 : ℤ) ^ (j + 3) * (z : ℤ) + 7 :=
      by exact_mod_cast hshape
    omega
  have href : (shortcutRationalNumeratorStep ((3 : ℤ) ^ (j + 3)))^[4 + 6 * j] (-7) = 3 ^ (j + 3) := by
    rcases hj with rfl | rfl <;> decide
  have hodd : shortcutRationalOddCount ((3 : ℤ) ^ (j + 3)) (4 + 6 * j) (-7) = 3 + 3 * j := by
    rcases hj with rfl | rfl <;> decide
  have h := triplingRationalReference_landOneThenCycles (by omega) hcast href hodd
  rw [show 3 + 3 * j - (j + 3) = 2 * j by omega] at h
  exact h

private theorem ternaryLowerReplay_belowScale {A t p K : ℕ} (ht : 0 < t)
    (hsmall : K * (1 + A) < p) : K * (1 + A * t) < p * t := by
  have ht' : 1 ≤ t := ht
  have hmono : K ≤ K * t := by simpa using Nat.mul_le_mul_left K ht'
  calc
    _ = K + K * A * t := by ring
    _ ≤ K * t + K * A * t := Nat.add_le_add_right hmono _
    _ = (K * (1 + A)) * t := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hsmall ht

private theorem ternaryLowerReplay_atLeast {j m d₀ d u z : ℕ} (hj : j = 0 ∨ j = 1)
    (hu : 0 < u) (hd : d₀ ≤ d) (hD : d₀ = 6 * j + 2 * m)
    (hshape : 2 ^ (d + 4) * u = 3 ^ (j + 3) * z + 7)
    (hprice : 38 * (1 + 3 ^ (2 * j + m)) < 2 ^ d₀) :
    ∃ k y : ℕ, shortcutStep^[k] z = y ∧ 0 < y ∧ 38 * y < 2 ^ d * u := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  let t := 2 ^ r * u
  have ht : 0 < t := by dsimp only [t]; positivity
  have hbase : 2 ^ (d₀ + r) * u = 2 ^ d₀ * t := by dsimp only [t]; rw [pow_add]; ring
  have heq : 2 ^ (4 + 6 * j + 2 * m) * t = 3 ^ (j + 3) * z + 7 := by
    rw [← hshape, show 4 + 6 * j + 2 * m = d₀ + 4 by omega,
      show d₀ + r + 4 = (d₀ + 4) + r by omega, pow_add (2 : ℕ) (d₀ + 4) r]
    dsimp only [t]
    ring
  refine ⟨_, _, triplingTernaryInterval_smallIndexReplay hj heq, by positivity, ?_⟩
  rw [hbase]
  exact ternaryLowerReplay_belowScale ht hprice

private theorem ternaryLowerReplay_evenCoefficient {A e n m : ℕ} (hn : n ≤ m)
    (hbase : 19 * (1 + 3 ^ (e + n)) < A * 4 ^ n) :
    19 * (1 + 3 ^ (e + m)) < A * 4 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction r with
  | zero => simpa using hbase
  | succ r ih =>
    calc
      _ ≤ 4 * (19 * (1 + 3 ^ (e + (n + r)))) := by
        rw [Nat.add_succ, show e + (n + r + 1) = e + (n + r) + 1 by omega, pow_succ]
        omega
      _ < 4 * (A * 4 ^ (n + r)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [Nat.add_succ, pow_succ]; ring

private theorem ternaryLowerReplay_evenDepth {j d u z : ℕ}
    (hthreshold : (j = 0 ∧ 22 ≤ d) ∨ (j = 1 ∧ 14 ≤ d)) (hd : Even d) (hu : Odd u)
    (hshape : 2 ^ (d + 4) * u = 3 ^ (j + 3) * z + 7) :
    ∃ k y : ℕ, shortcutStep^[k] z = y ∧ 0 < y ∧ 38 * y < 2 ^ d * u := by
  obtain ⟨r, hr⟩ := hd
  let m := r - 3 * j
  have hdform : d = 6 * j + 2 * m := by
    dsimp only [m]
    rcases hthreshold with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hcoef : 19 * (1 + 3 ^ (2 * j + m)) < 2 ^ (6 * j) * 4 ^ m := by
    rcases hthreshold with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ternaryLowerReplay_evenCoefficient (A := 1) (e := 0) (n := 11) (by omega) (by decide)
    · exact ternaryLowerReplay_evenCoefficient (A := 64) (e := 2) (n := 4) (by omega) (by decide)
  have heq : 2 ^ (4 + 6 * j + 2 * m) * u = 3 ^ (j + 3) * z + 7 := by
    rwa [show 4 + 6 * j + 2 * m = d + 4 by omega]
  have hland := triplingTernaryInterval_smallIndexReplay (hthreshold.imp And.left And.left) heq
  let q := 3 ^ (2 * j + m) * u
  have hq : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul hu
  have hqodd := Nat.odd_iff.mp hq
  have heven : Even (1 + q) := Nat.even_iff.mpr (by omega)
  have hhalf : 2 * ((1 + q) / 2) = 1 + q := by omega
  have hy : 0 < (1 + q) / 2 := by omega
  have hstep : shortcutStep^[4 + 6 * j + 2 * m + 1] z = (1 + q) / 2 := by
    rw [iterate_succ_apply', hland]
    change shortcutStep (1 + q) = _
    rw [shortcutStep, ite_eq_left heven]
  have hbudget : 2 ^ d = 2 ^ (6 * j) * 4 ^ m := by
    rw [hdform, pow_add, pow_mul (2 : ℕ) 2 m]
    rfl
  have hcost := ternaryLowerReplay_belowScale hu.pos hcoef
  refine ⟨_, _, hstep, hy, ?_⟩
  rw [hbudget, show 38 * ((1 + q) / 2) = 19 * (1 + q) by omega]
  exact hcost

/-- The same funded helper works for every ternary index once its lower arm
can use the positive reference. Even depths can take one extra half. -/
theorem triplingTernaryInterval_phaseTwoLowerReplay {d j u z : ℕ}
    (hd : 6 ≤ d) (hu : Odd u) (hshape : 2 ^ (d + 4) * u = 3 ^ (j + 3) * z + 7)
    (hzero : j = 0 → 26 ≤ d ∨ (Even d ∧ 22 ≤ d))
    (hone : j = 1 → 18 ≤ d ∨ (Even d ∧ 14 ≤ d)) :
    ∃ k y : ℕ, shortcutStep^[k] z = y ∧ 0 < y ∧ 38 * y < 2 ^ d * u := by
  by_cases hj0 : j = 0
  · subst j
    rcases hzero rfl with h | ⟨he, h⟩
    · exact ternaryLowerReplay_atLeast (j := 0) (m := 13) (d₀ := 26)
        (Or.inl rfl) hu.pos h (by decide) hshape (by decide)
    · exact ternaryLowerReplay_evenDepth (Or.inl ⟨rfl, h⟩) he hu hshape
  by_cases hj1 : j = 1
  · subst j
    rcases hone rfl with h | ⟨he, h⟩
    · exact ternaryLowerReplay_atLeast (j := 1) (m := 6) (d₀ := 18)
        (Or.inr rfl) hu.pos h (by decide) hshape (by decide)
    · exact ternaryLowerReplay_evenDepth (Or.inr ⟨rfl, h⟩) he hu hshape
  let b := 2 ^ d * u
  have hbshape : 16 * b = 3 ^ (j + 3) * z + 7 := by
    rw [← hshape, pow_add]
    dsimp only [b]
    norm_num
    ring
  by_cases hj2 : j = 2
  · subst j
    change 16 * b = 243 * z + 7 at hbshape
    have heb : 2 ∣ b := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ d)).trans (dvd_mul_right _ _)
    let t := z / 32
    have hz : z = 3 + 2 ^ 5 * t := by clear * - hbshape heb; dsimp only [t]; norm_num; omega
    have hy : shortcutStep^[5] z = 1 + 9 * t := by
      rw [hz, shortcutIterate_add_pow, show shortcutStep^[5] 3 = 1 by decide,
        show shortcutSlope 5 3 = 9 by decide]
    refine ⟨5, _, hy, by positivity, ?_⟩
    change 38 * (1 + 9 * t) < b
    clear * - hbshape hz
    norm_num at hz
    omega
  have hp : (729 : ℕ) ≤ 3 ^ (j + 3) := calc
    _ = (3 : ℕ) ^ 6 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega)
  have h16 : 729 * z ≤ 16 * b := (Nat.mul_le_mul_right z hp).trans (by omega)
  have hz : 0 < z := by by_contra! h; simp [show z = 0 by omega] at hbshape; omega
  exact ⟨0, z, rfl, hz, by change 38 * z < b; clear * - h16 hz; omega⟩

private theorem ternaryLowerReplay_upper {C j z : ℕ} (hz : 0 < z)
    (hshape : 32 * C = 3 ^ (j + 3) * z + 7) :
    shortcutStep^[j + 3] (9 * (2 ^ j * z) - 1) = 4 * C - 1 := by
  let y := 3 ^ (j + 2) * z - 1
  have hrun := adaptive_odd_shift j (9 * z) (by positivity)
  rw [show (2 : ℕ) ^ j * (9 * z) = 9 * (2 ^ j * z) by ring,
    show (3 : ℕ) ^ j * (9 * z) = 3 ^ (j + 2) * z by rw [pow_add]; norm_num; ring] at hrun
  have hlin : 3 * y + 10 = 32 * C := by
    have hpos : 0 < (3 : ℕ) ^ (j + 2) * z := by positivity
    rw [show (3 : ℕ) ^ (j + 3) * z = 3 * (3 ^ (j + 2) * z) by rw [pow_succ]; ring] at hshape
    dsimp only [y]
    omega
  let t := y / 8
  have hy : y = 2 + 2 ^ 3 * t := by dsimp [t]; omega
  have hstop : shortcutStep^[3] y = 4 * C - 1 := by
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[3] 2 = 1 by decide,
      show shortcutSlope 3 2 = 3 by decide]
    rw [hy] at hlin
    norm_num at hlin
    omega
  rw [show j + 3 = 3 + j by omega, iterate_add_apply, hrun]
  exact hstop

theorem triplingAgreement_of_ternaryIntervalPhaseTwoLowerWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d g u v j z : ℕ} (hd : 6 ≤ d) (hg : 2 ≤ g) (hu : Odd u)
    (hshape : 3 ^ (d + 2) * u = 1 + 2 ^ g * v)
    (hmixer : 2 ^ (d + 4) * u = 3 ^ (j + 3) * z + 7)
    (hzero : j = 0 → 26 ≤ d ∨ (Even d ∧ 22 ≤ d))
    (hone : j = 1 → 18 ≤ d ∨ (Even d ∧ 14 ≤ d))
    (hadm : (2 ^ j * z) % 9 = 1) (haPrice : W (2 ^ j * z) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let b := 2 ^ d * u
  let C := 2 ^ (d + 2 - 3) * u
  have hscale : 32 * C = 2 ^ (d + 4) * u := by
    dsimp only [C]
    rw [show d + 4 = 5 + (d + 2 - 3) by omega, pow_add]
    norm_num
    ring
  have hC : 32 * C = 3 ^ (j + 3) * z + 7 := hscale.trans hmixer
  have hz : 0 < z := by by_contra! h; simp [show z = 0 by omega] at hC; omega
  have hWeight : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have huPrice : 38 * u < W b := (Nat.mul_lt_mul_of_pos_right
    ((by decide : 38 < (2 : ℕ) ^ 6).trans_le (Nat.pow_le_pow_right (by decide) hd)) hu.pos).trans_le hWeight
  have hleft := (ternaryLowerReplay_label hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu.pos huPrice)
  obtain ⟨k, y, hland, hy, hprice⟩ := triplingTernaryInterval_phaseTwoLowerReplay hd hu hmixer hzero hone
  have hL : shortcutStep^[k + j] (2 ^ j * z) = y := by
    rw [iterate_add_apply, shortcutFork_halvings, hland]
  exact triplingAgreement_of_ternaryIntervalWithReplay hp hW hu.pos hg (by omega : 3 ≤ d + 2)
    (Or.inl rfl) hshape hleft (by positivity) hadm haPrice hL hy (hprice.trans_le hWeight)
    (ternaryLowerReplay_label hp (ternaryLowerReplay_upper hz hC)) hbelow

private theorem ternaryLowerReplay_helperRaw {b p j z : ℕ} (hb : 0 < b)
    (hshape : 16 * b = 3 ^ (j + 3) * z + p) : 2 ^ j * z < b := by
  have hpow : (2 : ℕ) ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
  have hle : 27 * (2 ^ j * z) ≤ 16 * b := calc
    _ ≤ 27 * (3 ^ j * z) := Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right z hpow)
    _ = 3 ^ (j + 3) * z := by rw [pow_add]; norm_num; ring
    _ ≤ _ := by omega
  omega

def TriplingTernaryIntervalPhaseTwoLowerCovered (b : ℕ) : Prop :=
  ∃ d g u v j z : ℕ, 6 ≤ d ∧ 2 ≤ g ∧ Odd u ∧ b = 2 ^ d * u ∧
    3 ^ (d + 2) * u = 1 + 2 ^ g * v ∧ 2 ^ (d + 4) * u = 3 ^ (j + 3) * z + 7 ∧
    (j = 0 → 26 ≤ d ∨ (Even d ∧ 22 ≤ d)) ∧
    (j = 1 → 18 ≤ d ∨ (Even d ∧ 14 ≤ d)) ∧ (2 ^ j * z) % 9 = 1 ∧
    (let a := 2 ^ j * z
     (extendedTriplingWeight a = a ∧ (a % 4 ≠ 1 ∨ (3 * a + 1) % 512 = 128) ∧ a % 262144 ≠ 194543) ∨
       1048576 * a < b)

theorem triplingAgreement_of_ternaryIntervalPhaseTwoLowerCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingTernaryIntervalPhaseTwoLowerCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, g, u, v, j, z, hd, hg, hu, rfl, hshape, hmixer, hzero, hone, hadm, hlight⟩ := h
  let b := 2 ^ d * u
  let a := 2 ^ j * z
  have hb : 0 < b := by have := hu.pos; dsimp only [b]; positivity
  have hWeight : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hbudget : W a < W b := by
    rcases hlight with ⟨he, hc, hr⟩ | hcap
    · have hraw : 16 * b = 3 ^ (j + 3) * z + 7 := by
        rw [← hmixer, pow_add]
        dsimp only [b]
        norm_num
        ring
      exact (hW.2.2 a he hc hr).trans_lt ((ternaryLowerReplay_helperRaw hb hraw).trans_le hWeight)
    · exact (hW.2.1 a).trans_lt (hcap.trans_le hWeight)
  exact triplingAgreement_of_ternaryIntervalPhaseTwoLowerWithPrice hp hW hd hg hu hshape hmixer
    hzero hone hadm hbudget hbelow

#print axioms triplingRationalReference_landOneThenCycles
#print axioms triplingTernaryInterval_smallIndexReplay
#print axioms triplingTernaryInterval_phaseTwoLowerReplay
#print axioms triplingAgreement_of_ternaryIntervalPhaseTwoLowerWithPrice
#print axioms triplingAgreement_of_ternaryIntervalPhaseTwoLowerCovered

end CollatzConjecture
