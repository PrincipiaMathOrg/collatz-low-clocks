import Collatz.Community.Ledger.Ray40IntervalOriginalCore

/-!
# Priced selector fork and full ray-40 depth-8480 exclusion

Formalizes `n-b4d38f74c0` (part `lean-6fa87adfdc36`).

For `t = 1 + 8 * v`, `B = Ray40IntervalGeometry.buyer v`, `x = Ray40IntervalGeometry.terminal v = 1 + 4^k * w`
(`k ≥ 1`, `w ≥ 1`), set `q = 3^k * w`, `a = q + 1 = 2^e * m` (`m` odd positive), and `C = 3^e * m`.
- Exact factored uniform stock bound `stock n ≤ 152 * A * n` (retaining the factors of
  `Row314Word.universal_stock`) and `old n ≤ K * 152 * A * n`, where `A = Ray40IntervalCorePrice.A`.
- Exact monotone bounds `152 * A * (3^k + 1) ≤ 2^30 * 5387 * 4^k` for all `k ≥ 4215` and
  `A * 196609 * (3^k + 1) ≤ 2^30 * 5387 * 4^k` for all `k ≥ 4240`.
- Elementary fork at `R % 4 = 3`: `T^[2] (R - 1) = T^[2] (3 * R - 1) = (3 * R - 1) / 4`.
  - `C % 4 = 1`: `3 * a - 1` and `9 * a - 1` meet at exact clock `e + 2`; one old-price
    comparison at `a` pays `B` whenever `old a < old B` (and unconditionally for all `k ≥ 4215`).
  - `C % 4 = 3`: `3 * a - 1` and `q = a - 1` meet at exact clock `e + 2`; the old row-10
    interval covers both `q` and `a` for all `k ≥ 4240`.
- Combining both cases yields full original-wallet support on `terminal v % 2^8480 = 1`.
  (The downstream `¬Live` / `¬Source` corollaries via `Collatz.Ledger.Row314Ray40SmallOdd` were
  verified separately in standalone hosted check `fdbb1d0a12d54cbb890b808ce33f06aa`, as
  `Collatz.Community` currently imports `Collatz.Community.Ledger.Row314BatchShieldGeometry`
  and cannot simultaneously import `Collatz.Ledger.Row314BatchShieldGeometry`.)
-/

namespace CollatzConjecture.Ray40PricedSelectorFork
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (A old row_fee coefficient_pos rayBuyer buyer_fee)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open Row314CommonRank (Below)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra

noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

/-- Exact factored uniform stock bound retaining the intermediate factors of
`Row314Word.universal_stock`. -/
theorem stock_le (d : ℕ) : stock d ≤ 152 * A * d := by
  let a := TriplingNineStackedThree.weight 5 * 152
  let b := ThreeLowPairRank.step budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have low : TriplingNineStackedThree.rank d ≤ a * d := by
    unfold TriplingNineStackedThree.rank
    split
    · exact Nat.mul_le_mul_right d ((rank_cap d).trans
        (Nat.le_mul_of_pos_right _ (by decide : 0 < 152)))
    · exact (Nat.mul_assoc ..).symm.le
  have prior : ThreeRow303Closed.weight d ≤ (b * b * cap * a) * d := by
    refine (Nat.mul_le_mul (factor_bound budget d)
      ((cap_bound d).trans (Nat.mul_le_mul_left _ low))).trans_eq ?_
    simp only [b, Nat.mul_assoc]
  have row : Row224FourHeights.weight scale d ≤ scale^4 * ThreeRow303Closed.weight d :=
    bound _ _ (fun u => Nat.pow_le_pow_right (by decide : 0 < scale)
      (Row224FourHeights.grade_le u)) d
  have coeff : m * scale^4 * (b * b * cap * a) = 152 * A := by
    have roof : m * scale^4 = 2^1119 := by decide +kernel
    have capValue : cap = 324518553658426726783156020576256 *
        221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
      decide +kernel
    rw [roof, capValue]
    simp only [a, b, A, ThreeLowPairRank.step, ThreeLowPairRank.tariff,
      ThreeRow303Closed.budget, TriplingNineStackedThree.weight, pow_two]
    ac_rfl
  calc
    stock d ≤ m * Row224FourHeights.weight scale d :=
      ThreeRow314Price.weight_le tariff.bounded d
    _ ≤ m * (scale^4 * ((b * b * cap * a) * d)) :=
      Nat.mul_le_mul_left _ (row.trans (Nat.mul_le_mul_left _ prior))
    _ = (m * scale^4 * (b * b * cap * a)) * d := by simp only [Nat.mul_assoc]
    _ = 152 * A * d := by rw [coeff]

/-- Uniform old-rank bound covering both retained and discounted branches. -/
theorem old_le (n : ℕ) : old n ≤ K * 152 * A * n := by
  classical
  have kp : 0 < K := Nat.succ_pos _
  have ap : 0 < A := by unfold A; positivity
  have hKA : 1 ≤ K * 152 * A := by
    have : 0 < K * 152 * A := Nat.mul_pos (Nat.mul_pos kp (by decide)) ap
    omega
  by_cases marked : Mark n
  · rw [show old n = n from Row314CostlyTerminalLift.at_discount marked]
    simpa only [one_mul] using Nat.mul_le_mul_right n hKA
  · rw [show old n = K * stock n from Row314CostlyTerminalLift.at_retained marked]
    calc
      K * stock n ≤ K * (152 * A * n) := Nat.mul_le_mul_left K (stock_le n)
      _ = K * 152 * A * n := by simp only [Nat.mul_assoc]

theorem bound_4215 : 152 * A * (3^4215 + 1) ≤ 2^30 * 5387 * 4^4215 := by decide +kernel
theorem bound_4240 : A * 196609 * (3^4240 + 1) ≤ 2^30 * 5387 * 4^4240 := by decide +kernel

theorem monotone_pow_bound {M N k0 k : ℕ}
    (h0 : M * (3^k0 + 1) ≤ N * 4^k0) (hk : k0 ≤ k) :
    M * (3^k + 1) ≤ N * 4^k := by
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k _ ih =>
    have hstep : 3^(k + 1) + 1 ≤ 4 * (3^k + 1) := by
      rw [pow_succ']
      omega
    calc
      M * (3^(k + 1) + 1) ≤ M * (4 * (3^k + 1)) := Nat.mul_le_mul_left M hstep
      _ = 4 * (M * (3^k + 1)) := by ring
      _ ≤ 4 * (N * 4^k) := Nat.mul_le_mul_left 4 ih
      _ = N * 4^(k + 1) := by rw [pow_succ']; ring

theorem bound_ge_4215 {k : ℕ} (hk : 4215 ≤ k) :
    152 * A * (3^k + 1) ≤ 2^30 * 5387 * 4^k :=
  monotone_pow_bound bound_4215 hk

theorem bound_ge_4240 {k : ℕ} (hk : 4240 ≤ k) :
    A * 196609 * (3^k + 1) ≤ 2^30 * 5387 * 4^k :=
  monotone_pow_bound bound_4240 hk

private theorem shortcutStep_odd_sub_one {s : ℕ} (hs : 0 < s) :
    shortcutStep (2 * s - 1) = 3 * s - 1 := by
  have hodd : (2 * s - 1) % 2 ≠ 0 := by omega
  simp only [shortcutStep, Nat.even_iff, ite_eq_right hodd]
  omega

/-- Iterated odd-shortcut lifting for `j * 2^e * m - 1`, valid for all `e ≥ 0`. -/
theorem dyadic_sub_one (e j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    shortcutStep^[e] (j * 2^e * m - 1) = j * 3^e * m - 1 := by
  induction e generalizing j with
  | zero => simp
  | succ e ih =>
    rw [iterate_succ_apply]
    have harg : j * 2^(e + 1) * m - 1 = 2 * (j * 2^e * m) - 1 := by
      rw [pow_succ']
      ring_nf
    rw [harg, shortcutStep_odd_sub_one (by positivity)]
    have hnext : 3 * (j * 2^e * m) - 1 = (3 * j) * 2^e * m - 1 := by ring_nf
    rw [hnext, ih (3 * j) (by positivity)]
    rw [pow_succ']
    ring_nf

/-- Elementary two-step shortcut fork for `R % 4 = 3`. -/
theorem fork_two {R : ℕ} (hR : R % 4 = 3) :
    shortcutStep^[2] (R - 1) = (3 * R - 1) / 4 ∧
    shortcutStep^[2] (3 * R - 1) = (3 * R - 1) / 4 := by
  obtain ⟨u, hu⟩ : ∃ u, R = 4 * u + 3 := ⟨R / 4, by omega⟩
  subst hu
  have s1 : shortcutStep (4 * u + 3 - 1) = 2 * u + 1 := by
    have hev : (4 * u + 3 - 1) % 2 = 0 := by omega
    simp only [shortcutStep, Nat.even_iff, ite_eq_left hev]
    omega
  have s2 : shortcutStep (2 * u + 1) = 3 * u + 2 := by
    have hodd : (2 * u + 1) % 2 ≠ 0 := by omega
    simp only [shortcutStep, Nat.even_iff, ite_eq_right hodd]
    omega
  have t1 : shortcutStep (3 * (4 * u + 3) - 1) = 6 * u + 4 := by
    have hev : (3 * (4 * u + 3) - 1) % 2 = 0 := by omega
    simp only [shortcutStep, Nat.even_iff, ite_eq_left hev]
    omega
  have t2 : shortcutStep (6 * u + 4) = 3 * u + 2 := by
    have hev : (6 * u + 4) % 2 = 0 := by omega
    simp only [shortcutStep, Nat.even_iff, ite_eq_left hev]
    omega
  have hdiv : (3 * (4 * u + 3) - 1) / 4 = 3 * u + 2 := by omega
  constructor
  · rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply, iterate_one, s1, s2, hdiv]
  · rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply, iterate_one, t1, t2, hdiv]

/-- Opposite selector (`C % 4 = 1`): `3 * a - 1` and `9 * a - 1` meet at exact clock `e + 2`. -/
theorem fork_mod_one {a e m : ℕ} (ha : a = 2^e * m) (hm : 0 < m)
    (hC : (3^e * m) % 4 = 1) :
    shortcutStep^[e + 2] (3 * a - 1) = shortcutStep^[e + 2] (9 * a - 1) := by
  have h1 : shortcutStep^[e] (3 * a - 1) = 3 * (3^e * m) - 1 := by
    rw [ha]
    simpa only [Nat.mul_assoc] using dyadic_sub_one e 3 m (by decide) hm
  have h2 : shortcutStep^[e] (9 * a - 1) = 3 * (3 * (3^e * m)) - 1 := by
    rw [ha]
    have eq9 : 9 * 3^e * m = 3 * (3 * (3^e * m)) := by ring
    simpa only [Nat.mul_assoc, eq9] using dyadic_sub_one e 9 m (by decide) hm
  have hR : (3 * (3^e * m)) % 4 = 3 := by omega
  have ⟨fl, fr⟩ := fork_two hR
  rw [show e + 2 = 2 + e by omega, iterate_add_apply, iterate_add_apply, h1, h2, fl, fr]

/-- Interval selector (`C % 4 = 3`): `3 * a - 1` and `q = a - 1` meet at exact clock `e + 2`. -/
theorem fork_mod_three {a e m : ℕ} (ha : a = 2^e * m) (hm : 0 < m)
    (hC : (3^e * m) % 4 = 3) :
    shortcutStep^[e + 2] (3 * a - 1) = shortcutStep^[e + 2] (a - 1) := by
  have h1 : shortcutStep^[e] (3 * a - 1) = 3 * (3^e * m) - 1 := by
    rw [ha]
    simpa only [Nat.mul_assoc] using dyadic_sub_one e 3 m (by decide) hm
  have h2 : shortcutStep^[e] (a - 1) = 3^e * m - 1 := by
    rw [ha]
    simpa only [one_mul] using dyadic_sub_one e 1 m (by decide) hm
  have ⟨fl, fr⟩ := fork_two hC
  rw [show e + 2 = 2 + e by omega, iterate_add_apply, iterate_add_apply, h1, h2, fl, fr]

theorem fork_mod_one_meets {a e m : ℕ} (ha : a = 2^e * m) (hm : 0 < m)
    (hC : (3^e * m) % 4 = 1) : Meets (3 * a - 1) (9 * a - 1) :=
  ⟨e + 2, e + 2, fork_mod_one ha hm hC⟩

theorem fork_mod_three_meets {a e m : ℕ} (ha : a = 2^e * m) (hm : 0 < m)
    (hC : (3^e * m) % 4 = 3) : Meets (3 * a - 1) (a - 1) :=
  ⟨e + 2, e + 2, fork_mod_three ha hm hC⟩

theorem dyadic_split (a : ℕ) (ha : 0 < a) :
    ∃ e m, 0 < m ∧ m % 2 = 1 ∧ a = 2^e * m := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hev : a % 2 = 0
    · obtain ⟨e, m, hm, hodd, eq⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨e + 1, m, hm, hodd, ?_⟩
      rw [pow_succ', Nat.mul_assoc, ← eq]
      omega
    · exact ⟨0, a, ha, by omega, by simp⟩

private theorem labels_of_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

private theorem labels_of_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y :=
  (labels_of_iter inv x i).trans (h ▸ (labels_of_iter inv y j).symm)

private theorem buyer_chart_eq (v : ℕ) : buyer v = rayBuyer (1 + 8 * v) := by
  unfold buyer rayBuyer
  ring

private theorem buyer_size_lt {k v w : ℕ} (addr : terminal v = 1 + 4^k * w) :
    5387 * 4^k * w < buyer v := by
  have wide := Ray40IntervalGeometry.large_buyer v
  rw [addr] at wide
  have lt1 : 4^k * w < 1 + 4^k * w := by omega
  calc
    5387 * 4^k * w = 5387 * (4^k * w) := by ring
    _ < 5387 * (1 + 4^k * w) := Nat.mul_lt_mul_of_pos_left lt1 (by decide)
    _ < buyer v := wide

private theorem a_le_mul {k w : ℕ} (wp : 0 < w) :
    1 + 3^k * w ≤ (3^k + 1) * w := by
  calc
    1 + 3^k * w ≤ 1 * w + 3^k * w := Nat.add_le_add_right (by omega) _
    _ = (3^k + 1) * w := by ring

/-- General opposite-selector rule (for any `k ≥ 1`): if `C % 4 = 1`, `a % 9 = 1`, and
`old a < old (buyer v)`, a single old-price comparison at `a` pays `buyer v`. -/
theorem pay_mod_one_of_price {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k v w e m : ℕ} (hk : 0 < k) (addr : terminal v = 1 + 4^k * w)
    (ha : 1 + 3^k * w = 2^e * m) (hm : 0 < m) (hC : (3^e * m) % 4 = 1)
    (unit : (1 + 3^k * w) % 9 = 1) (fee : old (1 + 3^k * w) < old (buyer v))
    (below : Below old P (buyer v)) : Q P (buyer v) := by
  obtain ⟨lo, hi⟩ := Ray40IntervalGeometry.deep_endpoints hk addr
  let a := 1 + 3^k * w
  have hb : 2 + 3^(k + 1) * w = 3 * a - 1 := by
    have h : 2 + 3^(k + 1) * w + 1 = 3 * a := by dsimp only [a]; rw [pow_succ']; ring
    omega
  have hlo : P (buyer v) ↔ P a := labels_of_meet inv (j := 0) lo
  have hhi : P (9 * buyer v - 1) ↔ P (3 * a - 1) := labels_of_meet inv (j := 0) (hb ▸ hi)
  have hfork : P (3 * a - 1) ↔ P (9 * a - 1) := labels_of_meet inv (fork_mod_one ha hm hC)
  have hcmp : P a ↔ P (9 * a - 1) := below a (by dsimp only [a]; positivity) unit fee
  exact hlo.trans (hcmp.trans (hfork.symm.trans hhi.symm))

/-- Strict old-price comparison at `a = 1 + 3^k * w` for all `k ≥ 4215`. -/
theorem price_mod_one {k v w : ℕ} (hk : 4215 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) :
    old (1 + 3^k * w) < old (buyer v) := by
  have kp : 0 < K := Nat.succ_pos _
  have buyer_price : old (buyer v) = K * (2^30 * buyer v) := by
    rw [buyer_chart_eq, buyer_fee]
  have hbound : 152 * A * (1 + 3^k * w) < 2^30 * buyer v := by
    calc
      152 * A * (1 + 3^k * w) ≤ 152 * A * ((3^k + 1) * w) :=
        Nat.mul_le_mul_left _ (a_le_mul wp)
      _ = (152 * A * (3^k + 1)) * w := by ac_rfl
      _ ≤ (2^30 * 5387 * 4^k) * w := Nat.mul_le_mul_right w (bound_ge_4215 hk)
      _ = 2^30 * (5387 * 4^k * w) := by ac_rfl
      _ < 2^30 * buyer v := Nat.mul_lt_mul_of_pos_left (buyer_size_lt addr) (by decide)
  calc
    old (1 + 3^k * w) ≤ K * 152 * A * (1 + 3^k * w) := old_le _
    _ = K * (152 * A * (1 + 3^k * w)) := by ac_rfl
    _ < K * (2^30 * buyer v) := Nat.mul_lt_mul_of_pos_left hbound kp
    _ = old (buyer v) := buyer_price.symm

/-- Opposite selector (`C % 4 = 1`) pays `buyer v` for every `k ≥ 4215`. -/
theorem pay_mod_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k v w e m : ℕ} (hk : 4215 ≤ k) (wp : 0 < w) (addr : terminal v = 1 + 4^k * w)
    (ha : 1 + 3^k * w = 2^e * m) (hm : 0 < m) (hC : (3^e * m) % 4 = 1)
    (below : Below old P (buyer v)) : Q P (buyer v) := by
  have h9 : 9 ∣ 3^k := by
    simpa only [show (3 : ℕ)^2 = 9 by decide] using Nat.pow_dvd_pow 3 (by omega : 2 ≤ k)
  obtain ⟨r, hr⟩ := h9
  have unit : (1 + 3^k * w) % 9 = 1 := by
    rw [hr, Nat.mul_assoc]
    omega
  exact pay_mod_one_of_price inv (by omega) addr ha hm hC unit (price_mod_one hk wp addr) below

/-- General interval-selector rule (`C % 4 = 3`): whenever the old row-10 interval fits up to `a`,
it covers both `q = a - 1` and `a`, paying `buyer v`. -/
theorem pay_mod_three_of_room {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k v w e m : ℕ} (hk : 0 < k) (wp : 0 < w) (addr : terminal v = 1 + 4^k * w)
    (ha : 1 + 3^k * w = 2^e * m) (hm : 0 < m) (hC : (3^e * m) % 4 = 3)
    (room : K * A * (196609 * (1 + 3^k * w)) ≤ old (buyer v))
    (below : Below old P (buyer v)) : Q P (buyer v) := by
  obtain ⟨lo, hi⟩ := Ray40IntervalGeometry.deep_endpoints hk addr
  let q := 3^k * w
  let a := 1 + q
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hb : 2 + 3^(k + 1) * w = 3 * a - 1 := by
    have h : 2 + 3^(k + 1) * w + 1 = 3 * a := by dsimp only [a, q]; rw [pow_succ']; ring
    omega
  have labels := EvenCoverCert.invariant_below_of_low0 inv a (fun j address =>
    below _ (by omega) (by omega) (by
      rw [row_fee]
      exact (Nat.mul_lt_mul_of_pos_left address coefficient_pos).trans_le room))
  have ha1 : P a ↔ P 1 := labels a (by dsimp only [a]; positivity) le_rfl
  have hq1 : P q ↔ P 1 := labels q hq_pos (by dsimp only [a]; omega)
  have hlo : P (buyer v) ↔ P a := labels_of_meet inv (j := 0) lo
  have hhi : P (9 * buyer v - 1) ↔ P (3 * a - 1) := labels_of_meet inv (j := 0) (hb ▸ hi)
  have hfork : P (3 * a - 1) ↔ P q := by
    have heq : a - 1 = q := by dsimp only [a]; omega
    exact labels_of_meet inv (heq ▸ fork_mod_three ha hm hC)
  exact hlo.trans (ha1.trans (hq1.symm.trans (hfork.symm.trans hhi.symm)))

/-- Exact row-10 interval room at `a = 1 + 3^k * w` for all `k ≥ 4240`. -/
theorem room_mod_three {k v w : ℕ} (hk : 4240 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) :
    K * A * (196609 * (1 + 3^k * w)) ≤ old (buyer v) := by
  have buyer_price : old (buyer v) = K * (2^30 * buyer v) := by
    rw [buyer_chart_eq, buyer_fee]
  calc
    K * A * (196609 * (1 + 3^k * w))
        ≤ K * A * (196609 * ((3^k + 1) * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (a_le_mul wp))
    _ = K * ((A * 196609 * (3^k + 1)) * w) := by ac_rfl
    _ ≤ K * ((2^30 * 5387 * 4^k) * w) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (bound_ge_4240 hk))
    _ = K * (2^30 * (5387 * 4^k * w)) := by ac_rfl
    _ ≤ K * (2^30 * buyer v) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (buyer_size_lt addr).le)
    _ = old (buyer v) := buyer_price.symm

/-- Interval selector (`C % 4 = 3`) pays `buyer v` for every `k ≥ 4240`. -/
theorem pay_mod_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k v w e m : ℕ} (hk : 4240 ≤ k) (wp : 0 < w) (addr : terminal v = 1 + 4^k * w)
    (ha : 1 + 3^k * w = 2^e * m) (hm : 0 < m) (hC : (3^e * m) % 4 = 3)
    (below : Below old P (buyer v)) : Q P (buyer v) :=
  pay_mod_three_of_room inv (by omega) wp addr ha hm hC (room_mod_three hk wp addr) below

/-- Full original-wallet payment for every `k ≥ 4240` (`terminal v % 4^k = 1`). -/
theorem old_pay_ge_4240 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k v : ℕ} (hk : 4240 ≤ k) (phase : terminal v % 4^k = 1)
    (below : Below old P (buyer v)) : Q P (buyer v) := by
  obtain ⟨w, wp, addr⟩ := Ray40IntervalGeometry.chart k v phase
  obtain ⟨e, m, hm, hodd, ha⟩ := dyadic_split (1 + 3^k * w) (by positivity)
  have hCodd : Odd (3^e * m) :=
    ((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hodd)
  have hCmod : (3^e * m) % 4 = 1 ∨ (3^e * m) % 4 = 3 := by
    have h2 : (3^e * m) % 2 = 1 := Nat.odd_iff.mp hCodd
    omega
  rcases hCmod with h1 | h3
  · exact pay_mod_one inv (by omega) wp addr ha hm h1 below
  · exact pay_mod_three inv hk wp addr ha hm h3 below

/-- Full original-wallet payment on the ray-40 depth-8480 cylinder `terminal v % 2^8480 = 1`. -/
theorem old_pay_8480 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (v : ℕ) (phase : terminal v % 2^8480 = 1) (below : Below old P (buyer v)) :
    Q P (buyer v) := by
  have power : (4 : ℕ)^4240 = 2^8480 := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  exact old_pay_ge_4240 inv le_rfl (power.symm ▸ phase) below

/-- Original-wallet support (definitionally `Row314CertifiedBudgetRank.Supports old (buyer v) (old (buyer v))`)
on the full depth-8480 cylinder. -/
theorem old_support_8480 (v : ℕ) (phase : terminal v % 2^8480 = 1) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y % 9 = 1 → old y < old (buyer v) → Q P y) → Q P (buyer v) :=
  fun _ inv below => old_pay_8480 inv v phase below

/-- Original-wallet support on the opposite selector (`C % 4 = 1`) for all `k ≥ 4215`. -/
theorem old_support_mod_one {k v w e m : ℕ} (hk : 4215 ≤ k) (wp : 0 < w)
    (addr : terminal v = 1 + 4^k * w) (ha : 1 + 3^k * w = 2^e * m)
    (hm : 0 < m) (hC : (3^e * m) % 4 = 1) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y % 9 = 1 → old y < old (buyer v) → Q P y) → Q P (buyer v) :=
  fun _ inv below => pay_mod_one inv hk wp addr ha hm hC below

#print axioms stock_le
#print axioms old_le
#print axioms bound_4215
#print axioms bound_4240
#print axioms bound_ge_4215
#print axioms bound_ge_4240
#print axioms dyadic_sub_one
#print axioms fork_two
#print axioms fork_mod_one
#print axioms fork_mod_three
#print axioms fork_mod_one_meets
#print axioms fork_mod_three_meets
#print axioms dyadic_split
#print axioms pay_mod_one_of_price
#print axioms price_mod_one
#print axioms pay_mod_one
#print axioms pay_mod_three_of_room
#print axioms room_mod_three
#print axioms pay_mod_three
#print axioms old_pay_ge_4240
#print axioms old_pay_8480
#print axioms old_support_8480
#print axioms old_support_mod_one
end CollatzConjecture.Ray40PricedSelectorFork
