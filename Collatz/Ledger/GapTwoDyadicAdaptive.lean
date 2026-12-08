import Collatz.Ledger.GapTwoQuarterCenter
import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.GapTwoTernaryShallowReturn

/-! Deep dyadic shadows reduce to shorter dyadic shadows through the
quarter-centered comparison and its two even witnesses. -/

namespace CollatzConjecture

open Function

private abbrev GapTwoComparisonFor (P : ℕ → Prop) (z : ℕ) := P z ↔ P (9 * z + 2)

private abbrev GapTwoComparison := GapTwoComparisonFor HasBoundedOrbit

private abbrev GapTwoEvenAwayFor (P : ℕ → Prop) :=
  ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → ¬ 128 ∣ b + 10 → GapTwoComparisonFor P b

private abbrev GapTwoQuarterFromEvenFor (P : ℕ → Prop) (L : ℕ) :=
  ∀ u : ℕ, 3 ^ L ∣ 4 * u + 1 →
    (∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → GapTwoComparisonFor P b) → GapTwoComparisonFor P u

private abbrev GapTwoQuarterFromEven := GapTwoQuarterFromEvenFor HasBoundedOrbit

private theorem adaptiveEndpoint {n x y : ℕ} (h : shortcutStep^[n] x = y) :
    HasBoundedOrbit x ↔ HasBoundedOrbit y :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := n) (u := 0)
    (by simpa only [Function.iterate_zero, id_eq] using h)

private theorem adaptiveStableEndpoint {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hP _)

theorem adaptive_odd_shift (h m : ℕ) (hm : 0 < m) :
    shortcutStep^[h] (2 ^ h * m - 1) = 3 ^ h * m - 1 := by
  have hp : (2 : ℕ) ^ h * m - 1 + 1 = 2 ^ h * m := by
    have : 0 < (2 : ℕ) ^ h * m := by positivity
    omega
  have hd : 2 ^ h ∣ 2 ^ h * m - 1 + 1 := ⟨m, hp⟩
  have hs := shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one hd)
  rw [hp, mul_left_comm] at hs
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ h) hs
  omega

private theorem adaptive_minusSeven_block (m : ℕ) (hm : 0 < m) :
    shortcutStep^[3] (9 * (8 * m - 1) + 2) = 9 * (9 * m - 1) + 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [show 9 * (8 * k.succ - 1) + 2 = 65 + 2 ^ 3 * (9 * k) by omega,
    shortcutIterate_add_pow, show shortcutStep^[3] 65 = 74 by decide,
    show shortcutSlope 3 65 = 9 by decide]
  omega

private theorem adaptive_minusSeven_blocks (q m : ℕ) (hm : 0 < m) :
    shortcutStep^[3 * q] (9 * (8 ^ q * m - 1) + 2) = 9 * (9 ^ q * m - 1) + 2 := by
  induction q generalizing m with
  | zero => simp
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 3 by omega, iterate_add_apply]
    rw [show (8 : ℕ) ^ (q + 1) * m = 8 * (8 ^ q * m) by rw [pow_succ]; ring,
      adaptive_minusSeven_block _ (by positivity)]
    rw [show (9 : ℕ) * (8 ^ q * m) = 8 ^ q * (9 * m) by ring,
      ih (9 * m) (by positivity)]
    rw [show (9 : ℕ) ^ q * (9 * m) = 9 ^ (q + 1) * m by rw [pow_succ]; ring]

private theorem adaptive_quarter_parameter {z r : ℕ} (hd : 4 * r + 1 ∣ 4 * z + 1) :
    ∃ k : ℕ, z = r + (4 * r + 1) * k := by
  obtain ⟨q, hq⟩ := hd
  have hlinear : 4 * z + 1 = 4 * (r * q) + q := by rw [hq]; ring
  let k := q / 4
  have hmod : q % 4 = 1 := by omega
  have hsplit : q = 1 + 4 * k := by
    have h := Nat.mod_add_div q 4
    rw [hmod] at h
    exact h.symm
  have hzeq : 4 * z + 1 = 4 * (r + (4 * r + 1) * k) + 1 := by
    rw [hq, hsplit]
    ring
  exact ⟨k, by omega⟩

private theorem adaptive_quarter_even {z : ℕ} (hd : 3 ^ 20 ∣ 4 * z + 1)
    (heven : ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → GapTwoComparison b) :
    GapTwoComparison z := by
  rw [show (3 : ℕ) ^ 20 = 4 * 871696100 + 1 by norm_num] at hd
  obtain ⟨k, hz⟩ := adaptive_quarter_parameter hd
  rw [show 4 * (871696100 : ℕ) + 1 = 3486784401 by decide] at hz
  subst z
  obtain ⟨_, _, ha3, hb3, ha, hab, hb⟩ := shortcut_gapTwo_quarterCenter_chain k
  have haeven : (644972528 + 2579890176 * k) % 2 = 0 := by omega
  have hbeven : (805306310 + 3221225472 * k) % 2 = 0 := by omega
  exact (adaptiveEndpoint ha).symm.trans ((heven _ ha3 haeven).trans
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 17) (u := 30) hab).trans
      ((heven _ hb3 hbeven).symm.trans (adaptiveEndpoint hb))))

private theorem adaptive_phase_comparison {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) : (P (4 * k) ↔ P (12 * k + 2)) ↔ GapTwoComparisonFor P k := by
  have hleft : shortcutStep^[2] (4 * k) = k := by
    rw [show 4 * k = 0 + 2 ^ 2 * k by ring, shortcutIterate_add_pow]
    simp [show shortcutStep^[2] 0 = 0 by decide, show shortcutSlope 2 0 = 1 by decide]
  have hright : shortcutStep^[2] (12 * k + 2) = 9 * k + 2 := by
    rw [show 12 * k + 2 = 2 + 2 ^ 2 * (3 * k) by ring, shortcutIterate_add_pow]
    rw [show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  exact iff_congr (adaptiveStableEndpoint hP hleft) (adaptiveStableEndpoint hP hright)

theorem adaptive_free_phase {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {x : ℕ} (hx : x % 4 = 3) : P (x - 1) ↔ P (3 * x - 1) := by
  let k := x / 4
  have hk : x = 4 * k + 3 := by dsimp [k]; omega
  have hleft : shortcutStep^[2] (x - 1) = 3 * k + 2 := by
    rw [show x - 1 = 2 + 2 ^ 2 * k by omega, shortcutIterate_add_pow]
    rw [show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  have hright : shortcutStep^[2] (3 * x - 1) = 3 * k + 2 := by
    rw [show 3 * x - 1 = 8 + 2 ^ 2 * (3 * k) by omega, shortcutIterate_add_pow]
    rw [show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide]
    ring
  exact (adaptiveStableEndpoint hP hleft).trans (adaptiveStableEndpoint hP hright).symm

private theorem adaptive_adjacent_phase {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {x : ℕ} (hx : Odd x) (hcmp : ∀ k : ℕ, x = 4 * k + 1 → GapTwoComparisonFor P k) :
    P (x - 1) ↔ P (3 * x - 1) := by
  have hxodd := Nat.odd_iff.mp hx
  let k := x / 4
  by_cases h : x % 4 = 3
  · exact adaptive_free_phase hP h
  have hk : x = 4 * k + 1 := by dsimp [k]; omega
  rw [show x - 1 = 4 * k by omega, show 3 * x - 1 = 12 * k + 2 by omega]
  exact (adaptive_phase_comparison hP k).mpr (hcmp k hk)

private theorem adaptive_power_chain {P : ℕ → Prop} {n m : ℕ} (q : ℕ)
    (hstep : ∀ i : ℕ, n ≤ i → i < n + q →
      (P (3 ^ i * m - 1) ↔ P (3 ^ (i + 1) * m - 1))) :
    P (3 ^ n * m - 1) ↔ P (3 ^ (n + q) * m - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hprefix := ih fun i hi hj => hstep i hi (by omega)
    have hnext := hstep (n + q) (by omega) (by omega)
    exact hprefix.trans (by simpa only [Nat.add_assoc] using hnext)

private theorem adaptive_three_dvd_cofactor {z H m : ℕ} (hz : z % 3 = 2)
    (hfac : z + 1 = 2 ^ H * m) : 3 ∣ m := by
  have hd : 3 ∣ 2 ^ H * m := hfac ▸ Nat.dvd_of_mod_eq_zero (by omega : (z + 1) % 3 = 0)
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left fun h =>
    (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)

theorem adaptive_exists_odd_part (n : ℕ) (hn : 0 < n) :
    ∃ H m : ℕ, n = 2 ^ H * m ∧ Odd m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : Odd n
    · exact ⟨0, n, by simp, ho⟩
    have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
    have hhalf : 0 < n / 2 ∧ n / 2 < n := by omega
    obtain ⟨H, m, heq, hm⟩ := ih (n / 2) hhalf.2 hhalf.1
    refine ⟨H + 1, m, ?_, hm⟩
    rw [pow_succ, show 2 ^ H * 2 * m = 2 * (2 ^ H * m) by ring, ← heq]
    omega

theorem adaptive_not_dvd_of_short {r m cap : ℕ} (hr : r < cap) (hm : Odd m) :
    ¬ 2 ^ cap ∣ 2 ^ r * m := by
  intro hd
  have he : 2 ^ (r + 1) ∣ 2 ^ r * m := (pow_dvd_pow 2 (by omega : r + 1 ≤ cap)).trans hd
  obtain ⟨k, hk⟩ := he
  rw [pow_succ, mul_assoc] at hk
  have hc := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ r) hk
  have ho := Nat.odd_iff.mp hm
  omega

private theorem adaptive_of_phase_chain {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {z H m : ℕ} (hz : z % 3 = 2)
    (hfac : z + 1 = 2 ^ H * m) (hm : Odd m)
    (hshallow : ∀ b : ℕ, b + 1 = 2 ^ (H % 3) * (9 ^ (H / 3) * m) →
      b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 → GapTwoComparisonFor P b)
    (hphase : P (3 ^ (2 * (H / 3) + H % 3) * m - 1) ↔ P (3 ^ H * m - 1)) :
    GapTwoComparisonFor P z := by
  let q := H / 3
  let r := H % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hsplit : H = 3 * q + r := by dsimp [q, r]; omega
  have hmp : 0 < m := by have hx := Nat.odd_iff.mp hm; omega
  have hm3 := adaptive_three_dvd_cofactor hz hfac
  have hp₈ : (8 : ℕ) ^ q = 2 ^ (3 * q) := by rw [pow_mul]; norm_num
  have hp₉ : (9 : ℕ) ^ q = 3 ^ (2 * q) := by rw [pow_mul]; norm_num
  have hz' : z = 8 ^ q * (2 ^ r * m) - 1 := by
    rw [hsplit, pow_add, ← hp₈, mul_assoc] at hfac
    omega
  let W := 9 ^ q * (2 ^ r * m) - 1
  have hW : W + 1 = 2 ^ r * (9 ^ q * m) := by
    dsimp only [W]
    have hp : 0 < (9 : ℕ) ^ q * (2 ^ r * m) := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ (9 : ℕ) ^ q * (2 ^ r * m))]
    ring
  have hW3 : W % 3 = 2 := by
    have hwdiv : 3 ∣ W + 1 := by
      rw [hW]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm3 _) _
    have hw0 := Nat.mod_eq_zero_of_dvd hwdiv
    omega
  have hWodd : Odd ((9 : ℕ) ^ q * m) := ((by decide : Odd (9 : ℕ)).pow).mul hm
  have hWs : ¬ 2 ^ 3 ∣ W + 1 := by
    rw [hW]
    exact adaptive_not_dvd_of_short (by omega) hWodd
  have hhi : shortcutStep^[3 * q] (9 * z + 2) = 9 * W + 2 := by
    rw [hz']
    exact adaptive_minusSeven_blocks q (2 ^ r * m) (by positivity)
  have hlo : shortcutStep^[H] z = 3 ^ H * m - 1 := by
    rw [show z = 2 ^ H * m - 1 by omega]
    exact adaptive_odd_shift H m hmp
  have hthrough : shortcutStep^[r] W = 3 ^ (2 * q + r) * m - 1 := by
    rw [show W = 2 ^ r * (9 ^ q * m) - 1 by omega,
      adaptive_odd_shift r _ (by positivity), hp₉, pow_add]
    rw [show (3 : ℕ) ^ r * (3 ^ (2 * q) * m) = 3 ^ (2 * q) * 3 ^ r * m by ring]
  exact (adaptiveStableEndpoint hP hlo).trans (hphase.symm.trans
    ((adaptiveStableEndpoint hP hthrough).symm.trans
      ((hshallow W hW hW3 hWs).trans (adaptiveStableEndpoint hP hhi).symm)))

private theorem adaptive_even_of_shallow {P : ℕ → Prop}
    (hshallow : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 → GapTwoComparisonFor P b)
    (b : ℕ) (hb3 : b % 3 = 2) (hb2 : b % 2 = 0) : GapTwoComparisonFor P b := by
  apply hshallow b hb3
  intro hd
  have htwo : 2 ∣ b + 1 := (pow_dvd_pow 2 (by decide : 1 ≤ 3)).trans hd
  have hmod := Nat.mod_eq_zero_of_dvd htwo
  omega

private theorem adaptive_of_odd_part {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {L z H m : ℕ} (hquarter : GapTwoQuarterFromEvenFor P L) (hz : z % 3 = 2)
    (hdepth : L ≤ 2 * (H / 3) + H % 3 + 1)
    (hfac : z + 1 = 2 ^ H * m) (hm : Odd m)
    (hshallow : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 → GapTwoComparisonFor P b) :
    GapTwoComparisonFor P z := by
  apply adaptive_of_phase_chain hP hz hfac hm (fun b _ => hshallow b)
  let n := 2 * (H / 3) + H % 3
  have hm3 := adaptive_three_dvd_cofactor hz hfac
  have hclock : n + H / 3 = H := by dsimp only [n]; omega
  change P (3 ^ n * m - 1) ↔ P (3 ^ H * m - 1)
  rw [← hclock]
  apply adaptive_power_chain
  intro i hni _
  rw [pow_succ, show (3 : ℕ) ^ i * 3 * m = 3 * (3 ^ i * m) by ring]
  have hx : Odd ((3 : ℕ) ^ i * m) := ((by decide : Odd (3 : ℕ)).pow).mul hm
  apply adaptive_adjacent_phase hP hx
  intro k hk
  apply hquarter k _ (adaptive_even_of_shallow hshallow)
  rw [← hk]
  have hdiv : 3 ^ L ∣ 3 ^ i * m := by
    obtain ⟨t, ht⟩ := hm3
    rw [ht, show (3 : ℕ) ^ i * (3 * t) = 3 ^ (i + 1) * t by
      rw [pow_succ]; ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) t
  exact hdiv

private theorem adaptive_bounded_step (x : ℕ) :
    HasBoundedOrbit x ↔ HasBoundedOrbit (shortcutStep x) :=
  adaptiveEndpoint (show shortcutStep^[1] x = shortcutStep x by simp)

/-- A sufficiently deep dyadic shadow follows from the quarter transfer
and comparisons at dyadic depths zero through two. -/
theorem gapTwo_adaptive_of_oddPart {L z H m : ℕ}
    (hquarter : GapTwoQuarterFromEven L) (hz : z % 3 = 2)
    (hdepth : L ≤ 2 * (H / 3) + H % 3 + 1)
    (hfac : z + 1 = 2 ^ H * m) (hm : Odd m)
    (hshallow : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 → GapTwoComparison b) :
    GapTwoComparison z :=
  adaptive_of_odd_part adaptive_bounded_step hquarter hz hdepth hfac hm hshallow

/-- Transfer a quarter precision bound to a finite band of dyadic depths. -/
theorem gapTwo_iff_of_boundedDyadic {L cap : ℕ}
    (hcap : 3 ≤ cap) (hregular : ∀ H : ℕ, cap ≤ H → L ≤ 2 * (H / 3) + H % 3 + 1)
    (hquarter : GapTwoQuarterFromEven L)
    (hshort : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ cap ∣ b + 1 → GapTwoComparison b)
    {z : ℕ} (hz : z % 3 = 2) : GapTwoComparison z := by
  by_cases hd : 2 ^ cap ∣ z + 1
  · obtain ⟨m₀, hm₀⟩ := hd
    have hm₀p : 0 < m₀ := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.mul_zero] at hm₀
      omega
    obtain ⟨H, m, heq, hm⟩ := adaptive_exists_odd_part m₀ hm₀p
    have hfac : z + 1 = 2 ^ (cap + H) * m := by rw [hm₀, heq, pow_add, mul_assoc]
    have hshallow (b : ℕ) (hb : b % 3 = 2) (hs : ¬ 2 ^ 3 ∣ b + 1) :
        GapTwoComparison b := hshort b hb fun hd => hs ((pow_dvd_pow 2 hcap).trans hd)
    exact gapTwo_adaptive_of_oddPart hquarter hz (hregular _ (by omega)) hfac hm hshallow
  · exact hshort z hz hd

/-- The gap-two boundedness comparison only needs the dyadic range
`¬ 2^28 ∣ z+1`. -/
theorem gapTwo_iff_of_shortDyadic
    (hshort : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 28 ∣ b + 1 →
      (HasBoundedOrbit b ↔ HasBoundedOrbit (9 * b + 2))) {z : ℕ} (hz : z % 3 = 2) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) :=
  gapTwo_iff_of_boundedDyadic (L := 20) (by decide) (fun H h => by omega)
    (fun _ hd he => adaptive_quarter_even hd he) hshort hz

/-- A comparison proof restricted to short dyadic shadows would rule out
all divergent orbits. -/
theorem noDivergentOrbit_of_shortDyadicGapTwo
    (hshort : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 28 ∣ b + 1 →
      (HasBoundedOrbit b ↔ HasBoundedOrbit (9 * b + 2))) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_iff_nineMulAddTwo_bounded.mpr
  intro z hz
  exact (gapTwo_iff_of_shortDyadic hshort hz).mp

private theorem adaptive_minusTwo_trace {u : ℕ} (hu : 0 < u) :
    shortcutStep^[4] (16 * u - 2) = 27 * u - 1 ∧
      shortcutStep^[4] (9 * (16 * u - 2) + 2) = 9 * u - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  constructor
  · rw [show 16 * k.succ - 2 = 14 + 2 ^ 4 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 14 = 26 by decide, show shortcutSlope 4 14 = 27 by decide]
    omega
  · rw [show 9 * (16 * k.succ - 2) + 2 = 128 + 2 ^ 4 * (9 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 128 = 8 by decide,
      show shortcutSlope 4 128 = 1 by decide]
    omega

private theorem adaptive_minusTwelve_trace {u : ℕ} (hu : 0 < u) :
    shortcutStep^[13] (8192 * u - 12) = 3 ^ 9 * u - 1 ∧
      shortcutStep^[13] (9 * (8192 * u - 12) + 2) = 3 ^ 6 * u - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  constructor
  · rw [show 8192 * k.succ - 12 = 8180 + 2 ^ 13 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[13] 8180 = 19682 by decide,
      show shortcutSlope 13 8180 = 3 ^ 9 by decide]
    omega
  · rw [show 9 * (8192 * k.succ - 12) + 2 = 73622 + 2 ^ 13 * (9 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[13] 73622 = 728 by decide,
      show shortcutSlope 13 73622 = 3 ^ 4 by decide]
    omega

private theorem adaptive_pad_phase {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    (s j t : ℕ) (ht : 0 < t) : P (3 ^ j * (2 ^ s * t) - 1) ↔ P (3 ^ (s + j) * t - 1) := by
  have h := adaptive_odd_shift s (3 ^ j * t) (by positivity)
  rw [show (2 : ℕ) ^ s * (3 ^ j * t) = 3 ^ j * (2 ^ s * t) by ring,
    show (3 : ℕ) ^ s * (3 ^ j * t) = 3 ^ (s + j) * t by rw [pow_add, mul_assoc]] at h
  exact adaptiveStableEndpoint hP h

private theorem adaptive_exists_three_unit_part (n : ℕ) (hn : 0 < n) :
    ∃ j t : ℕ, n = 3 ^ j * t ∧ 0 < t ∧ ¬3 ∣ t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : 3 ∣ n
    · obtain ⟨m, hm⟩ := hd
      have hmp : 0 < m := by omega
      obtain ⟨j, t, hmt, ht, hu⟩ := ih m (by omega) hmp
      refine ⟨j + 1, t, ?_, ht, hu⟩
      rw [hm, hmt, pow_succ]
      ring
    · exact ⟨0, n, by simp, hn, hd⟩

private theorem adaptive_quarter_phase_seven {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {s t : ℕ} (ht : 0 < t) (hunit : ¬3 ∣ t)
    (hmod : (3 ^ (s + 7) * t) % 4 = 1)
    (heven : ∀ b < 8192 * (2 ^ s * t), b % 3 = 2 → b % 2 = 0 →
      ¬ 128 ∣ b + 10 → GapTwoComparisonFor P b) :
    P (3 ^ (s + 7) * t - 1) ↔ P (3 ^ (s + 8) * t - 1) := by
  let v := 2 ^ s * t
  have hvp : 0 < v := by dsimp only [v]; positivity
  have hvunit : v % 3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h : 3 ∣ 2 ^ s * t) with hd | hd
    · exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)
    · exact hunit hd
  by_cases hv : v % 3 = 2
  · let u := 2 ^ (s + 5) * t
    let w := 16 * u - 2
    have hu : u = 32 * v := by dsimp only [u, v]; rw [pow_add]; ring
    have hup : 0 < u := by omega
    obtain ⟨hleft, hright⟩ := adaptive_minusTwo_trace hup
    have haway : ¬ 128 ∣ w + 10 := by
      intro hd
      have he := Nat.mod_eq_zero_of_dvd hd
      dsimp only [w] at he
      rw [hu] at he
      omega
    have hlt : w < 8192 * (2 ^ s * t) := by
      change w < 8192 * v
      dsimp only [w]
      rw [hu]
      omega
    have hcmp := heven w hlt (by dsimp only [w]; rw [hu]; omega) (by dsimp only [w]; omega) haway
    have hL := (adaptiveStableEndpoint hP hleft).trans (adaptive_pad_phase hP (s + 5) 3 t ht)
    have hR := (adaptiveStableEndpoint hP hright).trans (adaptive_pad_phase hP (s + 5) 2 t ht)
    exact hR.symm.trans (hcmp.symm.trans hL)
  · have hv1 : v % 3 = 1 := by omega
    let w := 8192 * v - 12
    obtain ⟨hleft, hright⟩ := adaptive_minusTwelve_trace hvp
    have haway : ¬ 128 ∣ w + 10 := by
      intro hd
      have he := Nat.mod_eq_zero_of_dvd hd
      dsimp only [w] at he
      omega
    have hlt : w < 8192 * (2 ^ s * t) := by
      change 8192 * v - 12 < 8192 * v
      omega
    have hcmp := heven w hlt (by dsimp only [w]; omega) (by dsimp only [w]; omega) haway
    have hL := (adaptiveStableEndpoint hP hleft).trans (adaptive_pad_phase hP s 9 t ht)
    have hR := (adaptiveStableEndpoint hP hright).trans (adaptive_pad_phase hP s 6 t ht)
    have hbridge := hR.symm.trans (hcmp.symm.trans hL)
    let a := 3 ^ (s + 6) * t
    have ha₁ : 3 ^ (s + 7) * t = 3 * a := by dsimp only [a]; rw [pow_succ]; ring
    have ha₂ : 3 ^ (s + 8) * t = 9 * a := by
      rw [pow_succ, show (3 : ℕ) ^ (s + 7) * 3 * t = (3 ^ (s + 7) * t) * 3 by ring, ha₁]
      ring
    have ha₃ : 3 ^ (s + 9) * t = 27 * a := by
      rw [pow_succ, show (3 : ℕ) ^ (s + 8) * 3 * t = (3 ^ (s + 8) * t) * 3 by ring, ha₂]
      ring
    rw [ha₁] at hmod ⊢
    rw [ha₂]
    change P (a - 1) ↔ P (3 ^ (s + 9) * t - 1) at hbridge
    rw [ha₃] at hbridge
    have hfree₁ := adaptive_free_phase hP (x := a) (by omega)
    have hfree₂ := adaptive_free_phase hP (x := 9 * a) (by omega)
    rw [show 3 * (9 * a) = 27 * a by ring] at hfree₂
    exact hfree₁.symm.trans (hbridge.trans hfree₂.symm)

private theorem adaptive_quarter_seven_away {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {z : ℕ} (hdiv : 3 ^ 7 ∣ 4 * z + 1)
    (heven : GapTwoEvenAwayFor P) : GapTwoComparisonFor P z := by
  obtain ⟨m, hm⟩ := hdiv
  have hmp : 0 < m := by omega
  obtain ⟨s, t, hfac, ht, hunit⟩ := adaptive_exists_three_unit_part m hmp
  have h₁ : 4 * z + 1 = 3 ^ (s + 7) * t := by rw [hm, hfac, pow_add]; ring
  have h₂ : 3 ^ (s + 8) * t = 3 * (4 * z + 1) := by rw [h₁, pow_succ]; ring
  have hphase := adaptive_quarter_phase_seven hP ht hunit (by rw [← h₁]; omega)
    (fun b _ => heven b)
  rw [← h₁, h₂, show 4 * z + 1 - 1 = 4 * z by omega,
    show 3 * (4 * z + 1) - 1 = 12 * z + 2 by omega] at hphase
  exact (adaptive_phase_comparison hP z).mp hphase

private theorem adaptive_quarter_seven_of_even {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {z : ℕ} (hdiv : 3 ^ 7 ∣ 4 * z + 1)
    (heven : ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → GapTwoComparisonFor P b) : GapTwoComparisonFor P z :=
  adaptive_quarter_seven_away hP hdiv (fun b hc he _ => heven b hc he)

private theorem adaptive_two_three_parts (n : ℕ) (hn : 0 < n) :
    ∃ h s u, n = 2 ^ h * 3 ^ s * u ∧ Odd u ∧ ¬3 ∣ u := by
  obtain ⟨h, m, he, hm⟩ := adaptive_exists_odd_part n hn
  obtain ⟨s, u, hmu, hup, hunit⟩ := adaptive_exists_three_unit_part m hm.pos
  have huodd : Odd u := by
    have hv := Nat.odd_iff.mp hm
    have hthree : (3 : ℕ) ^ s % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
    rw [hmu, Nat.mul_mod, hthree, one_mul, Nat.mod_mod] at hv
    exact Nat.odd_iff.mpr hv
  exact ⟨h, s, u, by rw [he, hmu, mul_assoc], huodd, hunit⟩

private theorem adaptive_minusTen_phaseTransfer {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x)) {z x h s u : ℕ}
    (hz : z + 10 = 13824 * x) (hx : x = 2 ^ h * 3 ^ s * u) (hup : 0 < u)
    (hc : GapTwoComparisonFor P (256 * (48 * x) - 10))
    (hphase : P (3 ^ (h + s + 7) * u - 1) ↔ P (3 ^ (h + s + 8) * u - 1)) :
    GapTwoComparisonFor P z := by
  have hxp : 0 < x := by rw [hx]; positivity
  obtain ⟨h₁, h₂⟩ := shortcut_gapTwo_minusTen_afterEight (show 0 < 54 * x by omega)
  rw [show 256 * (54 * x) - 10 = z by omega] at h₁ h₂
  obtain ⟨h₃, h₄⟩ := shortcut_gapTwo_minusTen_afterEight (show 0 < 48 * x by omega)
  have hperiod : shortcutStep^[3] (9 * (27 * (48 * x) - 1) + 2) =
      9 * (27 * (54 * x) - 1) + 2 := by
    rw [show 27 * (48 * x) = 8 * (162 * x) by ring,
      show 27 * (54 * x) = 9 * (162 * x) by ring]
    exact adaptive_minusSeven_block _ (by omega)
  have hlow₁ := adaptive_odd_shift (h + 1) (3 ^ (s + 6) * u) (by positivity)
  rw [show (2 : ℕ) ^ (h + 1) * (3 ^ (s + 6) * u) = 27 * (54 * x) by
      rw [hx]; simp only [pow_add]; ring,
    show (3 : ℕ) ^ (h + 1) * (3 ^ (s + 6) * u) = 3 ^ (h + s + 7) * u by
      rw [← mul_assoc, ← pow_add, show h + 1 + (s + 6) = h + s + 7 by omega]] at hlow₁
  have hlow₂ := adaptive_odd_shift (h + 4) (3 ^ (s + 4) * u) (by positivity)
  rw [show (2 : ℕ) ^ (h + 4) * (3 ^ (s + 4) * u) = 27 * (48 * x) by
      rw [hx]; simp only [pow_add]; ring,
    show (3 : ℕ) ^ (h + 4) * (3 ^ (s + 4) * u) = 3 ^ (h + s + 8) * u by
      rw [← mul_assoc, ← pow_add, show h + 4 + (s + 4) = h + s + 8 by omega]] at hlow₂
  have hlow := (adaptiveStableEndpoint hP hlow₁).trans
    (hphase.trans (adaptiveStableEndpoint hP hlow₂).symm)
  exact (adaptiveStableEndpoint hP h₁).trans ((adaptiveStableEndpoint hP hperiod).symm.trans
    ((adaptiveStableEndpoint hP h₃).symm.trans (hc.trans ((adaptiveStableEndpoint hP h₄).trans
      (hlow.symm.trans (adaptiveStableEndpoint hP h₂).symm)))))

/-- In the deep minus-five tripling branch with extra ternary precision,
two smaller even comparisons suffice. The first follows the same signed
three-cycle and the second links adjacent phases of the signed fixed point. -/
theorem shortcutInvariant_gapTwo_minusTen_of_smallerEven {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hd : 13824 ∣ z + 10)
    (hsmall : ∀ c < z, c % 3 = 2 → c % 2 = 0 → (P c ↔ P (9 * c + 2))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨x, hz⟩ := hd
  have hxp : 0 < x := by omega
  obtain ⟨h, s, u, hx, huodd, hunit⟩ := adaptive_two_three_parts x hxp
  let c := 256 * (48 * x) - 10
  have hc : P c ↔ P (9 * c + 2) := hsmall c (by dsimp only [c]; omega)
    (by dsimp only [c]; omega) (by dsimp only [c]; omega)
  have hpow : (2 : ℕ) ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by decide) _
  have hxbound : (2 : ℕ) ^ (h + s) * u ≤ x := by
    rw [hx, pow_add]
    exact Nat.mul_le_mul_right u (Nat.mul_le_mul_left (2 ^ h) hpow)
  have hbudget : 8192 * (2 ^ (h + s) * u) < z :=
    (Nat.mul_le_mul_left _ hxbound).trans_lt (by omega)
  apply adaptive_minusTen_phaseTransfer hP hz hx huodd.pos hc
  by_cases hmod : 3 ^ (h + s + 7) * u % 4 = 3
  · have hf := adaptive_free_phase hP hmod
    rwa [show (3 : ℕ) * (3 ^ (h + s + 7) * u) = 3 ^ (h + s + 8) * u by
      rw [pow_succ]; ring] at hf
  have ho := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul huodd :
    Odd (3 ^ (h + s + 7) * u))
  exact adaptive_quarter_phase_seven hP huodd.pos hunit (by omega)
    (fun b hb h₃ h₂ _ => hsmall b (hb.trans hbudget) h₃ h₂)

private theorem adaptive_minusFiftyEight_shift {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    (j u : ℕ) (hup : 0 < u)
    (hc : GapTwoComparisonFor P (2 ^ 28 * (2 ^ j * (3 * u)) - 58)) :
    P (3 ^ (j + 15) * u - 1) ↔ P (3 ^ (j + 22) * u - 1) := by
  let v := 2 ^ j * (3 * u)
  have hv : 0 < v := by dsimp only [v]; positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hb : 2 ^ 28 * v - 58 = 268435398 + 2 ^ 28 * k := by
    rw [hk, Nat.succ_eq_add_one, mul_add]; norm_num; omega
  have hl : shortcutStep^[28] (2 ^ 28 * v - 58) = 3 ^ 21 * v - 1 := by
    rw [hb, shortcutIterate_add_pow, show shortcutStep^[28] 268435398 = 10460353202 by decide,
      show shortcutSlope 28 268435398 = 10460353203 by decide, hk]
    omega
  have hr : shortcutStep^[28] (9 * (2 ^ 28 * v - 58) + 2) = 3 ^ 14 * v - 1 := by
    rw [hb, show 9 * (268435398 + 2 ^ 28 * k) + 2 = 2415918584 + 2 ^ 28 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[28] 2415918584 = 4782968 by decide,
      show shortcutSlope 28 2415918584 = 531441 by decide, hk]
    omega
  have hpad (l : ℕ) : P (3 ^ l * v - 1) ↔ P (3 ^ (j + (l + 1)) * u - 1) := by
    rw [show (3 : ℕ) ^ l * v = 3 ^ (l + 1) * (2 ^ j * u) by
      dsimp only [v]; rw [pow_succ]; ring]
    exact adaptive_pad_phase hP j (l + 1) u hup
  exact ((adaptiveStableEndpoint hP hr).trans (hpad 14)).symm.trans
    (hc.symm.trans ((adaptiveStableEndpoint hP hl).trans (hpad 21)))

/-- With enough binary and ternary precision the same descent uses only
smaller bases with exactly one factor of two. -/
theorem shortcutInvariant_gapTwo_minusTen_of_smallerValuationOne {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hd : 2 ^ 20 * 3 ^ 7 ∣ z + 10)
    (hsmall : ∀ c < z, c % 3 = 2 → c % 4 = 2 → (P c ↔ P (9 * c + 2))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨n, hn⟩ := hd
  have hn0 : 0 < n := by norm_num at hn; omega
  obtain ⟨h, s, u, hparts, huodd, _⟩ := adaptive_two_three_parts n hn0
  let x := 2 ^ (h + 11) * 3 ^ (s + 4) * u
  have hxp : 0 < x := by dsimp only [x]; have := huodd.pos; positivity
  have hz : z + 10 = 13824 * x := by rw [hn, hparts]; dsimp only [x]; simp only [pow_add]; ring
  let c := 256 * (48 * x) - 10
  have hc : P c ↔ P (9 * c + 2) := hsmall c (by dsimp only [c]; omega)
    (by dsimp only [c]; omega) (by dsimp only [c]; omega)
  apply adaptive_minusTen_phaseTransfer hP (h := h + 11) (s := s + 4) hz rfl huodd.pos hc
  rw [show h + 11 + (s + 4) + 7 = h + s + 22 by omega,
    show h + 11 + (s + 4) + 8 = h + s + 23 by omega]
  by_cases hmod : 3 ^ (h + s + 22) * u % 4 = 3
  · have hf := adaptive_free_phase hP hmod
    rwa [show (3 : ℕ) * (3 ^ (h + s + 22) * u) = 3 ^ (h + s + 23) * u by
      rw [pow_succ]; ring] at hf
  have hbound : 81 * ((2 : ℕ) ^ (h + s + 29) * u) ≤ 262144 * x := by
    have hp : (2 : ℕ) ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by decide) _
    have hh := Nat.mul_le_mul_right u (Nat.mul_le_mul_left (2 ^ h) hp)
    calc
      _ = (81 * 536870912) * (2 ^ h * 2 ^ s * u) := by simp only [pow_add]; ring
      _ ≤ (81 * 536870912) * (2 ^ h * 3 ^ s * u) := Nat.mul_le_mul_left _ hh
      _ = _ := by dsimp only [x]; simp only [pow_add]; ring
  have hcmp (j : ℕ) (hj : j ≤ h + s + 1) :
      GapTwoComparisonFor P (2 ^ 28 * (2 ^ j * (3 * u)) - 58) := by
    have ho : (2 : ℕ) ^ j ≤ 2 ^ (h + s + 1) := Nat.pow_le_pow_right (by decide) hj
    have hz' : 27 * (2 ^ 28 * (2 ^ j * (3 * u))) ≤ 262144 * x := by
      calc
        _ ≤ 27 * (2 ^ 28 * (2 ^ (h + s + 1) * (3 * u))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ho))
        _ = 81 * (2 ^ (h + s + 29) * u) := by simp only [pow_add]; ring
        _ ≤ _ := hbound
    have hcprod : (2 : ℕ) ^ 28 * (2 ^ j * (3 * u)) = 805306368 * (2 ^ j * u) := by ring
    rw [hcprod] at hz' ⊢
    have hpos : 0 < 2 ^ j * u := by have := huodd.pos; positivity
    exact hsmall _ (by omega) (by omega) (by omega)
  have hL := adaptive_minusFiftyEight_shift hP (h + s) u huodd.pos (hcmp _ (by omega))
  have hR := adaptive_minusFiftyEight_shift hP (h + s + 1) u huodd.pos (hcmp _ (by omega))
  have ho := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul huodd :
    Odd (3 ^ (h + s + 15) * u))
  have ht : (3 : ℕ) ^ (h + s + 22) * u = 2187 * (3 ^ (h + s + 15) * u) := by
    rw [show h + s + 22 = (h + s + 15) + 7 by omega, pow_add]; ring
  have hb := adaptive_free_phase hP (x := 3 ^ (h + s + 15) * u) (by rw [ht] at hmod; omega)
  rw [show (3 : ℕ) * (3 ^ (h + s + 15) * u) = 3 ^ (h + s + 1 + 15) * u by
    rw [show h + s + 1 + 15 = h + s + 15 + 1 by omega, pow_succ]; ring] at hb
  exact hL.symm.trans (hb.trans hR)

private theorem adaptive_evenComparison_iff_tripling {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {m : ℕ} (hm : m % 2 = 1) : GapTwoComparisonFor P (2 * m) ↔ (P m ↔ P (3 * m)) := by
  have hleft : shortcutStep (2 * m) = m := by
    rw [shortcutStep, ite_eq_left (show Even (2 * m) from ⟨m, by omega⟩)]
    omega
  have hright : shortcutStep (9 * (2 * m) + 2) = 9 * m + 1 := by
    rw [shortcutStep, ite_eq_left (show Even (9 * (2 * m) + 2) from ⟨9 * m + 1, by omega⟩)]
    omega
  have hmerge : shortcutStep (9 * m + 1) = shortcutStep (3 * m) := by
    simp only [shortcutStep, Nat.even_iff, ite_eq_left (by omega : (9 * m + 1) % 2 = 0),
      ite_eq_right (by omega : (3 * m) % 2 ≠ 0)]
    omega
  have hL := hP (2 * m)
  have hR := hP (9 * (2 * m) + 2)
  have haux := hP (9 * m + 1)
  rw [hleft] at hL
  rw [hright] at hR
  rw [hmerge] at haux
  exact iff_congr hL (hR.trans (haux.trans (hP (3 * m)).symm))

/-- The deep minus-five branch follows by induction on the original
admissible tripling bases when the two valuation bounds hold. -/
theorem shortcutInvariant_minusFive_tripling_of_smallerTripling {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x)) {m : ℕ} (hm : m % 6 = 1)
    (hd : 2 ^ 19 * 3 ^ 7 ∣ m + 5)
    (hsmall : ∀ n < m, n % 6 = 1 → (P n ↔ P (3 * n))) : P m ↔ P (3 * m) := by
  apply (adaptive_evenComparison_iff_tripling hP (by omega : m % 2 = 1)).mp
  apply shortcutInvariant_gapTwo_minusTen_of_smallerValuationOne hP
  · obtain ⟨d, hd⟩ := hd
    refine ⟨d, ?_⟩
    rw [show 2 * m + 10 = 2 * (m + 5) by ring, hd, pow_succ]
    ring
  · intro c hlt h₃ h₄
    let n := c / 2
    have hn : c = 2 * n := by dsimp only [n]; omega
    have hn₆ : n % 6 = 1 := by omega
    rw [hn]
    exact (adaptive_evenComparison_iff_tripling hP (by omega : n % 2 = 1)).mpr
      (hsmall n (by omega) hn₆)

private theorem adaptive_quarter_phase_six {P : ℕ → Prop} (hP : ∀ x, P x ↔ P (shortcutStep x))
    {u : ℕ} (hu4 : u % 4 = 1) (hunit : ¬ 3 ∣ u) (heven : GapTwoEvenAwayFor P) :
    P (3 ^ 6 * u - 1) ↔ P (3 ^ 7 * u - 1) := by
  have hup : 0 < u := by omega
  have hu0 : u % 3 ≠ 0 := fun h => hunit (Nat.dvd_of_mod_eq_zero h)
  by_cases hu1 : u % 3 = 1
  · let v := 2 ^ 4 * u
    let c := 16 * v - 2
    obtain ⟨hleft, hright⟩ := adaptive_minusTwo_trace (u := v) (by dsimp [v]; positivity)
    have haway : ¬ 128 ∣ c + 10 := by
      intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      dsimp [c, v] at hm
      omega
    have hcmp := heven c (by dsimp [c, v]; omega) (by dsimp [c, v]; omega) haway
    have hL := (adaptiveStableEndpoint hP hleft).trans (adaptive_pad_phase hP 4 3 u hup)
    have hR := (adaptiveStableEndpoint hP hright).trans (adaptive_pad_phase hP 4 2 u hup)
    exact hR.symm.trans (hcmp.symm.trans hL)
  · have hu2 : u % 3 = 2 := by omega
    let k := u / 2
    have hu : u = 1 + 2 * k := by dsimp [k]; omega
    let c := 4084 + 8192 * k
    let d := 8166 + 16384 * k
    have hc : GapTwoComparisonFor P c := by
      apply heven c (by dsimp [c]; omega) (by dsimp [c]; omega)
      intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      dsimp [c] at hm
      omega
    have hd : GapTwoComparisonFor P d := by
      apply heven d (by dsimp [d]; omega) (by dsimp [d]; omega)
      intro h
      have hm := Nat.mod_eq_zero_of_dvd h
      dsimp [d] at hm
      omega
    have hcL : shortcutStep^[12] c = 3 ^ 8 * u - 1 := by
      change shortcutStep^[12] (4084 + 8192 * k) = _
      rw [show 4084 + 8192 * k = 4084 + 2 ^ 12 * (2 * k) by ring,
        shortcutIterate_add_pow, show shortcutStep^[12] 4084 = 6560 by decide,
        show shortcutSlope 12 4084 = 6561 by decide, hu]
      omega
    have hcR : shortcutStep^[13] (9 * c + 2) = 1091 + 2187 * k := by
      change shortcutStep^[13] (9 * (4084 + 8192 * k) + 2) = _
      rw [show 9 * (4084 + 8192 * k) + 2 = 36758 + 2 ^ 13 * (9 * k) by ring,
        shortcutIterate_add_pow, show shortcutStep^[13] 36758 = 1091 by decide,
        show shortcutSlope 13 36758 = 243 by decide]
      ring
    have hdL : shortcutStep^[14] d = 1091 + 2187 * k := by
      change shortcutStep^[14] (8166 + 16384 * k) = _
      rw [show 8166 + 16384 * k = 8166 + 2 ^ 14 * k by ring,
        shortcutIterate_add_pow, show shortcutStep^[14] 8166 = 1091 by decide,
        show shortcutSlope 14 8166 = 2187 by decide]
    have hdR : shortcutStep^[13] (9 * d + 2) = 3 ^ 6 * u - 1 := by
      change shortcutStep^[13] (9 * (8166 + 16384 * k) + 2) = _
      rw [show 9 * (8166 + 16384 * k) + 2 = 73496 + 2 ^ 13 * (18 * k) by ring,
        shortcutIterate_add_pow, show shortcutStep^[13] 73496 = 728 by decide,
        show shortcutSlope 13 73496 = 81 by decide, hu]
      omega
    have hfree := adaptive_free_phase hP (x := 3 ^ 7 * u) (by omega : (3 ^ 7 * u) % 4 = 3)
    rw [show 3 * (3 ^ 7 * u) = 3 ^ 8 * u by ring] at hfree
    calc
      P (3 ^ 6 * u - 1) ↔ P (9 * d + 2) := (adaptiveStableEndpoint hP hdR).symm
      _ ↔ P d := hd.symm
      _ ↔ P (1091 + 2187 * k) := adaptiveStableEndpoint hP hdL
      _ ↔ P (9 * c + 2) := (adaptiveStableEndpoint hP hcR).symm
      _ ↔ P c := hc.symm
      _ ↔ P (3 ^ 8 * u - 1) := adaptiveStableEndpoint hP hcL
      _ ↔ P (3 ^ 7 * u - 1) := hfree.symm

/-- Precision six in `4*z+1` needs only even comparisons outside the paired-return class. -/
theorem shortcutInvariant_gapTwo_quarter_six_away {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hdiv : 3 ^ 6 ∣ 4 * z + 1)
    (heven : ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → ¬ 128 ∣ b + 10 → (P b ↔ P (9 * b + 2))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨u, hu⟩ := hdiv
  by_cases hunit : 3 ∣ u
  · obtain ⟨v, hv⟩ := hunit
    apply adaptive_quarter_seven_away hP _ heven
    exact ⟨v, by rw [hu, hv]; ring⟩
  · have hu4 : u % 4 = 1 := by omega
    have hphase := adaptive_quarter_phase_six hP hu4 hunit heven
    have hnext : 3 ^ 7 * u = 3 * (4 * z + 1) := by rw [hu]; ring
    rw [← hu, hnext, show 4 * z + 1 - 1 = 4 * z by omega,
      show 3 * (4 * z + 1) - 1 = 12 * z + 2 by omega] at hphase
    exact (adaptive_phase_comparison hP z).mp hphase
/-- Two even reference families transport boundedness at ternary precision seven in `4*z+1`. -/
theorem gapTwo_quarterCenter_seven_of_even {z : ℕ} (hdiv : 3 ^ 7 ∣ 4 * z + 1)
    (heven : ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → GapTwoComparison b) : GapTwoComparison z :=
  adaptive_quarter_seven_of_even adaptive_bounded_step hdiv heven

private theorem adaptive_intermediate_range {H i : ℕ} (hmin : 3 ≤ H) (hmax : H < 8)
    (hi : 2 * (H / 3) + H % 3 ≤ i) (hiH : i < H) :
    3 ^ i + 3 < 2 ^ (H + 2) ∨ 6 ≤ i := by
  interval_cases H <;> interval_cases i <;> norm_num at *

/-- For any label invariant under the shortcut map, the three shallow dyadic depths
suffice to prove equality of the labels of `z` and `9*z+2` for every admissible base. -/
theorem shortcutInvariant_gapTwo_of_shallowDyadic {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x))
    (hshallow : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 → (P b ↔ P (9 * b + 2)))
    {z : ℕ} (hz : z % 3 = 2) : P z ↔ P (9 * z + 2) := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases hd : 2 ^ 3 ∣ z + 1
    · obtain ⟨H, m, hfac, hm⟩ := adaptive_exists_odd_part (z + 1) (by omega)
      have hmin : 3 ≤ H := by
        by_contra! h
        exact adaptive_not_dvd_of_short h hm (hfac ▸ hd)
      by_cases hbig : 8 ≤ H
      · exact adaptive_of_odd_part hP
          (L := 7) (fun _ h he => adaptive_quarter_seven_of_even hP h he)
          hz (by omega) hfac hm hshallow
      · have hm3 := adaptive_three_dvd_cofactor hz hfac
        have hmp : 0 < m := by have h := Nat.odd_iff.mp hm; omega
        apply adaptive_of_phase_chain hP hz hfac hm (fun b _ => hshallow b)
        let n := 2 * (H / 3) + H % 3
        have hclock : n + H / 3 = H := by dsimp only [n]; omega
        change P (3 ^ n * m - 1) ↔ P (3 ^ H * m - 1)
        rw [← hclock]
        apply adaptive_power_chain
        intro i hni hi
        rw [hclock] at hi
        rw [pow_succ, show (3 : ℕ) ^ i * 3 * m = 3 * (3 ^ i * m) by ring]
        apply adaptive_adjacent_phase hP (((by decide : Odd (3 : ℕ)).pow).mul hm)
        intro k hk
        rcases adaptive_intermediate_range hmin (by omega) hni hi with hsize | hlate
        · have hmul := Nat.mul_lt_mul_of_pos_right hsize hmp
          have hzscale : 4 * (z + 1) = 2 ^ (H + 2) * m := by rw [hfac, pow_add]; ring
          rw [add_mul, hk, ← hzscale] at hmul
          have hk3 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hm3 (3 ^ i))
          rw [hk] at hk3
          exact ih k (by omega) (by omega)
        · apply adaptive_quarter_seven_of_even hP _ (adaptive_even_of_shallow hshallow)
          rw [← hk]
          obtain ⟨v, hv⟩ := hm3
          rw [hv, show (3 : ℕ) ^ i * (3 * v) = 3 ^ (i + 1) * v by rw [pow_succ]; ring]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) v
    · exact hshallow z hz hd

/-- Comparisons at greater ternary precision and in the even minus-ten class
follow from the remaining shallow comparisons. -/
theorem shortcutInvariant_gapTwo_of_reduced_shallow {P : ℕ → Prop}
    (hP : ∀ x, P x ↔ P (shortcutStep x))
    (hodd : ∀ b : ℕ, b % 3 = 2 → b % 2 = 1 → ¬ 8 ∣ b + 1 → (P b ↔ P (9 * b + 2)))
    (heven : ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → ¬ 128 ∣ b + 10 → ¬ 243 ∣ b + 1 →
      (P b ↔ P (9 * b + 2))) {z : ℕ} (hz : z % 3 = 2) : P z ↔ P (9 * z + 2) := by
  have hhigh (b : ℕ) (hb : 243 ∣ b + 1) : GapTwoComparisonFor P b := by
    obtain ⟨c, hc3, hc8, hleft, hright⟩ := shortcut_gapTwo_highTernary_from_depthTwo hb
    have hshort : ¬ 8 ∣ c + 1 := by
      intro hd
      have hmod := Nat.mod_eq_zero_of_dvd hd
      omega
    exact (adaptiveStableEndpoint hP hright).symm.trans
      ((hodd c hc3 (by omega) hshort).symm.trans (adaptiveStableEndpoint hP hleft))
  have haway : GapTwoEvenAwayFor P := by
    intro b hb3 hb2 hn
    by_cases hd : 243 ∣ b + 1
    · exact hhigh b hd
    · exact heven b hb3 hb2 hn hd
  have hspecial (b : ℕ) (hb3 : b % 3 = 2) (hb : 128 ∣ b + 10) (hn : 9 ∣ b + 1) :
      GapTwoComparisonFor P b := by
    rcases shortcut_gapTwo_minusTen_exit_with_formula hb3 hb with h | ⟨w, _, _, _, hform, hleft, hright⟩
    · exact (adaptiveStableEndpoint hP h).trans (adaptiveStableEndpoint hP (rfl :
        shortcutStep^[8] (9 * b + 2) = shortcutStep^[8] (9 * b + 2))).symm
    · obtain ⟨j, hj⟩ := hn
      have hw : 243 ∣ 256 * (w + 1) :=
        ⟨j + 1, by rw [hform]; omega⟩
      have hw243 := (by decide : Nat.Coprime 243 256).dvd_of_dvd_mul_left hw
      exact (adaptiveStableEndpoint hP hleft).trans
        ((hhigh w hw243).symm.trans (adaptiveStableEndpoint hP hright).symm)
  have hcenter (b : ℕ) (hb : 81 ∣ b + 1) : GapTwoComparisonFor P b := by
    have hb3 : b % 3 = 2 := by
      have hm := Nat.mod_eq_zero_of_dvd hb
      omega
    obtain ⟨t, ht⟩ := hb
    obtain ⟨H, u, hu, huo⟩ := adaptive_exists_odd_part t (by omega)
    have hfac : b + 1 = 2 ^ H * (81 * u) := by rw [ht, hu]; ring
    have hoddPart : Odd (81 * u) := (by decide : Odd (81 : ℕ)).mul huo
    by_cases hd : H < 3
    · have hb8 : ¬ 8 ∣ b + 1 := by
        rw [hfac]
        exact adaptive_not_dvd_of_short hd hoddPart
      by_cases he : b % 2 = 0
      · by_cases hs : 128 ∣ b + 10
        · exact hspecial b hb3 hs ((by decide : 9 ∣ (81 : ℕ)).trans ⟨t, ht⟩)
        · exact haway b hb3 he hs
      · exact hodd b hb3 (by omega) hb8
    · apply adaptive_of_phase_chain hP hb3 hfac hoddPart
      · intro v hv _ _
        apply hhigh v
        have h9 : 9 ∣ (9 : ℕ) ^ (H / 3) := by
          simpa only [pow_one] using pow_dvd_pow (9 : ℕ) (by omega : 1 ≤ H / 3)
        obtain ⟨j, hj⟩ := h9
        exact ⟨2 ^ (H % 3) * (3 * j * u), by rw [hv, hj]; ring⟩
      · let n := 2 * (H / 3) + H % 3
        have hclock : n + H / 3 = H := by dsimp [n]; omega
        change P (3 ^ n * (81 * u) - 1) ↔ P (3 ^ H * (81 * u) - 1)
        rw [← hclock]
        apply adaptive_power_chain
        intro i hni _
        rw [pow_succ, show 3 ^ i * 3 * (81 * u) = 3 * (3 ^ i * (81 * u)) by ring]
        apply adaptive_adjacent_phase hP (((by decide : Odd (3 : ℕ)).pow).mul hoddPart)
        intro v hv
        apply shortcutInvariant_gapTwo_quarter_six_away hP _ haway
        have hi : 3 ^ 2 ∣ (3 : ℕ) ^ i := pow_dvd_pow 3 (by dsimp [n] at hni; omega)
        obtain ⟨j, hj⟩ := hi
        exact ⟨j * u, by rw [← hv, hj]; ring⟩
  apply shortcutInvariant_gapTwo_of_shallowDyadic hP _ hz
  intro b hb3 hb8
  by_cases hb2 : b % 2 = 0
  · by_cases hs : 128 ∣ b + 10
    · rcases shortcut_gapTwo_minusTen_exit hb3 hs with h | ⟨w, _, _, hw, hleft, hright⟩
      · exact (adaptiveStableEndpoint hP h).trans (adaptiveStableEndpoint hP (rfl :
          shortcutStep^[8] (9 * b + 2) = shortcutStep^[8] (9 * b + 2))).symm
      · exact (adaptiveStableEndpoint hP hleft).trans
          ((hcenter w hw).symm.trans (adaptiveStableEndpoint hP hright).symm)
    · exact haway b hb3 hb2 hs
  · exact hodd b hb3 (by omega) hb8

/-- Boundedness comparisons at dyadic depths zero through two imply all such comparisons. -/
theorem gapTwo_iff_of_shallowDyadic
    (hshallow : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 → GapTwoComparison b)
    {z : ℕ} (hz : z % 3 = 2) : GapTwoComparison z :=
  shortcutInvariant_gapTwo_of_shallowDyadic adaptive_bounded_step hshallow hz

/-- It suffices to compare the boundedness of `z` and `9*z+2` for `z % 3 = 2`
at the three dyadic depths specified by `¬ 8 ∣ z+1`. -/
theorem noDivergentOrbit_of_shallowDyadicGapTwo
    (hshallow : ∀ b : ℕ, b % 3 = 2 → ¬ 2 ^ 3 ∣ b + 1 →
      (HasBoundedOrbit b ↔ HasBoundedOrbit (9 * b + 2))) : NoDivergentOrbit := by
  apply noDivergentOrbit_iff_nineMulAddTwo_bounded.mpr
  intro z hz
  exact (gapTwo_iff_of_shallowDyadic hshallow hz).mp

private theorem adaptive_reachesOne_step (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
  rw [← show collatzStep^[k] x = shortcutStep x by simpa only [iterate_one] using hk]
  exact (reachesOne_iff_iterate k x).symm

/-- Agreement of convergence to one on the three shallow dyadic depths suffices
for the full positive-integer Collatz statement. -/
theorem collatz_of_shallowDyadicGapTwo
    (hshallow : ∀ z : ℕ, z % 3 = 2 → ¬ 8 ∣ z + 1 →
      (ReachesOne z ↔ ReachesOne (9 * z + 2))) (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  classical
  by_contra hbad
  obtain ⟨u, hu, huu, _, hubad⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  have hex : ∃ a : ℕ, 0 < a ∧ ¬3 ∣ a ∧ ¬ReachesOne a := ⟨u, hu, huu, hubad⟩
  let a := Nat.find hex
  obtain ⟨ha, hau, habad⟩ := Nat.find_spec hex
  change 0 < a at ha
  change ¬3 ∣ a at hau
  change ¬ReachesOne a at habad
  have hsmall (x : ℕ) (hx : 0 < x) (hxa : x < a) (hxu : ¬3 ∣ x) : ReachesOne x := by
    by_contra h
    exact (not_le_of_gt hxa) (Nat.find_min' hex ⟨hx, hxu, h⟩)
  have ha₁ : 1 < a := by
    by_contra! h
    have he : a = 1 := by omega
    exact habad (show ReachesOne a from he ▸ (⟨0, rfl⟩ : ReachesOne 1))
  have hao : ¬Even a := by
    intro he
    have hx : 0 < a / 2 := by omega
    have hxu : ¬3 ∣ a / 2 := by
      rintro ⟨d, hd⟩
      have hpar := Nat.even_iff.mp he
      exact hau ⟨2 * d, by omega⟩
    apply habad
    apply (adaptive_reachesOne_step a).mpr
    rw [shortcutStep, ite_eq_left he]
    exact hsmall _ hx (by omega) hxu
  have hmod : a % 4 = 3 := by
    by_contra h
    have hao' := Nat.even_iff.not.mp hao
    let b := (3 * a + 1) / 4
    have hb : 3 * a + 1 = 4 * b := by dsimp only [b]; omega
    have hstep : shortcutStep a = 2 * b := by rw [shortcutStep, ite_eq_right hao, hb]; omega
    have hhit : shortcutStep^[2] a = b := by
      rw [show 2 = 1 + 1 by decide, iterate_add_apply, iterate_one, hstep,
        shortcutStep, ite_eq_left (show Even (2 * b) from ⟨b, by omega⟩)]
      omega
    exact habad ((adaptiveStableEndpoint adaptive_reachesOne_step hhit).mpr
      (hsmall b (by omega) (by omega) (by rintro ⟨d, hd⟩; omega)))
  obtain ⟨e, t, ht, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd (show a + 1 ≠ 0 by omega)
  have he : 2 ≤ e := by
    by_contra! h
    have hpar := Nat.odd_iff.mp ht
    interval_cases e <;> norm_num at hfactor <;> omega
  let j := e - 1
  have hj : 0 < j := by dsimp only [j]; omega
  have hshape : a = 2 ^ (j + 1) * t - 1 := by
    rw [show j + 1 = e by dsimp only [j]; omega]
    omega
  rw [hshape] at habad hsmall
  have htp : 0 < t := ht.pos
  have hpar := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul ht : Odd (3 ^ j * t))
  by_cases hgate : 3 ^ j * t % 4 = 1
  · let z := 3 ^ j * t / 4
    have hzform : 3 ^ j * t = 4 * z + 1 := by dsimp only [z]; omega
    have hdiv : 3 ∣ 3 ^ j * t := (pow_dvd_pow 3 (show 1 ≤ j from hj)).trans (dvd_mul_right _ _)
    have hz : z % 3 = 2 := by have h := Nat.mod_eq_zero_of_dvd hdiv; rw [hzform] at h; omega
    obtain ⟨hfar, hnear⟩ := allOddExitTwo_endpoints htp hgate
    obtain ⟨hb, hlt, hunit⟩ := allOddExit_companionUnit hj htp
    have hcompanion := (adaptive_reachesOne_step (2 ^ j * t - 1)).mpr (hsmall _ hb hlt hunit)
    have hgood := (adaptiveStableEndpoint adaptive_reachesOne_step hnear).mp hcompanion
    have hcmp := shortcutInvariant_gapTwo_of_shallowDyadic adaptive_reachesOne_step hshallow hz
    exact habad ((adaptiveStableEndpoint adaptive_reachesOne_step hfar).mpr (hcmp.mp hgood))
  · obtain ⟨hb, hlt, hunit, hmeet⟩ := allOddExit_smallerUnitMerger hj htp (by omega : 3 ^ j * t % 4 = 3)
    exact habad ((adaptiveStableEndpoint adaptive_reachesOne_step hmeet).mpr
      ((adaptiveStableEndpoint adaptive_reachesOne_step (n := 1 + j)
        (x := shortcutStep (2 ^ j * t - 1)) rfl).mp (hsmall _ hb hlt hunit)))

/-- The odd shallow cases and low-ternary even cases outside the paired-return
class suffice for convergence of every positive start. -/
theorem collatz_of_reduced_shallowGapTwo
    (hodd : ∀ b : ℕ, b % 3 = 2 → b % 2 = 1 → ¬ 8 ∣ b + 1 →
      (ReachesOne b ↔ ReachesOne (9 * b + 2)))
    (heven : ∀ b : ℕ, b % 3 = 2 → b % 2 = 0 → ¬ 128 ∣ b + 10 → ¬ 243 ∣ b + 1 →
      (ReachesOne b ↔ ReachesOne (9 * b + 2))) (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_shallowDyadicGapTwo _ n hn
  intro b hb _
  exact shortcutInvariant_gapTwo_of_reduced_shallow adaptive_reachesOne_step hodd heven hb

#print axioms gapTwo_adaptive_of_oddPart
#print axioms gapTwo_iff_of_boundedDyadic
#print axioms gapTwo_iff_of_shortDyadic
#print axioms noDivergentOrbit_of_shortDyadicGapTwo
#print axioms gapTwo_quarterCenter_seven_of_even
#print axioms shortcutInvariant_gapTwo_minusTen_of_smallerEven
#print axioms shortcutInvariant_gapTwo_minusTen_of_smallerValuationOne
#print axioms shortcutInvariant_minusFive_tripling_of_smallerTripling
#print axioms shortcutInvariant_gapTwo_of_shallowDyadic
#print axioms gapTwo_iff_of_shallowDyadic
#print axioms noDivergentOrbit_of_shallowDyadicGapTwo
#print axioms collatz_of_shallowDyadicGapTwo
#print axioms shortcutInvariant_gapTwo_quarter_six_away
#print axioms shortcutInvariant_gapTwo_of_reduced_shallow
#print axioms collatz_of_reduced_shallowGapTwo

end CollatzConjecture
