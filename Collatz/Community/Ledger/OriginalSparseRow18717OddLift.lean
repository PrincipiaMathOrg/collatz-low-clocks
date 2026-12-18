import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice
import Collatz.Community.Ledger.StrictClockResidual

/-! # Variable forward payments in the untreated odd adjacent branch of row 18717

Part lean-677d30c69917, formalizing note n-556b9968b7 (@kelvinleung) at the unchanged original
sparse rank `OneFamilyChainEndToEnd.V`, on the live refinement `t = 960+6561u` of paper row 18717:
`n = 113994523+107495424 t` (source), `B = 196608 n + 212362` (parent),
`g = T^14 n = 410843669 + 3^18 t`, `T^30 (9B-1) = g-1`, `T` the shortcut map.

For every run length `k ≥ 3` (no bound on `k`):
* `liftExp k` is the least `e` with `196609·3^(k+9) < 196608·2^(k+16+e)` (`liftExp_spec`,
  `liftExp_min`); `1 ≤ liftExp k` (`liftExp_pos`) and `2^(k+16+e) ≤ 3^(k+11)` (`liftExp_grow`).
* The cofactor class: `g+1 = 2^k q` with `3^(k-1) q ≡ 1 mod 2^(e+2)`. It is nonempty
  (`class_nonempty`), unique modulo `2^(k+e+2)` (`class_unique`), stable under `u ↦ u+2^(k+e+2) m`
  (`class_shift`), and it is the unmerged orientation `q ≡ 3^(k+1) mod 4`, never the merged one
  `q ≡ 3^k mod 4` of n-f22d351d3b (`odd_branch`).
* Upper receipt at clock `32+k+e`: `T^(32+k+e) (9B-1) = ((3^(k-1) q - 1)/4)/2^e` (`upper_lift`,
  for every cofactor `t`), positive (`lift_pos`), with the exact affine identity
  `2^(k+16+e)·x + 2^(k+14) = 3^(k+9)·n + 100653·3^(k-1)` (`pay_affine`): slope ratio
  `3^(k+9)/2^(k+16+e)` relative to `n`; along the class `x` grows by `3^(k+25)` per step of `n` by
  `2^(k+e+16)·3^16` (`pay_shift`, `source_shift`). The source reaches `9d+2` at clock `16+k`
  (`source_lift`).
* Eventual unchanged fee: `196609 x < B` once `196609·100653·3^(k-1) ≤ n` (`pay_fee`).
* Lower arm: the canonical 29-clock receipt `T^29 B = 91298593+86093442 t`, `196609·T^29 B ≤ B`
  (`lower_receipt`).
* Direct upper clock: for `n > 196609·2^(k+14) + 424724·3^(k+9)`, every earlier upper iterate is
  unpaid, `B < 196609·T^j (9B-1)` for all `j < 32+k+e` (`upper_waits`).
* Source prefix through dyadic depth `k+e+16` is noncontracting (`source_prefix`), so
  `FullHorizonOccupancy.progression_iff` gives cofinally many live sources in the class
  (`cofinal_live`), and `OriginalSparseSharpSourcePrice.row18717_exact` makes their parents actual
  members of `S` (`cofinal_members`), at every `k ≥ 3`. Hence no fixed upper clock pays the family
  (`no_fixed_upper_clock`).
* `OddLiftParent`: the union over `k ≥ 3` of the class parents where the fee qualifies.
  `stepOn_oddLift : StepOn OddLiftParent` (literal original rank), and the exact complements
  `noDivergentOrbit_iff_band_except_oddLift`, `noNontrivialCycle_iff_band_except_oddLift`,
  `collatz_iff_band_except_oddLift`, and on top of the clock residual
  `noDivergentOrbit_iff_clock_except_oddLift`, `noNontrivialCycle_iff_clock_except_oddLift`,
  `collatz_iff_clock_except_oddLift`.
* Where the family sits (section 10): both arms reach the original wallet within clock `B^2`
  (`oddLift_pays`, `oddLift_clockPair`), so the family lies outside `BandCeiling.ResidualPay` and
  `BandCeiling.ClockResidual` (`oddLift_not_residualPay`, `oddLift_not_clockResidual`), and its Step
  is also an instance of `BandCeiling.outside_pay_step` (`stepOn_oddLift_of_pays`).

The adjacent-pair lemmas of n-f22d351d3b (@mali) and the row-18717 identities (`step_*`, `odd_run`,
`adjacent_values`, `split_tail`, `base*`/`slope*`, `upper_thirty`, `source_fourteen`,
`lower_twentynine`) are aliases of the landed `AdjacentMergeRow18717` (lean-eba176e3ecbd, the merged
orientation); `adjacent_split` here is its unmerged case, oriented by `odd_branch`. -/

namespace CollatzConjecture.OriginalSparseRow18717OddLift

open Function

/-! ## 1. Shortcut arithmetic -/

theorem step_even (N : ℕ) : shortcutStep (2*N) = N := AdjacentMergeRow18717.step_even N

theorem step_odd (N : ℕ) : shortcutStep (2*N+1) = 3*N+2 := AdjacentMergeRow18717.step_odd N

theorem step_pred (X : ℕ) (hX : 0 < X) : shortcutStep (2*X-1) = 3*X-1 :=
  AdjacentMergeRow18717.step_pred X hX

/-- An odd run: `T^m (2^m c - 1) = 3^m c - 1` for `c ≥ 1`. -/
theorem odd_run : ∀ (m c : ℕ), 0 < c → shortcutStep^[m] (2^m*c - 1) = 3^m*c - 1 :=
  AdjacentMergeRow18717.odd_run

/-- Halvings: `T^r (2^m w) = 2^(m-r) w` for `r ≤ m`. -/
theorem halve_run : ∀ (r m w : ℕ), r ≤ m → shortcutStep^[r] (2^m*w) = 2^(m-r)*w
  | 0, m, w, _ => by simp
  | r+1, m, w, h => by
    obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
    rw [iterate_succ_apply, show 2^(j+1)*w = 2*(2^j*w) by ring, step_even,
      halve_run r j w (by omega), show j+1-(r+1) = j-r by omega]

theorem halve_all (e w : ℕ) : shortcutStep^[e] (2^e*w) = w := by
  rw [halve_run e e w le_rfl, Nat.sub_self, pow_zero, Nat.one_mul]

/-- The odd run has slope `3^m`. -/
theorem slope_odd_run : ∀ (m c : ℕ), 0 < c → shortcutSlope m (2^m*c - 1) = 3^m
  | 0, c, _ => by simp [shortcutSlope]
  | m+1, c, hc => by
    have hX : 0 < 2^m*c := Nat.mul_pos (pow_pos (by norm_num) _) hc
    rw [show 2^(m+1)*c = 2*(2^m*c) by ring]
    have hodd : ¬ Even (2*(2^m*c) - 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨2^m*c - 1, by omega⟩
    rw [shortcutSlope, if_neg hodd, step_pred _ hX,
      show 3*(2^m*c) = 2^m*(3*c) by ring, slope_odd_run m (3*c) (by omega), pow_succ]
    ring

/-- The two odd runs of the adjacent pair: for `1 ≤ j ≤ k` and `q ≥ 1`,
`T^j (2^k q - 2) = 3^(j-1) 2^(k-j) q - 1` and `T^j (2^k q - 1) = 3^j 2^(k-j) q - 1`. -/
theorem adjacent_values (k q j : ℕ) (hq : 0 < q) (hj : 1 ≤ j) (hjk : j ≤ k) :
    shortcutStep^[j] (2^k*q - 2) = 3^(j-1)*2^(k-j)*q - 1 ∧
    shortcutStep^[j] (2^k*q - 1) = 3^j*2^(k-j)*q - 1 :=
  AdjacentMergeRow18717.adjacent_values k q j hq hj hjk

theorem three_pow_mod_four (j : ℕ) : 3^j % 4 = 1 ∨ 3^j % 4 = 3 :=
  AdjacentMergeRow18717.three_pow_mod_four j

/-- `T^2 (Y-1) = (Y-1)/4` and `T^2 (3Y-1) = 9((Y-1)/4)+2` when `Y % 4 = 1`. -/
theorem split_tail (Y : ℕ) (hY : Y % 4 = 1) :
    shortcutStep^[2] (Y - 1) = (Y-1)/4 ∧ shortcutStep^[2] (3*Y - 1) = 9*((Y-1)/4)+2 :=
  AdjacentMergeRow18717.split_tail Y hY

/-- The class orientation is the unmerged one of n-f22d351d3b. -/
theorem odd_branch {k q : ℕ} (hk : 1 ≤ k) (h4 : (3^(k-1)*q) % 4 = 1) :
    q % 4 = 3^(k+1) % 4 ∧ q % 4 ≠ 3^k % 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [show j+1-1 = j by omega] at h4
  have e1 : 3^(j+1) % 4 = (3^j % 4 * 3) % 4 := by
    rw [pow_succ, Nat.mul_mod]
  have e2 : 3^(j+1+1) % 4 = 3^j % 4 := by
    rw [pow_succ, pow_succ, Nat.mul_assoc, Nat.mul_mod]
    norm_num
  rw [Nat.mul_mod] at h4
  rw [e1, e2]
  rcases three_pow_mod_four j with ha | ha <;> rw [ha] at h4 ⊢ <;> omega

/-- The unmerged case of the adjacent lemma: if `3^(k-1) q ≡ 1 mod 4`, the pair
`(2^k q - 2, 2^k q - 1)` becomes `(d, 9d+2)` at clock `k+2`, `d = (3^(k-1) q - 1)/4`
(`AdjacentMergeRow18717.adjacent_split` with the orientation from `odd_branch`). -/
theorem adjacent_split (k q : ℕ) (hk : 1 ≤ k) (hY : (3^(k-1)*q) % 4 = 1) :
    shortcutStep^[k+2] (2^k*q - 2) = (3^(k-1)*q - 1)/4 ∧
    shortcutStep^[k+2] (2^k*q - 1) = 9*((3^(k-1)*q - 1)/4)+2 :=
  AdjacentMergeRow18717.adjacent_split k q hk (odd_branch hk hY).1

/-! ## 2. Row 18717 for every cofactor -/

theorem base30 : shortcutStep^[30] 201710118513113 = 410843668 := AdjacentMergeRow18717.base30
theorem slope30 : shortcutSlope 30 201710118513113 = 2187 := AdjacentMergeRow18717.slope30
theorem base14 : shortcutStep^[14] 113994523 = 410843669 := AdjacentMergeRow18717.base14
theorem slope14 : shortcutSlope 14 113994523 = 59049 := AdjacentMergeRow18717.slope14
theorem base29 : shortcutStep^[29] 22412235390346 = 91298593 := AdjacentMergeRow18717.base29
theorem slope29 : shortcutSlope 29 22412235390346 = 2187 := AdjacentMergeRow18717.slope29

/-- The fixed 14-step source prefix of the row is noncontracting. -/
theorem prefix14_check : ∀ i : Fin 15, 2^(i : ℕ) ≤ shortcutSlope (i : ℕ) 113994523 := by
  decide +kernel

/-- The fixed 30-step upper prefix stays above the wallet, base and stride. -/
theorem upper_prefix_check : ∀ j : Fin 31,
    22412235390346 < 196609 * shortcutStep^[(j : ℕ)] 201710118513113 ∧
    21134460321792 ≤
      196609 * (shortcutSlope (j : ℕ) 201710118513113 * 2^(30-(j : ℕ))) * 177147 := by
  decide +kernel

/-- The upper arm at clock 30: `T^30 (9B-1) = g - 1`, `g = 410843669 + 3^18 t`. -/
theorem upper_thirty (t : ℕ) :
    shortcutStep^[30] (9*(196608*(113994523+107495424*t)+212362)-1) = 410843668 + 3^18*t :=
  AdjacentMergeRow18717.upper_thirty t

/-- The source at clock 14: `T^14 n = g = 410843669 + 3^18 t`. -/
theorem source_fourteen (t : ℕ) :
    shortcutStep^[14] (113994523+107495424*t) = 410843669 + 3^18*t :=
  AdjacentMergeRow18717.source_fourteen t

theorem source_slope_fourteen (t : ℕ) : shortcutSlope 14 (113994523+107495424*t) = 59049 := by
  rw [show 113994523+107495424*t = 113994523 + 2^14*(6561*t) by ring, shortcutSlope_add_pow,
    slope14]

/-- The lower arm at clock 29: `T^29 B = 91298593 + 86093442 t`. -/
theorem lower_twentynine (t : ℕ) :
    shortcutStep^[29] (196608*(113994523+107495424*t)+212362) = 91298593+86093442*t :=
  AdjacentMergeRow18717.lower_twentynine t

/-- **The canonical 29-clock lower receipt**, paid at the original fee for every cofactor. -/
theorem lower_receipt (t : ℕ) :
    shortcutStep^[29] (196608*(113994523+107495424*t)+212362) = 91298593+86093442*t ∧
    0 < 91298593+86093442*t ∧
    196609*(91298593+86093442*t) ≤ 196608*(113994523+107495424*t)+212362 :=
  ⟨lower_twentynine t, by omega, by omega⟩

/-- Every upper iterate up to clock 30 is unpaid, for every cofactor. -/
theorem upper_prefix_waits (t j : ℕ) (hj : j ≤ 30) :
    196608*(113994523+107495424*t)+212362 <
      196609 * shortcutStep^[j] (9*(196608*(113994523+107495424*t)+212362)-1) := by
  obtain ⟨h0, h1⟩ := upper_prefix_check ⟨j, by omega⟩
  simp only at h0 h1
  have e : 9*(196608*(113994523+107495424*t)+212362)-1 =
      201710118513113 + 2^j*(2^(30-j)*177147*t) := by
    have hp : 2^j*(2^(30-j)*177147*t) = 190210142896128*t := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, show j+(30-j) = 30 by omega]
      norm_num
    rw [hp]
    omega
  rw [e, shortcutIterate_add_pow]
  have h2 := Nat.mul_le_mul_right t h1
  nlinarith

/-! ## 3. The least lift exponent -/

theorem lift_exists (k : ℕ) : ∃ e, 196609*3^(k+9) < 196608*2^(k+16+e) := by
  refine ⟨k+9, ?_⟩
  have h1 : 3^k ≤ 4^k := Nat.pow_le_pow_left (by norm_num) k
  have h2 : (2:ℕ)^(k+16+(k+9)) = 4^k*2^25 := by
    rw [show k+16+(k+9) = 2*k+25 by ring, pow_add, pow_mul]
    norm_num
  have h3 : (3:ℕ)^(k+9) = 3^k*3^9 := pow_add 3 k 9
  have h4 : 0 < 4^k := by positivity
  rw [h2, h3]
  nlinarith

/-- `e(k)`: the least `e ≥ 0` with `196609·3^(k+9) < 196608·2^(k+16+e)`. -/
def liftExp (k : ℕ) : ℕ := Nat.find (lift_exists k)

theorem liftExp_spec (k : ℕ) : 196609*3^(k+9) < 196608*2^(k+16+liftExp k) :=
  Nat.find_spec (lift_exists k)

theorem liftExp_min (k : ℕ) (h : 1 ≤ liftExp k) :
    196608*2^(k+15+liftExp k) ≤ 196609*3^(k+9) := by
  have h' : ¬ 196609*3^(k+9) < 196608*2^(k+16+(liftExp k - 1)) :=
    Nat.find_min (lift_exists k) (show liftExp k - 1 < liftExp k by omega)
  rw [show k+16+(liftExp k - 1) = k+15+liftExp k by omega] at h'
  exact Nat.le_of_not_lt h'

theorem liftExp_pos {k : ℕ} (hk : 3 ≤ k) : 1 ≤ liftExp k := by
  by_contra h0
  have h : liftExp k = 0 := by omega
  have spec := liftExp_spec k
  rw [h, Nat.add_zero] at spec
  obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
  have h1 : 2^j ≤ 3^j := Nat.pow_le_pow_left (by norm_num) j
  rw [show j+3+16 = j+19 by ring, show j+3+9 = j+12 by ring, pow_add, pow_add] at spec
  norm_num at spec
  omega

/-- The minimality of `e` leaves a source factor `3^(k+11)/2^(k+16+e) = 9A(k)/2^e > 1`. -/
theorem liftExp_grow {k : ℕ} (hk : 3 ≤ k) : 2^(k+16+liftExp k) ≤ 3^(k+11) := by
  have hmin := liftExp_min k (liftExp_pos hk)
  have e1 : (2:ℕ)^(k+16+liftExp k) = 2*2^(k+15+liftExp k) := by
    rw [show k+16+liftExp k = (k+15+liftExp k)+1 by ring, pow_succ]
    ring
  have e2 : (3:ℕ)^(k+11) = 9*3^(k+9) := by
    rw [show k+11 = (k+9)+2 by ring, pow_add]
    ring
  rw [e1, e2]
  omega

theorem even_ne_odd (a b : ℕ) : 196608*2^a ≠ 196609*3^b := by
  intro h
  have h1 : Even (196608*2^a) := ⟨98304*2^a, by ring⟩
  have h2 : ¬ Even (196609*3^b) := by
    rw [Nat.not_even_iff_odd]
    exact (show Odd (196609:ℕ) by decide).mul (Odd.pow (by decide))
  exact h2 (h ▸ h1)

/-! ## 4. The upper receipt at clock `32+k+e` and its exact affine price -/

/-- `3^(k-1) q = 2^(e+2) w + 1` with `w` the payment point. -/
theorem lift_witness {Y e : ℕ} (hq : Y % 2^(e+2) = 1) :
    ∃ w, Y = 2^(e+2)*w + 1 ∧ ((Y - 1)/4)/2^e = w ∧ (Y - 1)/4 = 2^e*w := by
  have h := Nat.div_add_mod Y (2^(e+2))
  rw [hq] at h
  refine ⟨Y / 2^(e+2), h.symm, ?_, ?_⟩
  · conv_lhs => rw [← h]
    rw [Nat.add_sub_cancel, show (2:ℕ)^(e+2) = 4*2^e by ring, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by positivity)]
  · conv_lhs => rw [← h]
    rw [Nat.add_sub_cancel, show (2:ℕ)^(e+2) = 4*2^e by ring, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num)]

theorem four_of_lift {Y e : ℕ} (hq : Y % 2^(e+2) = 1) : Y % 4 = 1 := by
  rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ 2^(e+2) from ⟨2^e, by ring⟩), hq]

theorem q_pos {t k q : ℕ} (hg : 410843670 + 3^18*t = 2^k*q) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · rw [h, Nat.mul_zero] at hg
    omega
  · exact h

/-- **Upper receipt** for every cofactor `t`: if `g+1 = 2^k q` and `3^(k-1) q ≡ 1 mod 2^(e+2)`,
then `T^(32+k+e) (9B-1) = ((3^(k-1) q - 1)/4)/2^e`. -/
theorem upper_lift (t k q e : ℕ) (hk : 1 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1) :
    shortcutStep^[32+k+e] (9*(196608*(113994523+107495424*t)+212362)-1) =
      ((3^(k-1)*q - 1)/4)/2^e := by
  obtain ⟨w, _, hx, hd⟩ := lift_witness hq
  have hsplit := (adjacent_split k q hk (four_of_lift hq)).1
  have e1 : 410843668 + 3^18*t = 2^k*q - 2 := by omega
  rw [show 32+k+e = e + ((k+2) + 30) by omega, iterate_add_apply, iterate_add_apply,
    upper_thirty, e1, hsplit, hd, halve_all, Nat.mul_div_cancel_left _ (by positivity)]

/-- The source companion: `T^(16+k) n = 9d+2`, `d = (3^(k-1) q - 1)/4`. -/
theorem source_lift (t k q : ℕ) (hk : 1 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (h4 : (3^(k-1)*q) % 4 = 1) :
    shortcutStep^[16+k] (113994523+107495424*t) = 9*((3^(k-1)*q - 1)/4)+2 := by
  have e1 : 410843669 + 3^18*t = 2^k*q - 1 := by omega
  rw [show 16+k = (k+2)+14 by omega, iterate_add_apply, source_fourteen, e1]
  exact (adjacent_split k q hk h4).2

theorem lift_pos {t k q e : ℕ} (hk : 2 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1) : 0 < ((3^(k-1)*q - 1)/4)/2^e := by
  obtain ⟨w, hw, hx, _⟩ := lift_witness hq
  rw [hx]
  have h3 : 3 ≤ 3^(k-1) := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^(k-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3q : 3 ≤ 3^(k-1)*q := le_trans h3 (Nat.le_mul_of_pos_right _ (q_pos hg))
  rcases Nat.eq_zero_or_pos w with h | h
  · rw [h, Nat.mul_zero] at hw
    omega
  · exact h

/-- `2^14 (g+1) = 3^10 n + 100653` on the whole row. -/
theorem source_affine (t : ℕ) :
    2^14*(410843670 + 3^18*t) = 3^10*(113994523+107495424*t) + 100653 := by
  ring

/-- **Exact affine price** of the upper payment point `x` relative to the source `n`:
`2^(k+16+e) x + 2^(k+14) = 3^(k+9) n + 100653·3^(k-1)` (slope ratio `3^(k+9)/2^(k+16+e)`). -/
theorem pay_affine {t k q e : ℕ} (hk : 1 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1) :
    2^(k+16+e)*(((3^(k-1)*q - 1)/4)/2^e) + 2^(k+14) =
      3^(k+9)*(113994523+107495424*t) + 100653*3^(k-1) := by
  obtain ⟨w, hw, hx, _⟩ := lift_witness hq
  rw [hx]
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [show j+1-1 = j by omega] at hw ⊢
  calc 2^(j+1+16+e)*w + 2^(j+1+14) = 2^(j+15)*(2^(e+2)*w + 1) := by ring
    _ = 2^(j+15)*(3^j*q) := by rw [hw]
    _ = 3^j*2^14*(2^(j+1)*q) := by ring
    _ = 3^j*(2^14*(410843670 + 3^18*t)) := by rw [← hg]; ring
    _ = 3^j*(3^10*(113994523+107495424*t) + 100653) := by rw [source_affine]
    _ = 3^(j+1+9)*(113994523+107495424*t) + 100653*3^j := by ring

/-- **Eventual unchanged fee**: once `196609·100653·3^(k-1) ≤ n`, the upper payment point is
strictly inside the original wallet. -/
theorem pay_fee {t k q e : ℕ} (hk : 1 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1) (he : 196609*3^(k+9) < 196608*2^(k+16+e))
    (big : 196609*(100653*3^(k-1)) ≤ 113994523+107495424*t) :
    196609*(((3^(k-1)*q - 1)/4)/2^e) < 196608*(113994523+107495424*t)+212362 := by
  have aff := pay_affine hk hg hq
  have hP : 0 < 2^(k+16+e) := by positivity
  generalize ((3^(k-1)*q - 1)/4)/2^e = x at aff ⊢
  generalize 113994523+107495424*t = n at aff big ⊢
  generalize 2^(k+16+e) = P at aff he hP
  generalize 2^(k+14) = D at aff
  generalize 3^(k+9) = R at aff he
  generalize 100653*3^(k-1) = c at aff big
  have h2 : (196609*R + 1)*n ≤ (196608*P)*n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt he)
  have key : P*(196609*x) < P*(196608*n+212362) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left key

/-- Along the class the payment point moves by `3^(k+25)` per step `2^(k+e+2)` of `u`. -/
theorem pay_shift {k e q : ℕ} (hq : (3^(k-1)*q) % 2^(e+2) = 1) (m : ℕ) :
    ((3^(k-1)*(q + 3^26*2^(e+2)*m) - 1)/4)/2^e = ((3^(k-1)*q - 1)/4)/2^e + 3^(k-1)*3^26*m := by
  obtain ⟨w, hw, hx, _⟩ := lift_witness hq
  have hq' : (3^(k-1)*(q + 3^26*2^(e+2)*m)) % 2^(e+2) = 1 := by
    rw [show 3^(k-1)*(q + 3^26*2^(e+2)*m) = 3^(k-1)*q + 2^(e+2)*(3^(k-1)*3^26*m) by ring,
      Nat.add_mul_mod_self_left, hq]
  obtain ⟨w', hw', hx', _⟩ := lift_witness hq'
  rw [hx, hx']
  have : 2^(e+2)*w' = 2^(e+2)*(w + 3^(k-1)*3^26*m) := by
    have h1 : 3^(k-1)*(q + 3^26*2^(e+2)*m) = 3^(k-1)*q + 2^(e+2)*(3^(k-1)*3^26*m) := by ring
    rw [h1, hw] at hw'
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

/-- The source along the class: `n` moves by `2^(k+e+16)·3^16` per step `2^(k+e+2)` of `u`. -/
theorem source_shift (k e u m : ℕ) :
    113994523+107495424*(960+6561*(u + 2^(k+e+2)*m)) =
      (113994523+107495424*(960+6561*u)) + 2^(k+e+16)*3^16*m := by
  rw [show k+e+16 = (k+e+2)+14 by ring, pow_add]
  ring

/-! ## 5. The direct upper clock is at least `32+k+e` -/

/-- Arithmetic of the odd run: `B < 196609 (X-1)` when `2X = g+1`. -/
theorem run_bound (t X : ℕ) (h2 : 2*X = 410843670 + 387420489*t) :
    196608*(113994523+107495424*t)+212362 < 196609*(X - 1) := by
  have hX : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h, Nat.mul_zero] at h2
      exact absurd h2.symm (by positivity)
    · exact h
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, (Nat.sub_add_cancel hX).symm⟩
  rw [Nat.add_sub_cancel]
  linarith

/-- Arithmetic of the halvings: `B < 196609·2w` from the exact affine price. -/
theorem halving_bound (n w P D R c : ℕ) (aff : 2*P*w + D = R*n + c)
    (hstrict : 196608*P < 196609*R) (big : 196609*D + 424724*R < n) (hP : 0 < P) :
    196608*n+212362 < 196609*(2*w) := by
  have h5 : (196608*P + 1)*n ≤ (196609*R)*n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hstrict)
  have k2 : P*(196608*n+212362) < P*(196609*(2*w)) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left k2

/-- **Variable lower bound on the direct upper clock.** For large sources no upper iterate before
clock `32+k+e` is paid at the original fee. -/
theorem upper_waits {t k q e : ℕ} (hk : 1 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1)
    (hmin : 196608*2^(k+15+e) ≤ 196609*3^(k+9))
    (big : 196609*2^(k+14) + 424724*3^(k+9) < 113994523+107495424*t) :
    ∀ j < 32+k+e, 196608*(113994523+107495424*t)+212362 <
      196609 * shortcutStep^[j] (9*(196608*(113994523+107495424*t)+212362)-1) := by
  intro j hj
  have hq0 := q_pos hg
  obtain ⟨w, hw, hx, _⟩ := lift_witness hq
  by_cases hj30 : j ≤ 30
  · exact upper_prefix_waits t j hj30
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 30 := ⟨j - 30, by omega⟩
  have e1 : 410843668 + 3^18*t = 2^k*q - 2 := by omega
  rw [iterate_add_apply, upper_thirty, e1]
  by_cases hik : i ≤ k
  · -- the odd run: every value is at least `2^(k-1) q - 1`
    have hv := (adjacent_values k q i hq0 (by omega) hik).1
    rw [hv]
    have hge : 2^(k-1)*q ≤ 3^(i-1)*2^(k-i)*q := by
      have hs : 2^(k-1) = 2^(i-1)*2^(k-i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hs]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_left (by norm_num) _
    have hk2 : (2:ℕ)^k = 2*2^(k-1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 2*(2^(k-1)*q) = 410843670 + 387420489*t := by
      rw [← Nat.mul_assoc, ← hk2, ← hg]
      norm_num
    calc _ < 196609*(2^(k-1)*q - 1) := run_bound t _ h2
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hge 1)
  · -- the halvings after the run: every value is at least `2 w`
    obtain ⟨r, rfl⟩ : ∃ r, i = r + k := ⟨i - k, by omega⟩
    have hk' := (adjacent_values k q k hq0 hk le_rfl).1
    rw [Nat.sub_self, pow_zero, Nat.mul_one] at hk'
    rw [iterate_add_apply, hk', hw, Nat.add_sub_cancel, halve_run r (e+2) w (by omega)]
    have hw2 : 2*w ≤ 2^(e+2-r)*w := by
      apply Nat.mul_le_mul_right
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(e+2-r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have aff := pay_affine hk hg hq
    rw [hx] at aff
    have hstrict : 196608*2^(k+15+e) < 196609*3^(k+9) :=
      lt_of_le_of_ne hmin (even_ne_odd _ _)
    have e2 : (2:ℕ)^(k+16+e) = 2*2^(k+15+e) := by
      rw [show k+16+e = (k+15+e)+1 by ring, pow_succ]
      ring
    rw [e2] at aff
    calc _ < 196609*(2*w) :=
          halving_bound _ w _ _ _ _ aff hstrict big
            (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ hw2

/-! ## 6. The noncontracting source prefix through dyadic depth `k+e+16` -/

theorem slope_split (Y s : ℕ) (hY : Y % 4 = 1) :
    shortcutSlope 1 (3*Y - 1) = 1 ∧ 3 ≤ shortcutSlope (2+s) (3*Y - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, Y = 4*a+1 := ⟨Y/4, by omega⟩
  rw [show 3*(4*a+1)-1 = 2*(6*a+1) by omega]
  have he : Even (2*(6*a+1)) := even_two_mul _
  have ho : ¬ Even (6*a+1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨3*a, by ring⟩
  have one : shortcutSlope 1 (2*(6*a+1)) = 1 := by
    simp [shortcutSlope, he]
  have two : shortcutSlope 2 (2*(6*a+1)) = 3 := by
    simp [shortcutSlope, he, ho, step_even]
  refine ⟨one, ?_⟩
  rw [shortcutSlope_add, two, shortcutSlope_eq_three_pow]
  have : 1 ≤ 3^shortcutOddCount s (shortcutStep^[2] (2*(6*a+1))) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- **The forced source prefix is noncontracting through dyadic depth `k+e+16`.** -/
theorem source_prefix {t k q e : ℕ} (hk : 1 ≤ k) (hg : 410843670 + 3^18*t = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1) (hgrow : 2^(k+16+e) ≤ 3^(k+11)) :
    ∀ i ≤ k+e+16, 2^i ≤ shortcutSlope i (113994523+107495424*t) := by
  intro i hi
  have hq0 := q_pos hg
  have h4 := four_of_lift hq
  by_cases h14 : i ≤ 14
  · have e : 113994523+107495424*t = 113994523 + 2^i*(2^(14-i)*6561*t) := by
      have hp : 2^i*(2^(14-i)*6561*t) = 107495424*t := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, show i+(14-i) = 14 by omega]
        norm_num
      rw [hp]
    rw [e, shortcutSlope_add_pow]
    exact prefix14_check ⟨i, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, i = 14 + r := ⟨i - 14, by omega⟩
  have e1 : 410843669 + 3^18*t = 2^k*q - 1 := by omega
  rw [shortcutSlope_add, source_slope_fourteen, source_fourteen, e1, pow_add]
  by_cases hrk : r ≤ k
  · have hs : shortcutSlope r (2^k*q - 1) = 3^r := by
      rw [show 2^k*q = 2^r*(2^(k-r)*q) by rw [← Nat.mul_assoc, ← pow_add]; congr 2; omega]
      exact slope_odd_run r _ (Nat.mul_pos (pow_pos (by norm_num) _) hq0)
    rw [hs]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) r)
  obtain ⟨s, rfl⟩ : ∃ s, r = k + s := ⟨r - k, by omega⟩
  have hrun : shortcutStep^[k] (2^k*q - 1) = 3*(3^(k-1)*q) - 1 := by
    rw [show 2^k*q = 2^k*q by rfl, odd_run k q hq0]
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    rw [show m+1-1 = m by omega, pow_succ]
    ring_nf
  have hslope : shortcutSlope k (2^k*q - 1) = 3^k := slope_odd_run k q hq0
  rw [shortcutSlope_add, hslope, hrun]
  obtain ⟨one, _⟩ := slope_split (3^(k-1)*q) 0 h4
  rcases s with _ | s
  · omega
  rcases s with _ | s
  · rw [one]
    have h2k : 2^k ≤ 3^k := Nat.pow_le_pow_left (by norm_num) k
    rw [show (2:ℕ)^(k+(0+1)) = 2^k*2 by rw [pow_succ]]
    norm_num
    omega
  · obtain ⟨_, three⟩ := slope_split (3^(k-1)*q) s h4
    rw [show s+1+1 = 2+s by ring]
    have hle : 2^(14+(k+(2+s))) ≤ 2^(k+16+e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h311 : (3:ℕ)^(k+11) = 59049*(3^k*3) := by
      rw [show k+11 = k+1+10 by ring, pow_add, pow_succ]
      ring
    rw [← pow_add]
    calc 2^(14+(k+(2+s))) ≤ 3^(k+11) := hle.trans hgrow
      _ = 59049*(3^k*3) := h311
      _ ≤ 59049*(3^k*shortcutSlope (2+s) (3*(3^(k-1)*q) - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ three)

/-! ## 7. The cofactor class: existence, uniqueness, shifts -/

/-- Odd coefficients reach every dyadic class (cf. the private
`FullHorizonOccupancy.small_dyadic_solution`). -/
theorem dyadic_solution (a b M : ℕ) (ha : Odd a) : ∃ r, 2^M ∣ b + a*r := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨r, u, hu⟩ := ih
    rcases Nat.even_or_odd u with he | ho
    · obtain ⟨j, hj⟩ := he
      exact ⟨r, j, by rw [hu, hj, pow_succ]; ring⟩
    · obtain ⟨j, hj⟩ := ho.add_odd ha
      refine ⟨r + 2^M, j, ?_⟩
      calc b + a*(r + 2^M) = (b + a*r) + 2^M*a := by ring
        _ = 2^M*(u+a) := by rw [hu]; ring
        _ = 2^(M+1)*j := by rw [hj, pow_succ]; ring

theorem row_cofactor (u : ℕ) : 410843670 + 3^18*(960+6561*u) = 372334513110 + 3^26*u := by
  ring

/-- **The class is nonempty** at every `k ≥ 1` and every `e`. -/
theorem class_nonempty (k e : ℕ) :
    ∃ u q, 410843670 + 3^18*(960+6561*u) = 2^k*q ∧ (3^(k-1)*q) % 2^(e+2) = 1 := by
  have hodd : Odd (3^(k-1)*3^26) := Odd.mul (Odd.pow (by decide)) (Odd.pow (by decide))
  obtain ⟨u, s, hs⟩ := dyadic_solution (3^(k-1)*3^26)
    (3^(k-1)*372334513110 + (2^(k+e+2) - 2^k)) (k+e+2) hodd
  have hlt : 2^k < 2^(k+e+2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hX : 3^(k-1)*(372334513110 + 3^26*u) = 3^(k-1)*372334513110 + 3^(k-1)*3^26*u := by ring
  have h1 : 3^(k-1)*(372334513110 + 3^26*u) + 2^(k+e+2) = 2^(k+e+2)*s + 2^k := by
    omega
  obtain ⟨s', rfl⟩ : ∃ s', s = s'+1 := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.mul_zero] at h1
      omega
    · exact ⟨s-1, by omega⟩
  have e2 : 2^k*(2^(e+2)*s'+1) = 2^(k+e+2)*s' + 2^k := by
    rw [show k+e+2 = k+(e+2) by ring, pow_add]
    ring
  have h2 : 3^(k-1)*(372334513110 + 3^26*u) = 2^k*(2^(e+2)*s'+1) := by
    rw [e2]
    rw [show 2^(k+e+2)*(s'+1) = 2^(k+e+2)*s' + 2^(k+e+2) by ring] at h1
    omega
  have hc : Nat.Coprime (2^k) (3^(k-1)) := Nat.Coprime.pow _ _ (by decide)
  obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left ⟨_, h2⟩
  refine ⟨u, q, by rw [row_cofactor, hq], ?_⟩
  have h3 : 3^(k-1)*q = 2^(e+2)*s'+1 := by
    rw [hq] at h2
    have : 2^k*(3^(k-1)*q) = 2^k*(2^(e+2)*s'+1) := by rw [← h2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have h1lt : 1 < 2^(e+2) := by
    calc 1 < 4 := by norm_num
      _ = 2^2 := by norm_num
      _ ≤ 2^(e+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h3, show 2^(e+2)*s'+1 = 1 + 2^(e+2)*s' by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h1lt]

/-- **The class is one residue class** of `u` modulo `2^(k+e+2)`. -/
theorem class_unique {k e u u' q q' : ℕ}
    (hg : 410843670 + 3^18*(960+6561*u) = 2^k*q) (hq : (3^(k-1)*q) % 2^(e+2) = 1)
    (hg' : 410843670 + 3^18*(960+6561*u') = 2^k*q') (hq' : (3^(k-1)*q') % 2^(e+2) = 1) :
    u ≡ u' [MOD 2^(k+e+2)] := by
  obtain ⟨w, hw, _, _⟩ := lift_witness hq
  obtain ⟨w', hw', _, _⟩ := lift_witness hq'
  have key (v r x : ℕ) (hv : 410843670 + 3^18*(960+6561*v) = 2^k*r)
      (hr : 3^(k-1)*r = 2^(e+2)*x + 1) :
      3^(k-1)*372334513110 + (3^(k-1)*3^26)*v = 2^k + 2^(k+e+2)*x := by
    have : 3^(k-1)*(410843670 + 3^18*(960+6561*v)) = 2^k*(3^(k-1)*r) := by rw [hv]; ring
    rw [hr] at this
    rw [show k+e+2 = k+(e+2) by ring, pow_add]
    linarith
  have m1 : 3^(k-1)*372334513110 + (3^(k-1)*3^26)*u ≡
      3^(k-1)*372334513110 + (3^(k-1)*3^26)*u' [MOD 2^(k+e+2)] := by
    rw [key u q w hg hw, key u' q' w' hg' hw']
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have m2 := Nat.ModEq.add_left_cancel' _ m1
  have hc : Nat.Coprime (2^(k+e+2)) (3^(k-1)*3^26) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow _ _ (by decide)) (Nat.Coprime.pow _ _ (by decide))
  exact Nat.ModEq.cancel_left_of_coprime hc m2

/-- Shifting `u` by `2^(k+e+2) m` stays in the class, with `q` moved by `3^26 2^(e+2) m`. -/
theorem class_shift {k e u q : ℕ} (hg : 410843670 + 3^18*(960+6561*u) = 2^k*q)
    (hq : (3^(k-1)*q) % 2^(e+2) = 1) (m : ℕ) :
    410843670 + 3^18*(960+6561*(u + 2^(k+e+2)*m)) = 2^k*(q + 3^26*2^(e+2)*m) ∧
    (3^(k-1)*(q + 3^26*2^(e+2)*m)) % 2^(e+2) = 1 := by
  constructor
  · have h : 410843670 + 3^18*(960+6561*(u + 2^(k+e+2)*m)) =
        (410843670 + 3^18*(960+6561*u)) + 3^26*2^(k+e+2)*m := by ring
    rw [h, hg, show k+e+2 = k+(e+2) by ring, pow_add]
    ring
  · rw [show 3^(k-1)*(q + 3^26*2^(e+2)*m) = 3^(k-1)*q + 2^(e+2)*(3^(k-1)*3^26*m) by ring,
      Nat.add_mul_mod_self_left, hq]

theorem stride_factorization (h : ℕ) : (2^h*3^16).factorization 2 = h := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ (3:ℕ)^16 by norm_num), Nat.add_zero]

/-! ## 8. Cofinal live actual members at every `k` -/

/-- **Cofinally many full-horizon live sources in the class**, at every `k ≥ 3`. -/
theorem cofinal_live {k : ℕ} (hk : 3 ≤ k) (K : ℕ) :
    ∃ u q, 410843670 + 3^18*(960+6561*u) = 2^k*q ∧ (3^(k-1)*q) % 2^(liftExp k+2) = 1 ∧
      K < 113994523+107495424*(960+6561*u) ∧
      FullHorizonOccupancy.Live (113994523+107495424*(960+6561*u)) := by
  obtain ⟨u0, q0, hg0, hq0⟩ := class_nonempty k (liftExp k)
  have pre := source_prefix (t := 960+6561*u0) (by omega) hg0 hq0 (liftExp_grow hk)
  have pre' : ∀ i ≤ (2^(k+liftExp k+16)*3^16).factorization 2,
      2^i ≤ shortcutSlope i (113994523+107495424*(960+6561*u0)) := by
    rw [stride_factorization]
    exact pre
  have hpos : 0 < 2^(k+liftExp k+16)*3^16 := by positivity
  obtain ⟨n, hK, hmod, live⟩ := (FullHorizonOccupancy.progression_iff
    (113994523+107495424*(960+6561*u0)) (2^(k+liftExp k+16)*3^16) hpos).mpr pre'
    (K + (113994523+107495424*(960+6561*u0)))
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  obtain ⟨hg1, hq1⟩ := class_shift hg0 hq0 m
  have hn : 113994523+107495424*(960+6561*(u0 + 2^(k+liftExp k+2)*m)) = n := by
    rw [source_shift]
    omega
  refine ⟨u0 + 2^(k+liftExp k+2)*m, q0 + 3^26*2^(liftExp k+2)*m, hg1, hq1, ?_, ?_⟩
  · rw [hn]
    omega
  · rw [hn]
    exact live

/-- The parents of the variable lifts: the union over `k ≥ 3` of the class parents on the
refinement `t = 960+6561u` of row 18717 where the original fee qualifies. -/
def OddLiftParent (B : ℕ) : Prop :=
  ∃ k u q, 3 ≤ k ∧ 410843670 + 3^18*(960+6561*u) = 2^k*q ∧
    (3^(k-1)*q) % 2^(liftExp k+2) = 1 ∧
    B = 196608*(113994523+107495424*(960+6561*u))+212362 ∧
    196609*(((3^(k-1)*q - 1)/4)/2^(liftExp k)) ≤ B

/-- **Cofinally many actual members of `S` in the family at every `k ≥ 3`**, each with direct
upper clock exactly `32+k+e(k)`: every earlier upper iterate is unpaid, and the iterate at
`32+k+e(k)` is a positive point of the original wallet. -/
theorem cofinal_members {k : ℕ} (hk : 3 ≤ k) (K : ℕ) :
    ∃ B, K < B ∧ TriplingMersenneSupport.S B ∧ OddLiftParent B ∧
      (∀ j < 32+k+liftExp k, B < 196609 * shortcutStep^[j] (9*B-1)) ∧
      0 < shortcutStep^[32+k+liftExp k] (9*B-1) ∧
      196609 * shortcutStep^[32+k+liftExp k] (9*B-1) ≤ B := by
  obtain ⟨u, q, hg, hq, hK, live⟩ :=
    cofinal_live hk (K + 196609*2^(k+14) + 424724*3^(k+9))
  have sat := OriginalSparseSharpSourcePrice.row18717_exact (t := 960+6561*u) live
  obtain ⟨hB, hS, _, _⟩ := sat
  have hS' : TriplingMersenneSupport.S (196608*(113994523+107495424*(960+6561*u))+212362) := by
    have h := hS
    rw [hB] at h
    exact h
  have big1 : 196609*(100653*3^(k-1)) ≤ 113994523+107495424*(960+6561*u) := by
    have e3 : (3:ℕ)^(k+9) = 59049*3^(k-1) := by
      rw [show k+9 = (k-1)+10 by omega, pow_add]
      ring
    rw [e3] at hK
    omega
  have fee := pay_fee (by omega) hg hq (liftExp_spec k) big1
  refine ⟨196608*(113994523+107495424*(960+6561*u))+212362, by omega, hS',
    ⟨k, u, q, hk, hg, hq, rfl, fee.le⟩, ?_, ?_, ?_⟩
  · exact upper_waits (by omega) hg hq (liftExp_min k (liftExp_pos hk)) (by omega)
  · rw [upper_lift _ k q _ (by omega) hg hq]
    exact lift_pos (by omega) hg hq
  · rw [upper_lift _ k q _ (by omega) hg hq]
    exact fee.le

/-- **No fixed upper forward clock** pays the family: for every clock `C` there are arbitrarily
large actual members of `S` in it whose upper arm is unpaid through clock `C`. -/
theorem no_fixed_upper_clock (C K : ℕ) :
    ∃ B, K < B ∧ TriplingMersenneSupport.S B ∧ OddLiftParent B ∧
      ∀ j ≤ C, B < 196609 * shortcutStep^[j] (9*B-1) := by
  obtain ⟨B, hK, hS, hF, hw, _⟩ := cofinal_members (k := C+3) (by omega) K
  exact ⟨B, hK, hS, hF, fun j hj => hw j (by omega)⟩

/-! ## 9. Literal Step at the original rank and the exact complements -/

/-- **Literal `StepOn OddLiftParent`** at the original sparse rank `V`: both arms visit the
original wallet (lower at clock 29, upper at clock `32+k+e`). -/
theorem stepOn_oddLift : OneFamilyResidual.StepOn OddLiftParent := by
  intro P hp B _ sB mem below
  obtain ⟨k, u, q, hk, hg, hq, hB, fee⟩ := mem
  have rankB : OneFamilyChainEndToEnd.V B = B := TriplingOneFamilySparseRequests.rank_at_sparse sB
  have paid : ∀ x, 0 < x → 196609*x ≤ B → (P x ↔ P 1) := by
    intro x px fx
    have cash : 196609*x ≤ OneFamilyChainEndToEnd.V B := by
      rw [rankB]
      exact fx
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below px cash
  have lower : P B ↔ P 1 := by
    have h := OneFamilyChainEndToEnd.label_iterate hp 29 B
    obtain ⟨r1, r2, r3⟩ := lower_receipt (960+6561*u)
    rw [hB, r1] at h
    rw [hB]
    exact h.trans (paid _ r2 (by rw [hB]; exact r3))
  have upper : P (9*B-1) ↔ P 1 := by
    have h := OneFamilyChainEndToEnd.label_iterate hp (32+k+liftExp k) (9*B-1)
    rw [hB, upper_lift _ k q _ (by omega) hg hq] at h
    rw [hB]
    exact h.trans (paid _ (lift_pos (by omega) hg hq) fee)
  exact lower.trans upper.symm


/-- `noDivergentOrbit` is equivalent to the band comparison with `OddLiftParent` removed. -/
theorem noDivergentOrbit_iff_band_except_oddLift :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → OriginalSparseFirstFailure.Sparse B →
        TriplingForwardBandResidual.ResidualBand B → ¬ OddLiftParent B →
          TriplingOneFamilySparseRequests.Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_oddLift

/-- The conjecture is equivalent to Step on the band with `OddLiftParent` removed. -/
theorem collatz_iff_band_except_oddLift :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn
        (fun B => TriplingForwardBandResidual.ResidualBand B ∧ ¬ OddLiftParent B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_oddLift

theorem outside_step (n : ℕ) :
    OriginalSparseComponentSeparation.BoundedOutsideOne n ↔
      OriginalSparseComponentSeparation.BoundedOutsideOne (shortcutStep n) :=
  and_congr (hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0)
    (n := n) (r := shortcutStep n) (by simp))
    (not_congr (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n))

/-- `noNontrivialCycle` is equivalent to the bounded-outside-one comparison on the band with
`OddLiftParent` removed. -/
theorem noNontrivialCycle_iff_band_except_oddLift :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → OriginalSparseFirstFailure.Sparse B →
        TriplingForwardBandResidual.ResidualBand B → ¬ OddLiftParent B →
          TriplingOneFamilySparseRequests.Q OriginalSparseComponentSeparation.BoundedOutsideOne B :=
  (OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    (OriginalSparseComponentSeparation.constant_iff_band_labels outside_step).symm).trans
    (StrictClockResidual.constant_iff_band_except stepOn_oddLift outside_step)

/-- The family removed on top of the clock residual, divergence half, any horizon. -/
theorem noDivergentOrbit_iff_clock_except_oddLift (H : ℕ → ℕ) :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → OriginalSparseFirstFailure.Sparse B → BandCeiling.ClockResidualH H B →
        ¬ OddLiftParent B → TriplingOneFamilySparseRequests.Q HasBoundedOrbit B :=
  StrictClockResidual.noDivergentOrbit_iff_clock_except H stepOn_oddLift

/-- The family removed on top of the clock residual, cycle half, any horizon. -/
theorem noNontrivialCycle_iff_clock_except_oddLift (H : ℕ → ℕ) :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → OriginalSparseFirstFailure.Sparse B → BandCeiling.ClockResidualH H B →
        ¬ OddLiftParent B →
          TriplingOneFamilySparseRequests.Q OriginalSparseComponentSeparation.BoundedOutsideOne B :=
  StrictClockResidual.noNontrivialCycle_iff_clock_except H stepOn_oddLift

/-- The conjecture with the clock residual and the family removed. -/
theorem collatz_iff_clock_except_oddLift (H : ℕ → ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn (fun B => BandCeiling.ClockResidualH H B ∧ ¬ OddLiftParent B) :=
  StrictClockResidual.collatz_iff_clock_except H stepOn_oddLift


/-! ## 10. Where the family sits: inside the landed paid set

Both arms of every member reach the original wallet (`oddLift_pays`), within clock `B^2`
(`oddLift_clockPair`, since `k < 2^k ≤ g+1` and `e(k) ≤ k+9`). So the family lies outside
`BandCeiling.ResidualPay` and outside `BandCeiling.ClockResidual`, and its Step is also an instance
of the landed `BandCeiling.outside_pay_step` (`stepOn_oddLift_of_pays`). Removing it does not shrink
those residuals; what is new above is the exact variable-clock receipts, the cofinal actual members
at every `k`, and the lower bound on the direct upper clock. -/

/-- The explicit exponent `e = k+9` already pays. -/
theorem lift_at (k : ℕ) : 196609*3^(k+9) < 196608*2^(k+16+(k+9)) := by
  have h1 : 3^k ≤ 4^k := Nat.pow_le_pow_left (by norm_num) k
  have h2 : (2:ℕ)^(k+16+(k+9)) = 4^k*2^25 := by
    rw [show k+16+(k+9) = 2*k+25 by ring, pow_add, pow_mul]
    norm_num
  have h3 : (3:ℕ)^(k+9) = 3^k*3^9 := pow_add 3 k 9
  have h4 : 0 < 4^k := by positivity
  rw [h2, h3]
  nlinarith

/-- `e(k) ≤ k+9`. -/
theorem liftExp_le (k : ℕ) : liftExp k ≤ k+9 :=
  Nat.find_min' (lift_exists k) (lift_at k)

/-- Both clocks are far below the parent. -/
theorem clock_le {k u q : ℕ} (hg : 410843670 + 3^18*(960+6561*u) = 2^k*q) (hq0 : 0 < q) :
    41 + 2*k ≤ 196608*(113994523+107495424*(960+6561*u))+212362 := by
  have hk2 : k < 2^k := Nat.lt_two_pow_self
  have h2k : 2^k ≤ 2^k*q := Nat.le_mul_of_pos_right _ hq0
  rw [show (3:ℕ)^18 = 387420489 by norm_num] at hg
  omega

/-- **Both arms of every member reach the original wallet.** -/
theorem oddLift_pays {B : ℕ} (h : OddLiftParent B) :
    BandCeiling.Pays B B ∧ BandCeiling.Pays B (9*B-1) := by
  obtain ⟨k, u, q, hk, hg, hq, hB, fee⟩ := h
  obtain ⟨r1, r2, r3⟩ := lower_receipt (960+6561*u)
  have hup := upper_lift _ k q _ (by omega) hg hq
  have hpos := lift_pos (by omega) hg hq
  subst hB
  refine ⟨⟨29, ?_, ?_⟩, ⟨32+k+liftExp k, ?_, ?_⟩⟩
  · rw [r1]; exact r2
  · rw [r1]; exact r3
  · rw [hup]; exact hpos
  · rw [hup]; exact fee

/-- The family lies outside the unbounded residual `ResidualPay`. -/
theorem oddLift_not_residualPay {B : ℕ} (h : OddLiftParent B) :
    ¬ BandCeiling.ResidualPay B := by
  intro r
  unfold BandCeiling.ResidualPay at r
  exact r.2 (oddLift_pays h)

/-- **Both arms pay within the clock horizon `B^2`.** -/
theorem oddLift_clockPair {B : ℕ} (h : OddLiftParent B) :
    BandCeiling.ClockPair (fun B => B^2) B := by
  obtain ⟨k, u, q, hk, hg, hq, hB, fee⟩ := h
  have hc := clock_le hg (q_pos hg)
  have he := liftExp_le k
  obtain ⟨r1, r2, r3⟩ := lower_receipt (960+6561*u)
  have hup := upper_lift _ k q _ (by omega) hg hq
  have hpos := lift_pos (by omega) hg hq
  subst hB
  have hsq : 196608*(113994523+107495424*(960+6561*u))+212362 ≤
      (196608*(113994523+107495424*(960+6561*u))+212362)^2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  refine ⟨⟨29, ?_, ?_, ?_⟩, ⟨32+k+liftExp k, ?_, ?_, ?_⟩⟩
  · show 29 ≤ (196608*(113994523+107495424*(960+6561*u))+212362)^2
    omega
  · rw [r1]; exact r2
  · rw [r1]; exact r3
  · show 32+k+liftExp k ≤ (196608*(113994523+107495424*(960+6561*u))+212362)^2
    omega
  · rw [hup]; exact hpos
  · rw [hup]; exact fee

/-- The family lies outside the clock residual of `StrictClockResidual`. -/
theorem oddLift_not_clockResidual {B : ℕ} (h : OddLiftParent B) :
    ¬ BandCeiling.ClockResidual B := by
  intro r
  unfold BandCeiling.ClockResidual BandCeiling.ClockResidualH at r
  exact r.2 (oddLift_clockPair h)

/-- The literal Step on the family is also an instance of the landed pay step. -/
theorem stepOn_oddLift_of_pays : OneFamilyResidual.StepOn OddLiftParent :=
  BandCeiling.stepOn_anti (R' := fun B => ¬ BandCeiling.ResidualPay B)
    (fun _ h => oddLift_not_residualPay h) BandCeiling.outside_pay_step


#print axioms upper_lift
#print axioms pay_affine
#print axioms pay_fee
#print axioms upper_waits
#print axioms source_prefix
#print axioms class_nonempty
#print axioms class_unique
#print axioms cofinal_live
#print axioms cofinal_members
#print axioms no_fixed_upper_clock
#print axioms stepOn_oddLift
#print axioms noDivergentOrbit_iff_band_except_oddLift
#print axioms noNontrivialCycle_iff_band_except_oddLift
#print axioms collatz_iff_band_except_oddLift
#print axioms noDivergentOrbit_iff_clock_except_oddLift
#print axioms noNontrivialCycle_iff_clock_except_oddLift
#print axioms collatz_iff_clock_except_oddLift
#print axioms oddLift_pays
#print axioms oddLift_clockPair
#print axioms oddLift_not_residualPay
#print axioms oddLift_not_clockResidual
#print axioms stepOn_oddLift_of_pays

end CollatzConjecture.OriginalSparseRow18717OddLift
