import Collatz.Community.Ledger.Row314CompFiveVariableClock

/-! Input-dependent-clock Floor companion-five transfers for the `h = 2^k * u - 1` (`k ≥ 43`)
anchor cylinder of notes `n-c1f2d9772f` and `n-1a09b694ba`.

1. `tower_lower`: for all `k ≥ 9` and `u > 0`, `T^[k+5](82 + 288*(2^k*u - 1)) = 3^(k-3)*u - 1`.
2. `word_W0` & `uniform_floor_lower_helper`: using one fixed 38-step parity word `W0` (`e = 15`
   odd steps, `x0 = 19269807793`, output `1005904 + 3^15 * n`, with
   `1005904 ≡ 36658 + 82944 * 95159 (mod 3^15)`) preceded by `k - 42` even steps (`j = k - 4`),
   we construct for EVERY `k ≥ 43` an explicit dyadic cell `u = u0 + 2^(k-4)*(w0 + 1024*q)`
   on which `c := T^[2*k+1](B)` satisfies `0 < c`, `2 * c < B`, `c % 9 = 1`, `c % 2304 = 2098`,
   `c % 1024 = 818`, `c = 82 + 288*(127 + 288*t')` with `t' ≡ 95159 (mod 3^11)` (Floor Ball 1,
   fee 1 on Stratified/Rebooked/Independent/Middle), `Live c`, and hits every 3-adic residue
   class of `u` mod `3^M` by CRT (covering all five Floor caller balls).
3. `periodic_upper_obstruction`: proves that for any 11-step period increment `(dj, de)` keeping
   `c / B` bounded (`3^(11 + de) ≤ 2^(11 + dj)`), the upper-arm odd-step increment `de1 = 4 + de`
   satisfies `3^de1 < 2^dj`, obstructing any single periodic upper-arm word from fixing the
   negative `-17`-cycle anchor `z_k < 0`.
4. `two_arm_paid_k43`, `two_arm_paid_k44`, `two_arm_paid_k45`: three complete full-progression
   two-arm `Row314CommonRank.Paid W` certificates (`T^[loB](B) = c`, `T^[hiB](9*B-1) = T^[hiC](9*c-1)`,
   `5 * c < B`, `c ∈ Floor Ball 1`, pure power-of-2 stride on `h` so all 5 Floor balls are hit
   by CRT), instantiated for any rank `W` with `W c < W B` (including Floor fee `1` on
   `Row314MiddleFootprints.weight L`, `Row314RebookedFootprints`, and `Row314CompSixRank.weight L`). -/

namespace CollatzConjecture.Row314FloorTowerTransfer

open Row314SmallerTransfers
open ThreeRow224Price (Live)
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem even_steps : ∀ p m : ℕ, shortcutStep^[p] (2 ^ p * m) = m
  | 0, m => by simp
  | p + 1, m => by
    rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply,
      step_even (by omega), Nat.mul_div_cancel_left _ (by decide)]
    exact even_steps p m

private theorem prefix14 (v : ℕ) (hv : 0 < v) :
    shortcutStep^[14] (147456 * v - 206) = 729 * v - 1 := by
  let a : TriplingLowerAffineForm := ⟨147250, 147456⟩
  let b : TriplingLowerAffineForm := ⟨728, 729⟩
  have ea : 147456 * v - 206 = a.value (v - 1) := by
    dsimp [a, TriplingLowerAffineForm.value]; omega
  have eb : 729 * v - 1 = b.value (v - 1) := by
    dsimp [b, TriplingLowerAffineForm.value]; omega
  rw [ea, eb]
  exact joinEq (i := 14) (j := 0) (by decide +kernel) (v - 1)

/-- Lower tower identity of note `n-1a09b694ba`: for every `k ≥ 9` and `u > 0`,
`T^[k+5](82 + 288 * (2^k * u - 1)) = 3^(k-3) * u - 1`. -/
theorem tower_lower (k u : ℕ) (hk : 9 ≤ k) (hu : 0 < u) :
    shortcutStep^[k + 5] (82 + 288 * (2 ^ k * u - 1)) = 3 ^ (k - 3) * u - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 9 := ⟨k - 9, by omega⟩
  have h2 : 2 ^ (m + 9) * u = 512 * (2 ^ m * u) := by rw [pow_add]; ring
  have hv : 0 < 2 ^ m * u := Nat.mul_pos (by positivity) hu
  have hB : 82 + 288 * (2 ^ (m + 9) * u - 1) = 147456 * (2 ^ m * u) - 206 := by
    rw [h2]; omega
  rw [hB, show m + 9 + 5 = m + 14 by omega, Function.iterate_add_apply shortcutStep m 14,
    prefix14 (2 ^ m * u) hv, show 729 * (2 ^ m * u) = 2 ^ m * (729 * u) by ring]
  have htw := (Row314CompFiveVariableClock.twin m (729 * u) (by omega)).1
  rw [htw, show m + 9 - 3 = m + 6 by omega, pow_add]
  ring_nf

/-- Single fixed 38-step parity word `W0` (`e = 15` odd steps): maps `19269807793 + 2^38 * n`
to `1005904 + 3^15 * n`, which lies in Floor Ball 1 (`t' ≡ 95159 mod 3^11`) modulo `3^15`. -/
theorem word_W0 (n : ℕ) :
    shortcutStep^[38] (19269807793 + 2 ^ 38 * n) = 1005904 + 3 ^ 15 * n := by
  let a : TriplingLowerAffineForm := ⟨19269807793, 274877906944⟩
  let b : TriplingLowerAffineForm := ⟨1005904, 14348907⟩
  have ea : 19269807793 + 2 ^ 38 * n = a.value n := rfl
  have eb : 1005904 + 3 ^ 15 * n = b.value n := rfl
  rw [ea, eb]
  exact joinEq (i := 38) (j := 0) (by decide +kernel) n

private theorem size_bound : ∀ k : ℕ, 43 ≤ k → 3 ^ (k + 12) < 72 * 2 ^ (2 * k - 4) := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = 43 + d := ⟨k - 43, by omega⟩
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have h1 : 3 ^ (43 + (d + 1) + 12) = 3 * 3 ^ (43 + d + 12) := by
      rw [show 43 + (d + 1) + 12 = (43 + d + 12) + 1 by omega, pow_succ']
    have h2 : 2 ^ (2 * (43 + (d + 1)) - 4) = 4 * 2 ^ (2 * (43 + d) - 4) := by
      rw [show 2 * (43 + (d + 1)) - 4 = (2 * (43 + d) - 4) + 2 by omega, pow_add]; ring
    rw [h1, h2]
    have hstep := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide : 0 < 3)
    omega

private theorem solve_mod_coprime {a m target : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ x < m, (a * x) % m = target % m := by
  have : NeZero m := ⟨by omega⟩
  let U := ZMod.unitOfCoprime a hcop
  let Ui : ZMod m := ((U⁻¹ : (ZMod m)ˣ) : ZMod m)
  let z : ZMod m := (target : ZMod m) * Ui
  have hU : (a : ZMod m) * Ui = 1 := by
    have h := U.mul_inv
    rw [ZMod.coe_unitOfCoprime] at h
    exact_mod_cast h
  have hcast : ((a * z.val : ℕ) : ZMod m) = (target : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc (a : ZMod m) * ((target : ZMod m) * Ui) = (target : ZMod m) * ((a : ZMod m) * Ui) := by ring
      _ = (target : ZMod m) := by rw [hU, mul_one]
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  have h := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast] at h
  exact h

private theorem floor_ball_of_mods (x : ℕ) (hx1024 : x % 1024 = 818)
    (hx315 : x % 14348907 = 1005904) :
    x % 9 = 1 ∧ x % 2304 = 2098 ∧
    (∃ t' : ℕ, x = 82 + 288 * (127 + 288 * t') ∧ t' % 3 ^ 11 = 95159) ∧ Live x := by
  have hx9 : x % 9 = 1 := by
    have hd : 9 ∣ 14348907 := ⟨1594323, by norm_num⟩
    rw [← Nat.mod_mod_of_dvd x hd, hx315]
  have hx256 : x % 256 = 50 := by
    have hd : 256 ∣ 1024 := ⟨4, by norm_num⟩
    rw [← Nat.mod_mod_of_dvd x hd, hx1024]
  have hx2304 : x % 2304 = 2098 := by
    have hq_eq : x = 256 * (x / 256) + 50 := by
      have := (Nat.div_add_mod x 256).symm; rw [hx256] at this; exact this
    have hq9 : (x / 256) % 9 = 8 := by
      have h1 : (256 * (x / 256) + 50) % 9 = 1 := by rw [← hq_eq]; exact hx9
      have h2 : (256 * ((x / 256) % 9) + 50) % 9 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [Nat.add_mod, Nat.mul_mod] at h1
        exact h1
      have hlt : (x / 256) % 9 < 9 := Nat.mod_lt _ (by decide)
      generalize (x / 256) % 9 = r at h2 hlt ⊢
      clear hx315 hx1024 hx9 hx256 hq_eq h1
      omega
    have hq_div : x / 256 = 9 * ((x / 256) / 9) + 8 := by
      have := (Nat.div_add_mod (x / 256) 9).symm; rw [hq9] at this; exact this
    have hx_split : x = 2304 * ((x / 256) / 9) + 2098 := by
      calc x = 256 * (x / 256) + 50 := hq_eq
        _ = 256 * (9 * ((x / 256) / 9) + 8) + 50 := congrArg (fun z => 256 * z + 50) hq_div
        _ = 2304 * ((x / 256) / 9) + 2098 := by ring
    rw [hx_split, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hx81 : x % 81 = 46 := by
    have hd : 81 ∣ 14348907 := ⟨177147, by norm_num⟩
    rw [← Nat.mod_mod_of_dvd x hd, hx315]
  have hx82944 : x % 82944 = 36658 := by
    have hq_eq : x = 1024 * (x / 1024) + 818 := by
      have := (Nat.div_add_mod x 1024).symm; rw [hx1024] at this; exact this
    have hq81 : (x / 1024) % 81 = 35 := by
      have h1 : (1024 * (x / 1024) + 818) % 81 = 46 := by rw [← hq_eq]; exact hx81
      have h2 : (1024 * ((x / 1024) % 81) + 818) % 81 = 46 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [Nat.add_mod, Nat.mul_mod] at h1
        exact h1
      have hlt : (x / 1024) % 81 < 81 := Nat.mod_lt _ (by decide)
      generalize (x / 1024) % 81 = r at h2 hlt ⊢
      clear hx315 hx1024 hx9 hx256 hx2304 hx81 hq_eq h1
      omega
    have hq_div : x / 1024 = 81 * ((x / 1024) / 81) + 35 := by
      have := (Nat.div_add_mod (x / 1024) 81).symm; rw [hq81] at this; exact this
    have hx_split : x = 82944 * ((x / 1024) / 81) + 36658 := by
      calc x = 1024 * (x / 1024) + 818 := hq_eq
        _ = 1024 * (81 * ((x / 1024) / 81) + 35) + 818 := congrArg (fun z => 1024 * z + 818) hq_div
        _ = 82944 * ((x / 1024) / 81) + 36658 := by ring
    rw [hx_split, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have ht_ex : ∃ t' : ℕ, x = 82 + 288 * (127 + 288 * t') ∧ t' % 3 ^ 11 = 95159 := by
    set t := x / 82944
    have hx_eq : x = 82944 * t + 36658 := by
      have := (Nat.div_add_mod x 82944).symm; rw [hx82944] at this; exact this
    refine ⟨t, by rw [hx_eq]; ring, ?_⟩
    change t % 177147 = 95159
    have hx_eq3 : x = 14348907 * (x / 14348907) + 1005904 := by
      have := (Nat.div_add_mod x 14348907).symm; rw [hx315] at this; exact this
    have heq81 : 81 * (1024 * t) + 36658 = 81 * (177147 * (x / 14348907) + 11966) + 36658 := by
      calc 81 * (1024 * t) + 36658 = 82944 * t + 36658 := by ring
        _ = x := hx_eq.symm
        _ = 14348907 * (x / 14348907) + 1005904 := hx_eq3
        _ = 81 * (177147 * (x / 14348907) + 11966) + 36658 := by ring
    have hdiv : 1024 * t = 177147 * (x / 14348907) + 11966 :=
      Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel heq81)
    have ht_mod : (1024 * t) % 177147 = 11966 := by
      rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
    have hinv : (1024 * 35464) % 177147 = 1 := by norm_num
    have hmul := congrArg (fun z => (35464 * z) % 177147) ht_mod
    have lhs_eq : (35464 * ((1024 * t) % 177147)) % 177147 = t % 177147 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm 35464 1024, Nat.mul_mod, hinv, one_mul, Nat.mod_mod]
    have rhs_eq : (35464 * 11966) % 177147 = 95159 := by norm_num
    rw [lhs_eq, rhs_eq] at hmul
    exact hmul
  have hx_live : Live x := by
    obtain ⟨t', ht', _⟩ := ht_ex
    rw [ht']
    clear hx315 hx1024 hx9 hx256 hx2304 hx81 hx82944 ht'
    exact donorLive (127 + 288 * t') (by omega) (by omega) (by omega)
  exact ⟨hx9, hx2304, ht_ex, hx_live⟩

/-- Uniform input-dependent-clock lower-arm Floor companion-five helper construction for EVERY
`k ≥ 43`: on the explicit dyadic cell `u = u0 + 2^(k-4)*(w0 + 1024*q)`, `c := T^[2*k+1](B)`
is a live Floor companion-five parent in Ball 1 (`t' ≡ 95159 mod 3^11`, `c % 1024 = 818`,
`c % 9 = 1`) with `0 < c` and `2 * c < B`, and `u` covers every 3-adic residue class mod `3^M`
(in particular all five Floor caller balls) by CRT. -/
theorem uniform_floor_lower_helper (k : ℕ) (hk : 43 ≤ k) :
    ∃ u0 < 2 ^ (k - 4), ∃ w0 < 1024,
      (∀ q : ℕ,
        let u := u0 + 2 ^ (k - 4) * (w0 + 1024 * q)
        let B := 82 + 288 * (2 ^ k * u - 1)
        let c := shortcutStep^[2 * k + 1] B
        0 < c ∧ 2 * c < B ∧ c % 9 = 1 ∧ c % 2304 = 2098 ∧ c % 1024 = 818 ∧
        (∃ t' : ℕ, c = 82 + 288 * (127 + 288 * t') ∧ t' % 3 ^ 11 = 95159) ∧
        Live c) ∧
      (∀ M r3 : ℕ, r3 < 3 ^ M → ∃ q : ℕ, (u0 + 2 ^ (k - 4) * (w0 + 1024 * q)) % 3 ^ M = r3) := by
  set j := k - 4 with hj
  set p := k - 42 with hp
  have hp1 : 1 ≤ p := by omega
  have hjp : j = p + 38 := by omega
  have hcop1 : Nat.Coprime (3 ^ (k - 3)) (2 ^ j) :=
    Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨u0, hu0lt, hu0mod⟩ :=
    solve_mod_coprime (a := 3 ^ (k - 3)) (m := 2 ^ j) (target := 2 ^ p * 19269807793 + 1)
      (by positivity) hcop1
  have hu0pos : 0 < u0 := by
    by_contra h0
    have hz : u0 = 0 := by omega
    rw [hz, mul_zero, Nat.zero_mod] at hu0mod
    have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    have hdiv : 2 ∣ (2 ^ p * 19269807793 + 1) % 2 ^ j := by rw [← hu0mod]; exact dvd_zero 2
    have hdiv2 : 2 ∣ 2 ^ p * 19269807793 + 1 := (Nat.dvd_mod_iff h2j).mp hdiv
    have hdiv3 : 2 ∣ 2 ^ p * 19269807793 := dvd_mul_of_dvd_left h2p _
    have : 2 ∣ 1 := (Nat.dvd_add_right hdiv3).mp hdiv2
    omega
  -- Express `3^(k-3)*u0 - 1 = 2^p * 19269807793 + 2^j * n0`
  have hsmall_target : 2 ^ p * 19269807793 + 1 < 2 ^ j := by
    rw [hjp, pow_add]
    have h1 : 19269807793 < 2 ^ 38 := by norm_num
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hmod_eq : (3 ^ (k - 3) * u0) % 2 ^ j = 2 ^ p * 19269807793 + 1 := by
    rw [hu0mod, Nat.mod_eq_of_lt hsmall_target]
  set n0 := (3 ^ (k - 3) * u0) / 2 ^ j with hn0
  have hdiv_eq : 3 ^ (k - 3) * u0 = 2 ^ j * n0 + (2 ^ p * 19269807793 + 1) := by
    have := Nat.div_add_mod (3 ^ (k - 3) * u0) (2 ^ j)
    rw [hmod_eq] at this
    exact this.symm
  have hcop2 : Nat.Coprime (3 ^ (k + 12)) 1024 := Nat.Coprime.pow_left _ (by norm_num)
  set c0 := 1005904 + 3 ^ 15 * n0 with hc0
  obtain ⟨w0, hw0lt, hw0mod⟩ :=
    solve_mod_coprime (a := 3 ^ (k + 12)) (m := 1024) (target := 818 + 1024 - c0 % 1024)
      (by decide) hcop2
  refine ⟨u0, hu0lt, w0, hw0lt, ?_, ?_⟩
  · intro q
    set w := w0 + 1024 * q
    set u := u0 + 2 ^ j * w
    set B := 82 + 288 * (2 ^ k * u - 1)
    have hupos : 0 < u := by omega
    have h2k : 2 * k + 1 = j + (k + 5) := by omega
    have hc_eval : shortcutStep^[2 * k + 1] B = c0 + 3 ^ (k + 12) * w := by
      rw [h2k, Function.iterate_add_apply shortcutStep j (k + 5), tower_lower k u (by omega) hupos]
      have harg : 3 ^ (k - 3) * u - 1 = 2 ^ p * (19269807793 + 2 ^ 38 * (n0 + 3 ^ (k - 3) * w)) := by
        have h1 : 3 ^ (k - 3) * u = 2 ^ j * (n0 + 3 ^ (k - 3) * w) + (2 ^ p * 19269807793 + 1) := by
          dsimp [u]; rw [Nat.mul_add, hdiv_eq]; ring
        have h2 : 2 ^ j = 2 ^ p * 2 ^ 38 := by rw [hjp, pow_add]
        rw [h1, h2, ← Nat.add_assoc, Nat.add_sub_cancel]
        ring
      rw [harg, hjp, show p + 38 = 38 + p by omega,
        Function.iterate_add_apply shortcutStep 38 p, even_steps p, word_W0]
      have hpow : 3 ^ 15 * 3 ^ (k - 3) = 3 ^ (k + 12) := by
        rw [← pow_add, show 15 + (k - 3) = k + 12 by omega]
      dsimp [c0]
      calc 1005904 + 3 ^ 15 * (n0 + 3 ^ (k - 3) * w)
          = 1005904 + 3 ^ 15 * n0 + (3 ^ 15 * 3 ^ (k - 3)) * w := by ring
        _ = 1005904 + 3 ^ 15 * n0 + 3 ^ (k + 12) * w := by rw [hpow]
    set c := shortcutStep^[2 * k + 1] B
    have hc_pos : 0 < c := by rw [hc_eval]; dsimp [c0]; omega
    -- Strict size bound `2 * c < B`
    have hsb := size_bound k hk
    have h2j_pos : 0 < 2 ^ j := by positivity
    have h3pow : 3 ^ (k + 12) = 3 ^ 15 * 3 ^ (k - 3) := by
      rw [← pow_add, show 15 + (k - 3) = k + 12 by omega]
    have h2pow : 2 ^ (2 * k - 4) = 2 ^ j * 2 ^ k := by
      rw [← pow_add, show j + k = 2 * k - 4 by omega]
    have hn0_lt : 3 ^ 15 * n0 < 72 * (2 ^ k * u0) := by
      have h1 : 2 ^ j * (3 ^ 15 * n0) < 3 ^ (k + 12) * u0 := by
        have hlt : 2 ^ j * n0 < 3 ^ (k - 3) * u0 := by omega
        calc 2 ^ j * (3 ^ 15 * n0) = 3 ^ 15 * (2 ^ j * n0) := by ring
          _ < 3 ^ 15 * (3 ^ (k - 3) * u0) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
          _ = 3 ^ (k + 12) * u0 := by rw [← Nat.mul_assoc, ← h3pow]
      have h2 : 3 ^ (k + 12) * u0 < 2 ^ j * (72 * (2 ^ k * u0)) := by
        calc 3 ^ (k + 12) * u0 < (72 * 2 ^ (2 * k - 4)) * u0 := Nat.mul_lt_mul_of_pos_right hsb hu0pos
          _ = 2 ^ j * (72 * (2 ^ k * u0)) := by rw [h2pow]; ring
      exact Nat.lt_of_mul_lt_mul_left (lt_trans h1 h2)
    have hconst_lt : 2 * 1005904 + 206 < 144 * (2 ^ k * u0) := by
      have hk43 : 2 ^ 43 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have hbase : 2 * 1005904 + 206 < 144 * 2 ^ 43 := by decide +kernel
      have hle : 144 * 2 ^ 43 ≤ 144 * (2 ^ k * u0) := by
        calc 144 * 2 ^ 43 ≤ 144 * 2 ^ k := Nat.mul_le_mul_left 144 hk43
          _ ≤ 144 * 2 ^ k * u0 := Nat.le_mul_of_pos_right _ hu0pos
          _ = 144 * (2 ^ k * u0) := by ring
      exact lt_of_lt_of_le hbase hle
    have hw_le : 2 * (3 ^ (k + 12) * w) ≤ 288 * (2 ^ k * (2 ^ j * w)) := by
      have hle : 2 * 3 ^ (k + 12) ≤ 288 * 2 ^ (2 * k - 4) := by omega
      calc 2 * (3 ^ (k + 12) * w) = (2 * 3 ^ (k + 12)) * w := by ring
        _ ≤ (288 * 2 ^ (2 * k - 4)) * w := Nat.mul_le_mul_right w hle
        _ = 288 * (2 ^ k * (2 ^ j * w)) := by rw [h2pow]; ring
    have h2c_lt_B : 2 * c < B := by
      have hB_exp : B = 288 * (2 ^ k * u0) + 288 * (2 ^ k * (2 ^ j * w)) - 206 := by
        dsimp [B, u]
        have h1 : 1 ≤ 2 ^ k * (u0 + 2 ^ j * w) := Nat.mul_pos (by positivity) (by omega)
        have h2 : 288 * (2 ^ k * (u0 + 2 ^ j * w)) =
            288 * (2 ^ k * u0) + 288 * (2 ^ k * (2 ^ j * w)) := by ring
        omega
      rw [hc_eval, hB_exp]
      dsimp [c0]
      have h315 : (3 : ℕ) ^ 15 * n0 = 14348907 * n0 := rfl
      rw [h315] at hn0_lt
      omega
    -- Mod 1024 = 818
    have hc_mod1024 : c % 1024 = 818 := by
      rw [hc_eval]
      have h1 : (3 ^ (k + 12) * w) % 1024 = (3 ^ (k + 12) * w0) % 1024 := by
        dsimp [w]
        rw [Nat.mul_add, show 3 ^ (k + 12) * (1024 * q) = 1024 * (3 ^ (k + 12) * q) by ring,
          Nat.add_mul_mod_self_left]
      rw [Nat.add_mod, h1, hw0mod]
      have hlt : c0 % 1024 < 1024 := Nat.mod_lt _ (by decide)
      omega
    -- Mod 14348907 (= 3^15) = 1005904 = (36658 + 82944 * 95159) % 14348907
    have hc_mod3_15 : c % 14348907 = 1005904 := by
      rw [hc_eval]
      dsimp [c0]
      have hfac : 1005904 + 14348907 * n0 + 3 ^ (k + 12) * w =
          1005904 + 14348907 * (n0 + 3 ^ (k - 3) * w) := by
        rw [h3pow]
        change 1005904 + 14348907 * n0 + 14348907 * 3 ^ (k - 3) * w =
          1005904 + 14348907 * (n0 + 3 ^ (k - 3) * w)
        ring
      rw [hfac, Nat.add_mul_mod_self_left]
    obtain ⟨hc_mod9, hc_mod2304, ht_ex, hc_live⟩ := floor_ball_of_mods c hc_mod1024 hc_mod3_15
    exact ⟨hc_pos, h2c_lt_B, hc_mod9, hc_mod2304, hc_mod1024, ht_ex, hc_live⟩
  · intro M r3 hr3
    have hcop3 : Nat.Coprime (2 ^ j * 1024) (3 ^ M) := by
      have : 2 ^ j * 1024 = 2 ^ (j + 10) := by rw [pow_add]; norm_num
      rw [this]
      exact Nat.Coprime.pow _ _ (by norm_num)
    obtain ⟨q, _, hqmod⟩ :=
      solve_mod_coprime (a := 2 ^ j * 1024) (m := 3 ^ M)
        (target := r3 + 3 ^ M - (u0 + 2 ^ j * w0) % 3 ^ M) (by positivity) hcop3
    refine ⟨q, ?_⟩
    rw [show u0 + 2 ^ j * (w0 + 1024 * q) = (u0 + 2 ^ j * w0) + (2 ^ j * 1024) * q by ring,
      Nat.add_mod, hqmod, Nat.add_mod_mod]
    have hlt : (u0 + 2 ^ j * w0) % 3 ^ M < 3 ^ M := Nat.mod_lt _ (by positivity)
    rw [Nat.add_sub_of_le (Nat.le_trans (le_of_lt hlt) (Nat.le_add_left _ _)),
      Nat.add_mod_right, Nat.mod_eq_of_lt hr3]

/-- Exact periodic two-arm obstruction: across one 11-step period of the `-17` cycle (`k ↦ k+11`,
`o_k ↦ o_k + 7`), any step-increment `(dj, de)` keeping `c / B` bounded (`3^(11+de) ≤ 2^(11+dj)`)
forces the upper-arm odd-step increment `4 + de` to satisfy `3^(4+de) < 2^dj`, because
`2^11 = 2048 < 2187 = 3^7`. Consequently no fixed periodic upper-arm word can fix a negative
`-17`-cycle anchor `z_k < 0`. -/
theorem periodic_upper_obstruction (dj de : ℕ) (hbound : 3 ^ (11 + de) ≤ 2 ^ (11 + dj)) :
    3 ^ (4 + de) < 2 ^ dj := by
  have h1 : 2187 * 3 ^ (4 + de) ≤ 2048 * 2 ^ dj := by
    have lhs : 2187 * 3 ^ (4 + de) = 3 ^ (11 + de) := by
      rw [show (2187 : ℕ) = 3 ^ 7 by norm_num, ← pow_add, show 7 + (4 + de) = 11 + de by omega]
    have rhs : 2048 * 2 ^ dj = 2 ^ (11 + dj) := by
      rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]
    rw [lhs, rhs]; exact hbound
  have hpos : 0 < 3 ^ (4 + de) := by positivity
  omega

-- Full-progression two-arm Floor companion-five Paid witnesses at k = 43, 44, 45

private theorem two_arm_cert {B_base B_step c_base c_step loB hiB hiC : ℕ}
    (hB_pos : 0 < B_base) (hc_pos : 0 < c_base)
    (hlo : (⟨B_base, B_step⟩ : TriplingLowerAffineForm).Joins ⟨c_base, c_step⟩ loB 0)
    (hhi : (⟨B_base, B_step⟩ : TriplingLowerAffineForm).upper.Joins
      (⟨c_base, c_step⟩ : TriplingLowerAffineForm).upper hiB hiC)
    (hsmall : 5 * c_base < B_base ∧ 5 * c_step ≤ B_step)
    (r : ℕ) :
    shortcutStep^[loB] (B_base + B_step * r) = c_base + c_step * r ∧
    shortcutStep^[hiB] (9 * (B_base + B_step * r) - 1) =
      shortcutStep^[hiC] (9 * (c_base + c_step * r) - 1) ∧
    5 * (c_base + c_step * r) < B_base + B_step * r := by
  refine ⟨joinEq hlo r, ?_, by nlinarith [hsmall.1, hsmall.2]⟩
  have h1 := joinEq hhi r
  rw [upper_value hB_pos r, upper_value hc_pos r] at h1
  exact h1

/-- Complete two-arm Floor companion-five `Paid` family at `k = 44`:
`h_B = 786072905693420749385575170047 + 2^105 * r`, `lo = (88, 0)`, `hi = (110, 22)`,
`5 * c < B`, `c ∈ Floor Ball 1` (`t' ≡ 95159 mod 3^11`), hitting all five 3-adic Floor balls by CRT. -/
theorem two_arm_paid_k44 {W : ℕ → ℕ} (r : ℕ)
    (order : W (42536666425977492132168339821362 + 2195079070597190410676780226576384 * r) <
             W (226388996839705175823045648973618 + 11682667931703362164193616740745216 * r)) :
    Row314CommonRank.Paid W (786072905693420749385575170047 + 40564819207303340847894502572032 * r) := by
  have hcert := two_arm_cert
    (B_base := 226388996839705175823045648973618)
    (B_step := 11682667931703362164193616740745216)
    (c_base := 42536666425977492132168339821362)
    (c_step := 2195079070597190410676780226576384)
    (loB := 88) (hiB := 110) (hiC := 22)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) r
  have hp : Row314CommonRank.parent (786072905693420749385575170047 +
      40564819207303340847894502572032 * r) =
      226388996839705175823045648973618 + 11682667931703362164193616740745216 * r := by
    unfold Row314CommonRank.parent; omega
  exact Or.inr (Or.inr (Or.inl
    ⟨42536666425977492132168339821362 + 2195079070597190410676780226576384 * r,
      by omega, by omega, hp.symm ▸ order,
      ⟨88, 0, hp.symm ▸ hcert.1⟩, ⟨110, 22, hp.symm ▸ hcert.2.1⟩⟩))

/-- Complete two-arm Floor companion-five `Paid` family at `k = 43`:
`h_B = 4962254118596253244170086383615 + 2^105 * r`, `lo = (87, 0)`, `hi = (110, 23)`,
`5 * c < B`, `c ∈ Floor Ball 1`. -/
theorem two_arm_paid_k43 {W : ℕ → ℕ} (r : ℕ)
    (order : W (179014564370008536545991589585714 + 1463386047064793607117853484384256 * r) <
             W (1429129186155720934320984878481202 + 11682667931703362164193616740745216 * r)) :
    Row314CommonRank.Paid W (4962254118596253244170086383615 + 40564819207303340847894502572032 * r) := by
  have hcert := two_arm_cert
    (B_base := 1429129186155720934320984878481202)
    (B_step := 11682667931703362164193616740745216)
    (c_base := 179014564370008536545991589585714)
    (c_step := 1463386047064793607117853484384256)
    (loB := 87) (hiB := 110) (hiC := 23)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) r
  have hp : Row314CommonRank.parent (4962254118596253244170086383615 +
      40564819207303340847894502572032 * r) =
      1429129186155720934320984878481202 + 11682667931703362164193616740745216 * r := by
    unfold Row314CommonRank.parent; omega
  exact Or.inr (Or.inr (Or.inl
    ⟨179014564370008536545991589585714 + 1463386047064793607117853484384256 * r,
      by omega, by omega, hp.symm ▸ order,
      ⟨87, 0, hp.symm ▸ hcert.1⟩, ⟨110, 23, hp.symm ▸ hcert.2.1⟩⟩))

/-- Complete two-arm Floor companion-five `Paid` family at `k = 45`:
`h_B = 41098934360130487406587417722879 + 2^107 * r`, `lo = (90, 0)`, `hi = (112, 22)`,
`5 * c < B`, `c ∈ Floor Ball 1`. -/
theorem two_arm_paid_k45 {W : ℕ → ℕ} (r : ℕ)
    (order : W (1667986183607734458225718121861938 + 6585237211791571232030340679729152 * r) <
             W (11836493095717580373097176304189234 + 46730671726813448656774466962980864 * r)) :
    Row314CommonRank.Paid W (41098934360130487406587417722879 + 162259276829213363391578010288128 * r) := by
  have hcert := two_arm_cert
    (B_base := 11836493095717580373097176304189234)
    (B_step := 46730671726813448656774466962980864)
    (c_base := 1667986183607734458225718121861938)
    (c_step := 6585237211791571232030340679729152)
    (loB := 90) (hiB := 112) (hiC := 22)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) r
  have hp : Row314CommonRank.parent (41098934360130487406587417722879 +
      162259276829213363391578010288128 * r) =
      11836493095717580373097176304189234 + 46730671726813448656774466962980864 * r := by
    unfold Row314CommonRank.parent; omega
  exact Or.inr (Or.inr (Or.inl
    ⟨1667986183607734458225718121861938 + 6585237211791571232030340679729152 * r,
      by omega, by omega, hp.symm ▸ order,
      ⟨90, 0, hp.symm ▸ hcert.1⟩, ⟨112, 22, hp.symm ▸ hcert.2.1⟩⟩))

#print axioms tower_lower
#print axioms word_W0
#print axioms uniform_floor_lower_helper
#print axioms periodic_upper_obstruction
#print axioms two_arm_paid_k43
#print axioms two_arm_paid_k44
#print axioms two_arm_paid_k45

end CollatzConjecture.Row314FloorTowerTransfer
