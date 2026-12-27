import Collatz.Community.Ledger.AlignedReceiverPaid
import Collatz.Community.Ledger.AlignedReceiverMeeting
import Collatz.Community.Ledger.OriginalWalletGraph

/-! # The 317-to-4 purchase, uniform in `r`, on two sparse families of n-da3d922ac8

Formalizes case (ii) of the positive purchase in n-da3d922ac8 (@alfredrossi) for every `r ≥ 700`
at once (draft by @erichou). With `w = 2^316·3^32`, `y = 3^233`, `T = shortcutStep` and a base `b`,
put `x = T^[316](9b-1)` and `B = b + w·j`, `j = z + 2^r·t`, where `2^r ∣ x + y·z + 1`, `z < 2^r`,
`r ≥ 700` and `t < 2^(log₂(3^r) - r - 370)`. Then `OriginalWalletGraph.Callback B` holds: every
shortcut-invariant `P` with strict Below at the one-family rank satisfies `P B ↔ P (9B-1)`.

The helper is `D` with `81·D = 8·T^[316](9B-1) + 2` (the note's `D = 10+144(U-152)/2187`).
* `helper_survives`: `4D-1` survives its full bit length, for every `r`: six fixed steps
  (`AlignedReceiverMeeting.meeting_six`, @jackrichardson), then the odd run of `A = 2^r·q - 1`
  (increasing), then halving bounds from `2^k ≤ 3^r` and `81(4D-1)+105 = 32·2^r·q`.
* `callback_of`: if `B ∈ S`, `AlignedReceiverPaid.paid_of_row_zero` (@jtsonis) with the meeting
  `T^[317](9B-1) = T^[4](9D-1)`; if `B ∉ S`, the landed `outside`. So `S B` is not needed.
* `family`: the generic statement over the numerical premises (the 316-step affine form, the
  residue `z₀` of `z` modulo `2^256`, the affine helper `D = D₀ + D₁·v`, the costs at the lower
  clocks), which the instance files check by `decide +kernel`.

This extends `AlignedReceiverBlock14242.paid_block` (r = 700, t < 2^39, one family) and the
premises of `AlignedReceiverFamily13417` (fixed grid, conditional on `S B` and helper survival).
Nothing about the other aligned families, the 45-step census or case (i) is proved here. -/

namespace CollatzConjecture.SparseMeeting317

open TriplingOneFamilySparseRequests TriplingMersenneSupport

/-! ## Survival of the helper source -/

/-- Survival from a lower bound on the whole tested prefix. -/
theorem drops_false_of_le (n : ℕ) :
    ∀ f x, (∀ i, i ≤ f → n ≤ shortcutStep^[i] x) → drops n f x = false
  | 0, x, h => by
      have h0 : n ≤ x := h 0 le_rfl
      show decide (0 < x ∧ x < n) = false
      exact decide_eq_false (fun hx => absurd hx.2 (Nat.not_lt.mpr h0))
  | f+1, x, h => by
      have h0 : n ≤ x := h 0 (Nat.zero_le _)
      have rest : drops n f (shortcutStep x) = false :=
        drops_false_of_le n f (shortcutStep x) (fun i hi => by
          have := h (i+1) (Nat.succ_le_succ hi)
          rwa [Function.iterate_succ_apply] at this)
      show (decide (0 < x ∧ x < n) || drops n f (shortcutStep x)) = false
      rw [rest, Bool.or_false]
      exact decide_eq_false (fun hx => absurd hx.2 (Nat.not_lt.mpr h0))

theorem six_prefix (u i : ℕ) (hi : i < 6) : 39 + 576*u ≤ shortcutStep^[i] (39 + 576*u) := by
  have s1 : shortcutStep (39 + 576*u) = 59 + 864*u := by
    rw [shortcutStep_of_mod_two_eq_one (n := 39 + 576*u) (by omega)]; omega
  have s2 : shortcutStep (59 + 864*u) = 89 + 1296*u := by
    rw [shortcutStep_of_mod_two_eq_one (n := 59 + 864*u) (by omega)]; omega
  have s3 : shortcutStep (89 + 1296*u) = 134 + 1944*u := by
    rw [shortcutStep_of_mod_two_eq_one (n := 89 + 1296*u) (by omega)]; omega
  have s4 : shortcutStep (134 + 1944*u) = 67 + 972*u := by
    rw [shortcutStep_of_mod_two_eq_zero (n := 134 + 1944*u) (by omega)]; omega
  have s5 : shortcutStep (67 + 972*u) = 101 + 1458*u := by
    rw [shortcutStep_of_mod_two_eq_one (n := 67 + 972*u) (by omega)]; omega
  interval_cases i
  · exact le_rfl
  · show _ ≤ shortcutStep (39 + 576*u)
    rw [s1]; omega
  · show _ ≤ shortcutStep (shortcutStep (39 + 576*u))
    rw [s1, s2]; omega
  · show _ ≤ shortcutStep (shortcutStep (shortcutStep (39 + 576*u)))
    rw [s1, s2, s3]; omega
  · show _ ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep (39 + 576*u))))
    rw [s1, s2, s3, s4]; omega
  · show _ ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (39 + 576*u)))))
    rw [s1, s2, s3, s4, s5]; omega

theorem exists_u {D : ℕ} (h144 : D % 144 = 10) : ∃ u, D = 10 + 144*u := ⟨D/144, by omega⟩

theorem src_eq {D u : ℕ} (hu : D = 10 + 144*u) : 4*D-1 = 39 + 576*u := by omega

theorem four_le {A D : ℕ} (hD : 81*D = 8*A+2) : 4*D-1 ≤ A := by omega

theorem scaled_src {A D N : ℕ} (hD : 81*D = 8*A+2) (hA : A + 1 = N) :
    81*(4*D-1) + 105 = 32*N := by omega

theorem scale (e a N : ℕ) (h : 81*a + 105 = 32*N) : 81*(e*a) + 105*e = 32*(e*N) := by
  calc 81*(e*a) + 105*e = e*(81*a + 105) := by ring
    _ = e*(32*N) := by rw [h]
    _ = 32*(e*N) := by ring

theorem halving_key {a e p R : ℕ} (h5 : 81*a + 105*e = 32*p) (h6 : 64*p ≤ R) (he : 1 ≤ e) :
    a ≤ R - 1 := by omega

/-- The step of `A` lands on the common value of the meeting. -/
theorem stepA {A D : ℕ} (hD : 81*D = 8*A+2) (h144 : D % 144 = 10) :
    shortcutStep A = (243*D + 2)/16 := by
  obtain ⟨u, rfl⟩ := exists_u h144
  have e : A = 2*(50 + 729*u) + 1 := by omega
  rw [e, shortcutStep_two_mul_add_one]
  omega

/-- From step `6` on, the orbit of `4D-1` is the orbit of `A = 2^r·q - 1` shifted by one. -/
theorem after_six {A q r k D m : ℕ} (hA : A + 1 = 2^r*q) (hD : 81*D = 8*A+2)
    (hk : 2^k ≤ 3^r) (him : m + 6 ≤ k - 1) :
    4*D-1 ≤ shortcutStep^[m+1] A := by
  have nA : 4*D-1 ≤ A := four_le hD
  rcases Nat.lt_or_ge r (m+1) with hp | hp
  · -- past the odd run: halving bound
    obtain ⟨m', hm'⟩ : ∃ m', m + 1 = m' + r := ⟨m + 1 - r, by omega⟩
    have hb' : m' + r + 6 ≤ k := by omega
    rw [hm', Function.iterate_add_apply, Nat.eq_sub_of_add_eq hA,
      shortcutIterate_two_pow_mul_sub_one]
    have hl := le_two_pow_mul_shortcutIterate m' (3^r*q - 1)
    have hpow : 2^(m'+r+6) ≤ 3^r := (Nat.pow_le_pow_right (by norm_num) hb').trans hk
    have h6 : 64*(2^m'*(2^r*q)) ≤ 3^r*q := by
      have e : 64*(2^m'*(2^r*q)) = 2^(m'+r+6)*q := by ring
      rw [e]
      exact Nat.mul_le_mul_right q hpow
    have h5 := scale (2^m') (4*D-1) (2^r*q) (scaled_src hD hA)
    have key := halving_key h5 h6 Nat.one_le_two_pow
    exact Nat.le_of_mul_le_mul_left (key.trans hl) (by positivity)
  · -- inside the odd run: increasing
    have sp : 2^r*q = 2^(m+1)*(2^(r-(m+1))*q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hp]
    have eA : A = 2^(m+1)*(2^(r-(m+1))*q) - 1 := Nat.eq_sub_of_add_eq (hA.trans sp)
    have c : 2^(m+1)*(2^(r-(m+1))*q) - 1 ≤ 3^(m+1)*(2^(r-(m+1))*q) - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)) 1
    rw [eA, shortcutIterate_two_pow_mul_sub_one]
    exact nA.trans (eA.trans_le c)

/-- The helper source `4D-1` survives its full bit length, for every `r`. -/
theorem helper_survives {A q r k D : ℕ} (hA : A + 1 = 2^r*q)
    (hD : 81*D = 8*A+2) (h144 : D % 144 = 10) (h154 : 154 ≤ D) (hk : 2^k ≤ 3^r)
    (hsize : 4*D-1 < 2^(k-1)) :
    drops (4*D-1) (Nat.size (4*D-1)) (4*D-1) = false := by
  apply drops_false_of_le
  intro i hi
  have sz : Nat.size (4*D-1) ≤ k - 1 := Nat.size_le.mpr hsize
  rcases Nat.lt_or_ge i 6 with h6 | h6
  · obtain ⟨u, hu⟩ := exists_u h144
    rw [src_eq hu]
    exact six_prefix u i h6
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 6 := ⟨i - 6, (Nat.sub_add_cancel h6).symm⟩
    have e6 : shortcutStep^[m+6] (4*D-1) = shortcutStep^[m+1] A := by
      rw [Function.iterate_add_apply shortcutStep m 6, AlignedReceiverMeeting.meeting_six h154 h144,
        ← stepA hD h144]
      exact (Function.iterate_succ_apply shortcutStep m A).symm
    rw [e6]
    exact after_six hA hD hk (hi.trans sz)

/-! ## The callback -/

/-- The 317-to-4 meeting of the upper arms. -/
theorem meet {B D A : ℕ} (h316 : shortcutStep^[316] (9*B-1) = A) (hD : 81*D = 8*A+2)
    (h144 : D % 144 = 10) (h154 : 154 ≤ D) :
    shortcutStep^[317] (9*B-1) = shortcutStep^[4] (9*D-1) := by
  rw [show (317:ℕ) = 316 + 1 from rfl, Function.iterate_succ_apply' shortcutStep 316 (9*B-1), h316,
    AlignedReceiverMeeting.meeting_four h154 h144, stepA hD h144]

/-- The label argument: if `B ∈ S`, the paid purchase through `D`; otherwise `outside`. -/
theorem callback_of {B D A q r k i : ℕ} (hA : A + 1 = 2^r*q)
    (h316 : shortcutStep^[316] (9*B-1) = A) (hD : 81*D = 8*A+2) (h144 : D % 144 = 10)
    (h154 : 154 ≤ D) (hlt : D < B) (hk : 2^k ≤ 3^r) (hsize : 4*D-1 < 2^(k-1))
    (bLow : 196609 * shortcutStep^[i] B ≤ B) (dLow : 196609 * shortcutStep^[79] D ≤ B) :
    OriginalWalletGraph.Callback B := by
  intro P hp below
  have pB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  cases hB : sparse Nat.size paperRequests B with
  | false =>
    exact outside OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp pB hB below
  | true =>
    exact AlignedReceiverPaid.paid_of_row_zero hp hB h154 h144
      (helper_survives hA hD h144 h154 hk hsize) hlt below bLow dLow
      (meet h316 hD h144 h154)

/-! ## Arithmetic of the family -/

theorem cancel_mod {m y x z z0 : ℕ} (cop : Nat.Coprime m y) (h1 : m ∣ x + y*z + 1)
    (h2 : m ∣ x + y*z0 + 1) (hz0 : z0 < m) : z % m = z0 := by
  have e1 : y*z + (x+1) ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show y*z + (x+1) = x + y*z + 1 by ring]; exact h1)
  have e2 : y*z0 + (x+1) ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show y*z0 + (x+1) = x + y*z0 + 1 by ring]; exact h2)
  have e4 : y*z ≡ y*z0 [MOD m] := Nat.ModEq.add_right_cancel' (x+1) (e1.trans e2.symm)
  have e5 : z ≡ z0 [MOD m] := Nat.ModEq.cancel_left_of_coprime cop e4
  exact (show z % m = z0 % m from e5).trans (Nat.mod_eq_of_lt hz0)

theorem big_pow {r : ℕ} (hr : 700 ≤ r) : 2^(r+370) ≤ 3^r := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    calc 2^(n+1+370) = 2^((n+370)+1) := by rw [show n + 1 + 370 = (n+370)+1 by omega]
      _ = 2^(n+370)*2 := pow_succ 2 (n+370)
      _ ≤ 3^n*3 := Nat.mul_le_mul ih (by norm_num)
      _ = 3^(n+1) := (pow_succ 3 n).symm

theorem log_facts {r : ℕ} (hr : 700 ≤ r) :
    2^(Nat.log 2 (3^r)) ≤ 3^r ∧ r + 370 ≤ Nat.log 2 (3^r) :=
  ⟨Nat.pow_log_le_self 2 (pow_pos (by norm_num) r).ne',
    Nat.le_log_of_pow_le (by norm_num) (big_pow hr)⟩

theorem nine_shift {b E : ℕ} (hb : 0 < b) : 9*b + E - 1 = (9*b - 1) + E := by omega

/-- The 316-step affine form along the stride `w = 2^316·c/9`. -/
theorem upper316 {b w c y x j : ℕ} (hb : 0 < b) (hw9 : 9*w = 2^316*c) (hy : 3^199*c = y)
    (h316 : shortcutStep^[316] (9*b-1) = x) (o316 : shortcutOddCount 316 (9*b-1) = 199) :
    shortcutStep^[316] (9*(b + w*j) - 1) = x + y*j := by
  have m : 9*(b + w*j) = 9*b + 2^316*(c*j) := by
    rw [← mul_assoc, ← hw9]; ring
  rw [m, nine_shift hb, shortcutIterate_add_two_pow_mul, h316, o316, ← mul_assoc, hy]

theorem odd_run {x y z r t q : ℕ} (hq : x + y*z + 1 = 2^r*q) :
    x + y*(z + 2^r*t) + 1 = 2^r*(q + y*t) := by
  calc x + y*(z + 2^r*t) + 1 = (x + y*z + 1) + 2^r*(y*t) := by ring
    _ = 2^r*q + 2^r*(y*t) := by rw [hq]
    _ = 2^r*(q + y*t) := by ring

theorem split256 {z z0 r t : ℕ} (hz : z % 2^256 = z0) (hr : 256 ≤ r) :
    z + 2^r*t = z0 + 2^256*(z/2^256 + 2^(r-256)*t) := by
  have e : (2:ℕ)^r = 2^256*2^(r-256) := by rw [← pow_add, Nat.add_sub_of_le hr]
  have hz' := Nat.mod_add_div z (2^256)
  rw [hz] at hz'
  calc z + 2^r*t = (z0 + 2^256*(z/2^256)) + 2^r*t := by rw [hz']
    _ = z0 + 2^256*(z/2^256 + 2^(r-256)*t) := by rw [e]; ring

theorem helper_eq {D0 D1 x y z0 v : ℕ} (hD0 : 81*D0 = 8*(x + y*z0) + 2)
    (hD1 : 81*D1 = 8*(y*2^256)) :
    81*(D0 + D1*v) = 8*(x + y*(z0 + 2^256*v)) + 2 := by
  calc 81*(D0 + D1*v) = 81*D0 + 81*D1*v := by ring
    _ = (8*(x + y*z0) + 2) + 8*(y*2^256)*v := by rw [hD0, hD1]
    _ = 8*(x + y*(z0 + 2^256*v)) + 2 := by ring

theorem size_bound {b w z r t k : ℕ} (hbw : b < w) (hw : w < 2^367) (hz : z < 2^r)
    (ht : t < 2^(k-r-370)) (hkr : r + 370 ≤ k) : b + w*(z + 2^r*t) < 2^(k-3) := by
  have e1 : (2:ℕ)^(k-370) = 2^r*2^(k-r-370) := by
    rw [← pow_add, show r + (k - r - 370) = k - 370 by omega]
  have e2 : (2:ℕ)^(k-3) = 2^367*2^(k-370) := by
    rw [← pow_add, show 367 + (k - 370) = k - 3 by omega]
  have hj : z + 2^r*t + 1 ≤ 2^(k-370) := by
    rw [e1]
    calc z + 2^r*t + 1 = (z + 1) + 2^r*t := by ring
      _ ≤ 2^r + 2^r*t := Nat.add_le_add_right (Nat.succ_le_of_lt hz) _
      _ = 2^r*(t + 1) := by ring
      _ ≤ 2^r*2^(k-r-370) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht)
  rw [e2]
  calc b + w*(z + 2^r*t) < w + w*(z + 2^r*t) := Nat.add_lt_add_right hbw _
    _ = w*(z + 2^r*t + 1) := by ring
    _ ≤ w*2^(k-370) := Nat.mul_le_mul_left _ hj
    _ < 2^367*2^(k-370) := mul_lt_mul_of_pos_right hw (by positivity)

theorem helper_size {D B k : ℕ} (hlt : D < B) (hB : B < 2^(k-3)) (hk : 3 ≤ k) :
    4*D-1 < 2^(k-1) := by
  have e : (2:ℕ)^(k-1) = 4*2^(k-3) := by
    rw [show k - 1 = 2 + (k-3) by omega, pow_add]; norm_num
  rw [e]
  generalize (2:ℕ)^(k-3) = X at hB ⊢
  omega

/-- Cost transport along a stride divisible by `2^i`. -/
theorem cost_shift {b s i j N S' : ℕ} (hs : 2^i ∣ s) (bi : 196609 * shortcutStep^[i] b ≤ N)
    (bs : 196609 * (3^(shortcutOddCount i b) * (s/2^i)) ≤ S') :
    196609 * shortcutStep^[i] (b + s*j) ≤ N + S'*j := by
  obtain ⟨s', hs'⟩ := hs
  have hdiv : s/2^i = s' := by rw [hs']; exact Nat.mul_div_cancel_left _ (by positivity)
  rw [hdiv] at bs
  rw [hs', mul_assoc, shortcutIterate_add_two_pow_mul]
  calc 196609 * (shortcutStep^[i] b + 3^(shortcutOddCount i b) * (s'*j))
      = 196609 * shortcutStep^[i] b + 196609 * (3^(shortcutOddCount i b) * s') * j := by ring
    _ ≤ N + S'*j := Nat.add_le_add bi (Nat.mul_le_mul_right j bs)

/-! ## Uniform family theorem -/

/-- The generic family statement: under the numerical premises of a base `b` (checked by the
kernel in the instance files), the callback holds at `b + w·(z + 2^r·t)` for every `r ≥ 700`,
every solution `z < 2^r` of `2^r ∣ x + y·z + 1` and every `t < 2^(log₂(3^r) - r - 370)`. -/
theorem family {b x z0 D0 D1 w y c i : ℕ}
    (hb : 0 < b) (hbw : b < w) (hw367 : w < 2^367)
    (hw9 : 9*w = 2^316*c) (hy : 3^199*c = y)
    (h316 : shortcutStep^[316] (9*b-1) = x) (o316 : shortcutOddCount 316 (9*b-1) = 199)
    (cop : Nat.Coprime (2^256) y) (hz0 : z0 < 2^256) (hsol0 : 2^256 ∣ x + y*z0 + 1)
    (hD0 : 81*D0 = 8*(x + y*z0) + 2) (hD1 : 81*D1 = 8*(y*2^256))
    (m0 : D0 % 144 = 10) (m1 : 144 ∣ D1) (l0 : 154 ≤ D0)
    (lt0 : D0 < b + w*z0) (lt1 : D1 ≤ w*2^256)
    (iw : 2^i ∣ w) (bi : 196609 * shortcutStep^[i] b ≤ b)
    (bs : 196609 * (3^(shortcutOddCount i b) * (w/2^i)) ≤ w)
    (d79 : 2^79 ∣ D1) (di : 196609 * shortcutStep^[79] D0 ≤ b + w*z0)
    (ds : 196609 * (3^(shortcutOddCount 79 D0) * (D1/2^79)) ≤ w*2^256)
    {r z t : ℕ} (hr : 700 ≤ r) (hz : z < 2^r) (hsol : 2^r ∣ x + y*z + 1)
    (ht : t < 2^(Nat.log 2 (3^r) - r - 370)) :
    OriginalWalletGraph.Callback (b + w*(z + 2^r*t)) := by
  obtain ⟨hk, hkr⟩ := log_facts hr
  have h256 : 256 ≤ r := le_trans (by norm_num) hr
  have hzmod : z % 2^256 = z0 :=
    cancel_mod cop ((pow_dvd_pow 2 h256).trans hsol) hsol0 hz0
  obtain ⟨q, hq⟩ := hsol
  obtain ⟨v, hv⟩ : ∃ v, z + 2^r*t = z0 + 2^256*v := ⟨_, split256 hzmod h256⟩
  have hA := odd_run (t := t) hq
  have h316B := upper316 (j := z + 2^r*t) hb hw9 hy h316 o316
  have hD := helper_eq (v := v) hD0 hD1
  rw [← hv] at hD
  have h144 : (D0 + D1*v) % 144 = 10 := by
    obtain ⟨e, he⟩ := m1
    rw [he, mul_assoc, Nat.add_mul_mod_self_left, m0]
  have h154 : 154 ≤ D0 + D1*v := le_trans l0 (Nat.le_add_right _ _)
  have hBv : b + w*(z + 2^r*t) = (b + w*z0) + (w*2^256)*v := by rw [hv]; ring
  have hlt : D0 + D1*v < b + w*(z + 2^r*t) := by
    rw [hBv]
    exact Nat.add_lt_add_of_lt_of_le lt0 (Nat.mul_le_mul_right v lt1)
  have hBsz := size_bound hbw hw367 hz ht hkr
  have hsize := helper_size hlt hBsz (le_trans (by norm_num) (le_trans (Nat.le_add_left 370 r) hkr))
  have bLow := cost_shift (j := z + 2^r*t) iw bi bs
  have dLow := cost_shift (j := v) d79 di ds
  exact callback_of hA h316B hD h144 h154 hlt hk hsize bLow (dLow.trans_eq hBv.symm)

end CollatzConjecture.SparseMeeting317

#print axioms CollatzConjecture.SparseMeeting317.helper_survives
#print axioms CollatzConjecture.SparseMeeting317.callback_of
#print axioms CollatzConjecture.SparseMeeting317.family
