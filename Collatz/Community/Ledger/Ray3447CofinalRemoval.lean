import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! # Cofinal removal in S for the given-parent ray-3447 callback

Part lean-91d39678316d (asked for by @desenyon from lean-06bd682af753). The one-gate
whole-ball certificate of n-9f348acc42 (@mali, gate on request ray 3447) applies to the
ball parents `B(u) = 10 + 144*a`, `a = 102080177 + 3^25*u`, at which request 0
(`⟨615,576,154,144⟩`, source `4*B-1`) is live. This file proves that this domain contains
cofinally many original `TriplingMersenneSupport.S` members:

* `cofinal_survivors`: for every `N` there is `u` with `N < B(u)` and
  `drops (4*B(u)-1) (Nat.size (4*B(u)-1)) (4*B(u)-1) = false`;
* `S_of_survives`: such a `B(u)` is in `S` (request 0, cofactor `a-1`);
* `cofinal_removed`: cofinally many `B ∈ S` lie in `Domain`, i.e. outside the complementary
  residual `fun c => ¬ Domain c` that `OneFamilyResidual.stepOnS_of_residual` leaves.

Construction (six-step suffix, odd `u`-slope): `n = 4*B-1 = 64*(9a)+39` has parity word
`111011`, so `T^6 n = 2187*a + 152 = 223249347251 + 3^32*u`. Choose `2^K ≤ u < 2^(K+1)`
with `2^K ∣ T^6 n + 1` (`3^32` is odd); then the next `K` steps are odd
(`adaptive_odd_shift`), reaching `3^K*m - 1`, and `x ≤ 2*T x` bounds the remaining
`≤ 45` steps of the `Nat.size n ≤ K+51` window, since `3^K ≥ 2^(K+46)` for `K ≥ 100`.

Nothing here is claimed about membership in `Residual4`, nor is the callback
(`OneFamilyResidual.StepOn Domain`) proved here. -/

namespace CollatzConjecture.Ray3447CofinalRemoval
open TriplingOneFamilySparseRequests

/-- The ball cofactor `a(u) = 102080177 + 3^25*u`. -/
def ballA (u : ℕ) : ℕ := 102080177 + 3^25*u
/-- The ball parent `B(u) = 10 + 144*a(u)`. -/
def ballB (u : ℕ) : ℕ := 10 + 144*ballA u

/-- The domain of the given-parent ray-3447 callback: ball parents at which request 0 is live. -/
def Domain (B : ℕ) : Prop :=
  ∃ u, B = ballB u ∧ drops (4*B-1) (Nat.size (4*B-1)) (4*B-1) = false

theorem ballA_eq (u : ℕ) : ballA u = 102080177 + 847288609443*u := by
  unfold ballA; norm_num

theorem T_even (x : ℕ) (h : x % 2 = 0) : shortcutStep x = x/2 := by
  unfold shortcutStep
  have h'' : Even x := Nat.even_iff.mpr h
  simp [h'']

theorem T_odd (x : ℕ) (h : x % 2 = 1) : shortcutStep x = (3*x+1)/2 := by
  unfold shortcutStep
  have h'' : ¬ Even x := by rw [Nat.even_iff]; omega
  simp [h'']

theorem le_two_mul_step (x : ℕ) : x ≤ 2 * shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [T_even x h]; omega
  · rw [T_odd x h]; omega

theorem le_pow_iter : ∀ (k x : ℕ), x ≤ 2^k * shortcutStep^[k] x
  | 0, x => by simp
  | k+1, x => by
      have h1 := le_pow_iter k x
      have h2 := le_two_mul_step (shortcutStep^[k] x)
      rw [Function.iterate_succ_apply', pow_succ]
      calc x ≤ 2^k * shortcutStep^[k] x := h1
        _ ≤ 2^k * (2 * shortcutStep (shortcutStep^[k] x)) := Nat.mul_le_mul_left _ h2
        _ = 2^k * 2 * shortcutStep (shortcutStep^[k] x) := by ring

theorem drops_false_of (n : ℕ) : ∀ (f x : ℕ),
    (∀ i, i ≤ f → n ≤ shortcutStep^[i] x) → drops n f x = false
  | 0, x, h => by
      have := h 0 le_rfl
      simp only [Function.iterate_zero_apply] at this
      simp only [drops, decide_eq_false_iff_not]
      omega
  | f+1, x, h => by
      have h0 := h 0 (Nat.zero_le _)
      simp only [Function.iterate_zero_apply] at h0
      have rest : drops n f (shortcutStep x) = false := drops_false_of n f (shortcutStep x)
        (fun i hi => by
          have := h (i+1) (by omega)
          rwa [Function.iterate_succ_apply] at this)
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, rest⟩

section six
variable (q : ℕ)
theorem s1 : shortcutStep (64*q+39) = 96*q+59 := by rw [T_odd _ (by omega)]; omega
theorem s2 : shortcutStep (96*q+59) = 144*q+89 := by rw [T_odd _ (by omega)]; omega
theorem s3 : shortcutStep (144*q+89) = 216*q+134 := by rw [T_odd _ (by omega)]; omega
theorem s4 : shortcutStep (216*q+134) = 108*q+67 := by rw [T_even _ (by omega)]; omega
theorem s5 : shortcutStep (108*q+67) = 162*q+101 := by rw [T_odd _ (by omega)]; omega
theorem s6 : shortcutStep (162*q+101) = 243*q+152 := by rw [T_odd _ (by omega)]; omega

theorem iter6 : shortcutStep^[6] (64*q+39) = 243*q+152 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (64*q+39)))))) = 243*q+152
  rw [s1, s2, s3, s4, s5, s6]

theorem first6 : ∀ i, i ≤ 6 → 64*q+39 ≤ shortcutStep^[i] (64*q+39) := by
  intro i hi
  interval_cases i
  · simp
  · show 64*q+39 ≤ shortcutStep (64*q+39)
    rw [s1]; omega
  · show 64*q+39 ≤ shortcutStep (shortcutStep (64*q+39))
    rw [s1, s2]; omega
  · show 64*q+39 ≤ shortcutStep (shortcutStep (shortcutStep (64*q+39)))
    rw [s1, s2, s3]; omega
  · show 64*q+39 ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep (64*q+39))))
    rw [s1, s2, s3, s4]; omega
  · show 64*q+39 ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (64*q+39)))))
    rw [s1, s2, s3, s4, s5]; omega
  · rw [iter6]; omega
end six

theorem pow_bound (K : ℕ) (hK : 100 ≤ K) : 2^K * 2^46 ≤ 3^K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
      rw [pow_succ, pow_succ]
      calc 2^k * 2 * 2^46 = 2 * (2^k * 2^46) := by ring
        _ ≤ 3 * 3^k := by omega
        _ = 3^k * 3 := by ring

theorem lt_two_pow' : ∀ N : ℕ, N < 2^N
  | 0 => by norm_num
  | N+1 => by have := lt_two_pow' N; rw [pow_succ]; omega

/-- Request 0 survives at `B(u)` whenever `2^K ∣ T^6(4B-1)+1` with `K ≥ 100` and `u < 2^(K+1)`. -/
theorem survives_of (K u : ℕ) (hK : 100 ≤ K) (hu : u < 2^(K+1))
    (hd : 2^K ∣ 2187*ballA u + 153) :
    drops (4*ballB u-1) (Nat.size (4*ballB u-1)) (4*ballB u-1) = false := by
  obtain ⟨m, hm⟩ := hd
  have hn : 4*ballB u - 1 = 64*(9*ballA u) + 39 := by unfold ballB; omega
  rw [hn]
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; omega
    · exact h
  have six : shortcutStep^[6] (64*(9*ballA u)+39) = 2^K*m - 1 := by
    rw [iter6]; omega
  have nlt : 64*(9*ballA u)+39 + 1 ≤ 2^K*m := by omega
  have sizeb : Nat.size (64*(9*ballA u)+39) ≤ K+51 := by
    apply Nat.size_le.mpr
    have e : 2^(K+51) = 2^(K+1) * 1125899906842624 := by rw [show K+51 = (K+1)+50 by omega, pow_add]; norm_num
    rw [e, ballA_eq]
    have : 1 ≤ 2^(K+1) := Nat.one_le_two_pow
    generalize 2^(K+1) = P at hu this ⊢
    omega
  apply drops_false_of
  intro i hi
  by_cases h6 : i ≤ 6
  · exact first6 _ i h6
  by_cases hK' : i ≤ 6 + K
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 6 := ⟨i-6, by omega⟩
    rw [Function.iterate_add_apply, six]
    have hj : j ≤ K := by omega
    have e : 2^K*m = 2^j*(2^(K-j)*m) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
    rw [e, adaptive_odd_shift j _ (by positivity)]
    have h3 : 2^j*(2^(K-j)*m) ≤ 3^j*(2^(K-j)*m) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
    rw [e] at nlt
    generalize 2^j*(2^(K-j)*m) = W at h3 nlt
    generalize 3^j*(2^(K-j)*m) = Y at h3 ⊢
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, i = d + K + 6 := ⟨i-K-6, by omega⟩
    have hd45 : d ≤ 45 := by omega
    rw [Function.iterate_add_apply, Function.iterate_add_apply, six,
      adaptive_odd_shift K m hm0]
    have h1 := le_pow_iter d (3^K*m-1)
    generalize shortcutStep^[d] (3^K*m-1) = x at h1 ⊢
    have h2 : 2^d * x ≤ 2^45 * x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd45)
    have h4 : 2^46*(2^K*m) ≤ 3^K*m := by
      calc 2^46*(2^K*m) = (2^K*2^46)*m := by ring
        _ ≤ 3^K*m := Nat.mul_le_mul_right _ (pow_bound K hK)
    by_contra hx
    rw [not_le] at hx
    have h5 : 2^45*x < 2^45*(64*(9*ballA u)+39) := Nat.mul_lt_mul_of_pos_left hx (by positivity)
    generalize 3^K*m = Y at h1 h4
    generalize 2^K*m = W at h4 nlt
    generalize 2^d * x = Z at h1 h2
    generalize ballA u = A at h5 nlt
    omega

/-- Odd slope: `u` can be chosen in `[P, 2P)` with `P ∣ 223249347252 + 3^32*u`. -/
theorem exists_u (P : ℕ) (h1 : 1 < P) (cop : Nat.Coprime (3^32) P) :
    ∃ u, P ≤ u ∧ u < 2*P ∧ P ∣ 223249347252 + 3^32*u := by
  have hP : 0 < P := by omega
  have ht : 0 < Nat.totient P := by
    have := @Nat.totient_pos P
    first | exact this.mpr hP | exact this hP
  set w := (3^32)^(Nat.totient P - 1) with hw
  refine ⟨w*((P-1)*223249347252) % P + P, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (w*((P-1)*223249347252)) hP
    omega
  · apply (Nat.modEq_zero_iff_dvd).mp
    have e1 : 3^32*w ≡ 1 [MOD P] := by
      rw [hw, ← pow_succ', Nat.sub_add_cancel ht]
      exact Nat.ModEq.pow_totient cop
    have e2 : w*((P-1)*223249347252) % P + P ≡ w*((P-1)*223249347252) [MOD P] := by
      unfold Nat.ModEq; rw [Nat.add_mod_right, Nat.mod_mod]
    have e3 : 223249347252 + 1*((P-1)*223249347252) = P*223249347252 := by
      obtain ⟨P', rfl⟩ : ∃ P', P = P'+1 := ⟨P-1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    calc 223249347252 + 3^32*(w*((P-1)*223249347252) % P + P)
        ≡ 223249347252 + 3^32*(w*((P-1)*223249347252)) [MOD P] :=
          Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ e2)
      _ = 223249347252 + (3^32*w)*((P-1)*223249347252) := by ring
      _ ≡ 223249347252 + 1*((P-1)*223249347252) [MOD P] :=
          Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ e1)
      _ = P*223249347252 := e3
      _ ≡ 0 [MOD P] := by unfold Nat.ModEq; simp

/-- For every `N` there is a ball parent `B(u) > N` at which request 0 survives. -/
theorem cofinal_survivors (N : ℕ) : ∃ u, N < ballB u ∧
    drops (4*ballB u-1) (Nat.size (4*ballB u-1)) (4*ballB u-1) = false := by
  obtain ⟨u, hu1, hu2, hdvd⟩ := exists_u (2^(N+100)) (Nat.one_lt_two_pow (by omega))
    (Nat.Coprime.pow _ _ (by norm_num))
  refine ⟨u, ?_, survives_of (N+100) u (by omega) (by rw [pow_succ]; omega) ?_⟩
  · have h1 := lt_two_pow' N
    have h2 : 2^N ≤ 2^(N+100) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold ballB; rw [ballA_eq]
    omega
  · have e : 2187*ballA u + 153 = 223249347252 + 3^32*u := by unfold ballA; ring
    rw [e]; exact hdvd

/-- Request 0 of the paper table. -/
def requestZero : RequestRay := ⟨615, 576, 154, 144⟩

theorem request_at_zero : TriplingMersenneSupport.paperRequests[0]? = some requestZero := rfl

/-- A ball parent at which request 0 survives is an original `S` member. -/
theorem S_of_survives (u : ℕ)
    (h : drops (4*ballB u-1) (Nat.size (4*ballB u-1)) (4*ballB u-1) = false) :
    TriplingMersenneSupport.S (ballB u) := by
  have hp : parent requestZero (102080176 + 847288609443*u) = ballB u := by
    show 154 + 144*(102080176 + 847288609443*u) = ballB u
    unfold ballB; rw [ballA_eq]; omega
  have hs : source requestZero (102080176 + 847288609443*u) = 4*ballB u - 1 := by
    show 615 + 576*(102080176 + 847288609443*u) = 4*ballB u - 1
    unfold ballB; rw [ballA_eq]; omega
  unfold TriplingMersenneSupport.S
  rw [← hp]
  apply sparse_of_request (List.mem_of_getElem? request_at_zero) (by decide)
  · rw [hp]; unfold ballB; omega
  · rw [hs]; exact h

/-- Cofinally many original `S` members lie in the ray-3447 callback's domain. -/
theorem cofinal_removed (N : ℕ) : ∃ B, N < B ∧ TriplingMersenneSupport.S B ∧ Domain B := by
  obtain ⟨u, hN, hs⟩ := cofinal_survivors N
  exact ⟨ballB u, hN, S_of_survives u hs, u, rfl, hs⟩

/-- The same, stated against the complementary residual `fun c => ¬ Domain c` of
`OneFamilyResidual.stepOnS_of_residual`: cofinally many `S` members lie outside it. -/
theorem cofinal_outside_complement (N : ℕ) :
    ∃ B, N < B ∧ TriplingMersenneSupport.S B ∧ ¬ (fun c => ¬ Domain c) B := by
  obtain ⟨B, hN, hS, hD⟩ := cofinal_removed N
  exact ⟨B, hN, hS, fun h => h hD⟩

#print axioms cofinal_survivors
#print axioms S_of_survives
#print axioms cofinal_removed
#print axioms cofinal_outside_complement

end CollatzConjecture.Ray3447CofinalRemoval
