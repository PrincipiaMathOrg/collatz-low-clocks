import Collatz.Community.Ledger.TriplingSparseUpperReceiver
import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-! # Paid original Step on the genuine two-arm residual with a doubly logarithmic clock

Part lean-e76e125203be (claim of n-998d6aba2b, @edwinhou). For every `h ≥ 8` there is an
actual sparse row-0 parent `B = 10 + 144 k` (`oorWitness B`) such that

* the upper arm is in the residual of `TriplingForwardEndpointResidual`:
  `¬ forwardTest B (9B-1)` and `¬ wordTest (6B-1)` (so `¬ good k`);
* the lower arm pays at clock 81: `196609 · T^81 B < B`;
* there is `Y > 0` with `196609 Y < B` and `T^D Y = 9B - 1` for some `D ≤ 18 h + 49`;
* `B ≥ 2^(4·3^(h-3))`, so `D ≤ 18 log₃ log₂ B + O(1)`;
* hence `OneFamilyBoundedRank.Step P k` holds for every shortcut-invariant `P`.

Construction: the ternary centre `6B - 1 ≡ 32 (mod 3^h)` kills every one-block inverse word of
`wordTest` (as in `TriplingForwardEndpointResidual.construct`); a large dyadic valuation of
`t = 17 + 243 k` kills the forward test and gives row-0 survival; the `h`-block inverse prefix of
`TriplingSparseUpperReceiver.inverse_prefix` absorbs the ternary centre, and an odd tower of length
`N = 2 (g + 24)` above it is cheap. This differs from the variable signed prefix of n-998d6aba2b
(centre `-2^14`, `d ≤ 3`) only in the constants. -/

namespace CollatzConjecture.TriplingResidualShortReturn

open Function TriplingSparseWitness TriplingSparseObstruction TriplingForwardEndpointResidual
open private noWord_of_congruence from Collatz.Community.Ledger.TriplingForwardEndpointResidual

set_option maxHeartbeats 4000000

private theorem solve_lin (a c M : ℕ) (hM : 0 < M) (cop : a.Coprime M) :
    ∃ r, M ∣ c + a*r := by
  letI : NeZero M := ⟨hM.ne'⟩
  let x : ZMod M := -(c:ZMod M)*(a:ZMod M)⁻¹
  refine ⟨x.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [x]
  rw [mul_left_comm, ZMod.coe_mul_inv_eq_one a cop, mul_one, add_neg_cancel]

private theorem reserve (g : ℕ) : 2^(2*(g+24)) * 2^(g+24) ≤ 3^(2*(g+24)) := by
  have le := Nat.pow_le_pow_left (show 2^3 ≤ (3:ℕ)^2 by decide) (g+24)
  rw [←pow_mul,←pow_mul] at le
  rw [←pow_add]
  calc 2^(2*(g+24)+(g+24)) = 2^(3*(g+24)) := by congr 1; omega
    _ ≤ _ := le

private theorem three_pow_ge (a : ℕ) : 1 + 2*a ≤ 3^a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

private theorem lt_two_pow' (n : ℕ) : n < 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d x : ℕ) :
    P x ↔ P (shortcutStep^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem iter_pos (d x : ℕ) (hx : 0 < x) : 0 < shortcutStep^[d] x := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [iterate_succ_apply', shortcutStep]
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

private theorem last_step (k : ℕ) :
    shortcutStep^[1] (6*(10+144*k)-1) = 9*(10+144*k)-1 := by
  have e := shortcutIterate_add_pow 1 59 (432*k)
  rw [show 6*(10+144*k)-1 = 59+2^1*(432*k) by omega, e,
    show shortcutStep^[1] 59 = 89 by decide, show shortcutSlope 1 59 = 3 by decide]
  omega

private theorem row_zero (k : ℕ) (hk : 1 ≤ k)
    (surv : ∀ j ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[j] (39+576*k)) :
    oorWitness (10+144*k) := by
  refine ⟨k-1, by omega, ?_, ?_⟩
  · have e := shortcutIterate_add_pow 2 39 (144*k)
    rw [show 615+576*(k-1) = 39+2^2*(144*k) by omega, e,
      show shortcutStep^[2] 39 = 89 by decide, show shortcutSlope 2 39 = 9 by decide]; omega
  · rwa [show 615+576*(k-1) = 39+576*k by omega]

private theorem cheap_tower (g N z s w' B : ℕ) (hN : N = 2*(g+24)) (wp' : 0 < w')
    (pre : shortcutStep^[g] (z+2^g*s) = 6*B-1) (hw' : z+1+2^g*s = 3^N*w') (hB : 0 < B) :
    196609*(2^N*w'-1) < B := by
  have hb := half_bound g (z+2^g*s)
  rw [pre] at hb
  have res := Nat.mul_le_mul_right w' (reserve g)
  rw [← hN] at res
  have e : 2^N*2^(g+24)*w' = 2^g*(2^24*(2^N*w')) := by rw [pow_add]; ring
  rw [e] at res
  have g1 : 1 ≤ 2^g := Nat.one_le_two_pow
  have up : 2^g*(6*B-1) + 1 ≤ 2^g*(6*B) := by
    calc 2^g*(6*B-1) + 1 ≤ 2^g*(6*B-1) + 2^g := by omega
      _ = 2^g*(6*B-1+1) := by ring
      _ = 2^g*(6*B) := by congr 1; omega
  have r2 : 2^g*(2^24*(2^N*w')) ≤ 2^g*(6*B) := by omega
  have r3 := Nat.le_of_mul_le_mul_left r2 (by positivity)
  omega

private theorem step_of (k Y D : ℕ)
    (lower : 196609*shortcutStep^[81] (10+144*k) < 10+144*k)
    (Ypos : 0 < Y) (price : 196609*Y < 10+144*k)
    (meet : shortcutStep^[D] Y = 9*(10+144*k)-1) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OneFamilyBoundedRank.Step P k := by
  intro P hp
  unfold OneFamilyBoundedRank.Step
  intro _ low
  unfold TriplingProfile214.Q
  have lb : P (10+144*k) ↔ P 1 :=
    (iter_label hp 81 _).trans (low _ (iter_pos _ _ (by omega)) lower.le)
  have ub : P (9*(10+144*k)-1) ↔ P 1 := by
    have e := iter_label hp D Y
    rw [meet] at e
    exact e.symm.trans (low _ Ypos price.le)
  exact lb.trans ub.symm

/-- A large dyadic valuation of `t = 17 + 243 k` defeats the whole binary-length forward test
of the upper arm `9B - 1`. -/
theorem no_forward (M K w k : ℕ) (wp : 0 < w) (hτ : 2^M*w = 17+243*k)
    (hB : 10+144*k < 2^(M+2*K)) (grow : 2^(2*K)*2^M ≤ 3^M) :
    ¬ forwardTest (10+144*k) (9*(10+144*k)-1) := by
  rintro ⟨i, hi, pos, cost⟩
  have hlog : (10+144*k).log2 < M+2*K := (Nat.log2_lt (by omega)).2 hB
  have e4 : 2^(M+2)*w = 4*(17+243*k) := by rw [pow_add, ← hτ]; ring
  have U2 : shortcutStep^[2] (9*(10+144*k)-1) = 2^(M+2)*w-1 := by
    have e := shortcutIterate_add_pow 2 89 (324*k)
    rw [show 9*(10+144*k)-1 = 89+2^2*(324*k) by omega, e,
      show shortcutStep^[2] 89 = 67 by decide, show shortcutSlope 2 89 = 3 by decide, e4]
    omega
  by_cases small : i ≤ 2
  · have hb := half_bound i (9*(10+144*k)-1)
    have p4 : 2^i ≤ 2^2 := Nat.pow_le_pow_right (by decide) small
    have := hb.trans (Nat.mul_le_mul_right (shortcutStep^[i] (9*(10+144*k)-1)) p4)
    omega
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i-2, by omega⟩
  rw [iterate_add_apply, U2] at pos cost
  by_cases mid : a ≤ M+2
  · rw [tower_prefix a (M+2) w mid wp] at cost
    have cmp := Nat.mul_le_mul_right (2^(M+2-a)*w) (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) a)
    rw [←mul_assoc, ←pow_add, show a+(M+2-a) = M+2 by omega] at cmp
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = d + (M+2) := ⟨a-(M+2), by omega⟩
    rw [iterate_add_apply, tower (M+2) w wp] at cost
    have hb := half_bound d (3^(M+2)*w-1)
    have pd : 2^d ≤ 2^(2*K) := Nat.pow_le_pow_right (by decide) (by omega)
    have Bl : 10+144*k < 2^M*w := by omega
    have c1 : 2^d*(10+144*k) ≤ 2^(2*K)*(2^M*w) := Nat.mul_le_mul pd Bl.le
    have c2 : 2^(2*K)*(2^M*w) ≤ 3^M*w := by rw [←mul_assoc]; exact Nat.mul_le_mul_right w grow
    have c3 : 196609*(3^(M+2)*w-1) ≤ 2^d*(10+144*k) := by
      calc 196609*(3^(M+2)*w-1)
          ≤ 196609*(2^d*shortcutStep^[d] (3^(M+2)*w-1)) := Nat.mul_le_mul_left _ hb
        _ = 2^d*(196609*shortcutStep^[d] (3^(M+2)*w-1)) := by ring
        _ ≤ 2^d*(10+144*k) := Nat.mul_le_mul_left _ cost
    have e9 : 3^(M+2)*w = 9*(3^M*w) := by rw [pow_add]; ring
    have pos3 : 0 < 3^M*w := by positivity
    omega

/-- **Doubly logarithmic paid return on the two-arm residual.** -/
theorem residual_short_return (h : ℕ) (hh : 8 ≤ h) :
    ∃ k Y D : ℕ,
      h < k ∧ 2^(4*3^(h-3)) ≤ 10+144*k ∧ oorWitness (10+144*k) ∧
      ¬ forwardTest (10+144*k) (9*(10+144*k)-1) ∧ ¬ wordTest (6*(10+144*k)-1) ∧
      196609*shortcutStep^[81] (10+144*k) < 10+144*k ∧
      0 < Y ∧ 196609*Y < 10+144*k ∧ D ≤ 18*h+49 ∧
      shortcutStep^[D] Y = 9*(10+144*k)-1 ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OneFamilyBoundedRank.Step P k := by
  obtain ⟨g, z, cap, zp, F⟩ := TriplingSparseUpperReceiver.inverse_prefix h 32 (by decide) (by decide)
  obtain ⟨N, hN⟩ : ∃ N, N = 2*(g+24) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 3^(h-3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 4*H+100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = h+N+2 := ⟨_, rfl⟩
  -- arithmetic in h
  have P3 := three_pow_ge (h-8)
  have e3 : 3^(h-3) = 243*3^(h-8) := by rw [show h-3 = (h-8)+5 by omega, pow_add]; ring
  have e1 : 3^(h-1) = 2187*3^(h-8) := by rw [show h-1 = (h-8)+7 by omega, pow_add]; ring
  have KH : K ≤ H := by omega
  have room : M+2*K+7 ≤ 3^(h-1) := by omega
  -- the two congruences and the Chinese remainder theorem
  obtain ⟨s0, hs0⟩ := solve_lin (2^g) (z+1) (3^N) (by positivity) (Nat.Coprime.pow _ _ (by decide))
  obtain ⟨s1, hs1⟩ := solve_lin (3^(h+2)) 301 (2^(M+5)) (by positivity) (Nat.Coprime.pow _ _ (by decide))
  have cop : Nat.Coprime (3^N) (2^(M+5)) := Nat.Coprime.pow _ _ (by decide)
  obtain ⟨s, ⟨hsA, hsB⟩, slt⟩ : ∃ s, (s ≡ s0 [MOD 3^N] ∧ s ≡ s1 [MOD 2^(M+5)]) ∧
      s < 3^N*2^(M+5) :=
    ⟨_, (Nat.chineseRemainder cop s0 s1).property,
      Nat.chineseRemainder_lt_mul cop s0 s1 (by positivity) (by positivity)⟩
  have d3 : 3^N ∣ z+1+2^g*s := by
    have h1 : z+1+2^g*s ≡ z+1+2^g*s0 [MOD 3^N] := (hsA.mul_left (2^g)).add_left (z+1)
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hs0))
  have d2 : 2^(M+5) ∣ 301+3^(h+2)*s := by
    have h1 : 301+3^(h+2)*s ≡ 301+3^(h+2)*s1 [MOD 2^(M+5)] := (hsB.mul_left (3^(h+2))).add_left 301
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hs1))
  obtain ⟨w, hw⟩ := d2
  obtain ⟨w', hw'⟩ := d3
  have wp : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, mul_zero] at hw; omega
    · exact h0
  have wp' : 0 < w' := by
    rcases Nat.eq_zero_or_pos w' with h0 | h0
    · rw [h0, mul_zero] at hw'; omega
    · exact h0
  have wle : w ≤ 3^K := by
    have big : 301 ≤ 2^(M+5) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 9 ≤ M+5 by omega))
    have up : 3^(h+2)*s < 3^(h+2)*(3^N*2^(M+5)) := Nat.mul_lt_mul_of_pos_left slt (by positivity)
    have eK : 3^(h+2)*(3^N*2^(M+5)) = 2^(M+5)*3^K := by
      rw [hK, show h+N+2 = (h+2)+N by omega, pow_add]; ring
    have lt : 2^(M+5)*w < 2^(M+5)*(3^K+1) := by rw [mul_add, mul_one]; omega
    have := Nat.lt_of_mul_lt_mul_left lt
    omega
  -- the parent
  have e32 : 2^(M+5)*w = 32*(2^M*w) := by rw [pow_add]; ring
  have e243 : 3^(h+2)*s = 243*(3^(h-3)*s) := by rw [show h+2 = (h-3)+5 by omega, pow_add]; ring
  have e9 : 3^(h+2)*s = 9*(3^h*s) := by rw [pow_add]; ring
  obtain ⟨k, hk⟩ : ∃ k, 2^M*w = 17+243*k := ⟨(2^M*w-17)/243, by omega⟩
  have hZ : 6*(10+144*k)-1 = 32+3^h*s := by omega
  have tbig : 2^M ≤ 2^M*w := Nat.le_mul_of_pos_right _ wp
  have eM : 2^(4*H)*32 ≤ 2^M := by
    rw [hM, pow_add]; exact Nat.mul_le_mul_left _ (by norm_num)
  have lt4H := lt_two_pow' (4*H)
  have Bbig : 2^(4*3^(h-3)) ≤ 10+144*k := by rw [← hH]; omega
  have hkgt : h < k := by omega
  -- dyadic and ternary size bounds
  have a1 : 3^K < 4^K := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have a2 : (4:ℕ)^K = 2^(2*K) := by rw [pow_mul]; norm_num
  have a3 : 2^M*w ≤ 2^M*3^K := Nat.mul_le_mul_left _ wle
  have a4 : 2^M*3^K < 2^M*2^(2*K) := Nat.mul_lt_mul_of_pos_left (a2 ▸ a1) (by positivity)
  have a5 : 2^(M+2*K) = 2^M*2^(2*K) := by rw [pow_add]
  have a6 : 2^(M+2+2*K) = 4*(2^M*2^(2*K)) := by rw [pow_add, pow_add]; ring
  -- row-0 membership
  have div : 2^(4*H+100) ∣ 17+243*k := ⟨w, by rw [← hk, hM]⟩
  have ub : 17+243*k < 2*2^(4*H+100)*3^(H+5) := by
    have w2 : w < 2*3^(H+5) := by
      have : 3^K ≤ 3^(H+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [← hk, ← hM]
    calc 2^M*w < 2^M*(2*3^(H+5)) := Nat.mul_lt_mul_of_pos_left w2 (by positivity)
      _ = 2*2^M*3^(H+5) := by ring
  have surv : ∀ j ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[j] (39+576*k) :=
    survives H k _ rfl div ub
  have member : oorWitness (10+144*k) := row_zero k (by omega) surv
  -- residual: forward and one-block word tests both fail on the upper arm
  have grow : 2^(2*K)*2^M ≤ 3^M := by
    rw [hM]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))) (growth H)
  have nf := no_forward M K w k wp hk (by omega) grow
  have nw : ¬ wordTest (6*(10+144*k)-1) := by
    apply noWord_of_congruence hh
    · rw [hZ]
      have h0 : 3^h*s ≡ 0 [MOD 3^h] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using h0.add_left 32
    · have lt1 : 6*(10+144*k)-1+1 < 2^(M+2+2*K) := by omega
      have := (Nat.log2_lt (by omega)).2 lt1
      omega
  -- lower arm pays at clock 81
  have div77 : 2^77 ∣ 17+243*k := dvd_trans (pow_dvd_pow 2 (by omega : 77 ≤ 4*H+100)) div
  have lower := (TriplingSparseLowerLabel.first_label (10+144*k) (17+243*k) (by omega) div77).1
  -- upper arm: inverse prefix of depth h, then an odd tower of length N
  have towerY : shortcutStep^[N] (2^N*w'-1) = z+2^g*s := by
    rw [tower N w' wp']; omega
  have pre : shortcutStep^[g] (z+2^g*s) = 6*(10+144*k)-1 := by rw [F s]; omega
  have meet : shortcutStep^[1+(g+N)] (2^N*w'-1) = 9*(10+144*k)-1 := by
    rw [iterate_add_apply, iterate_add_apply, towerY, pre, last_step]
  have twoN : 2 ≤ 2^N*w' :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ N by omega) : 2^1 ≤ 2^N)
      (Nat.le_mul_of_pos_right _ wp')
  have Ypos : 0 < 2^N*w'-1 := by clear * - twoN; omega
  have price := cheap_tower g N z s w' (10+144*k) hN wp' pre hw' (by omega)
  have hD : 1+(g+N) ≤ 18*h+49 := by clear * - cap hN; omega
  exact ⟨k, 2^N*w'-1, 1+(g+N), hkgt, Bbig, member, nf, nw, lower, Ypos, price, hD, meet,
    step_of k _ _ lower Ypos price meet⟩

#print axioms no_forward
#print axioms residual_short_return

end CollatzConjecture.TriplingResidualShortReturn
