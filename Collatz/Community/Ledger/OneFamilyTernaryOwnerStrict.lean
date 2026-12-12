import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
import Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
import Collatz.Community.Ledger.OneFamilyTernaryOwnerSupportInclusion

/-!
# Cofinal strict ternary owner support inclusion at original retained witnesses

Proves the sole public theorem `cofinal_strict`:
1. `SStarAvoidTernaryReturns c → SStarAvoidOwnerReturns c` (via `OneFamilyTernaryOwnerSupport.support_inclusion`), and
2. For each `r ∈ {13769, 33452}` and every `L : ℕ`, there exist `j > L` and `t` with
   `m = r + 59049 * j = 8 + 9 * t`, `t % 512 = 141`, `c = 203230772397701402472874 + 229766158998662761414656 * m > L`,
   `SStarAvoidOwnerReturns c`, and `¬ SStarAvoidTernaryReturns c`.

Following the exact cofinal odd-tail construction of `OneFamilyCofinalRetainedSource` and the
explicit arithmetic parameters of `n-159d0ffb04` (`@thomasholloway`):
taking `j = j0 + 512 * z` with `(r, j0) ∈ {(13769, 20), (33452, 361)}`, the original source `N`
and its `row_member` leaf start `X` both stay at or above their starts for 63 and 71 steps
respectively, reaching the common endpoint `U + 3^68 * z`. Choosing `h = h0 + 2 * 3^57 * k`
yields cofinal `z` with `U + 3^68 * z + 1 = 3^10 * 2^h`, whose next `h` shortcut steps are
strictly increasing odd steps covering both full inclusive binary-size horizons (`≤ h + 16`).
This establishes strictness BEFORE `ForwardPaid` on the actual original live/Keep support.
-/

namespace CollatzConjecture.OneFamilyTernaryOwnerStrict

open OneFamilyRetainedSource Function TriplingOneFamilySparseRequests
open private binaryPower binaryPower_spec affine_run odd_run row_member row_term survives
  retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxRecDepth 150000
set_option maxHeartbeats 4000000

private abbrev mod58 : ℕ := 3 ^ 58
private abbrev mod68 : ℕ := 3 ^ 68
private abbrev period : ℕ := 2 * 3 ^ 57

private theorem period_pow : binaryPower mod58 92 period = 1 := by decide +kernel

private theorem exponents_mod58 {h0 tgt : ℕ} (hbits : h0 < 2 ^ 92)
    (hcert : binaryPower mod58 92 h0 = tgt) (k : ℕ) :
    2 ^ (h0 + period * k) ≡ tgt [MOD mod58] := by
  have startCert := binaryPower_spec mod58 92 h0 hbits
  have periodCert := binaryPower_spec mod58 92 period (by decide)
  rw [hcert] at startCert
  rw [period_pow] at periodCert
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using startCert.symm.mul (periodCert.symm.pow k)

private theorem cofinal_tail {U h0 tgt : ℕ} (hbits : h0 < 2 ^ 92)
    (htgt_lt : tgt < mod58) (hU : U + 1 = 3 ^ 10 * tgt)
    (hcert : binaryPower mod58 92 h0 = tgt) (M : ℕ) :
    ∃ z h : ℕ, M ≤ z ∧ U + mod68 * z + 1 = 3 ^ 10 * 2 ^ h := by
  let k := tgt + mod58 * M
  let h := h0 + period * k
  have eq := exponents_mod58 hbits hcert k
  change 2 ^ h % mod58 = tgt % mod58 at eq
  rw [Nat.mod_eq_of_lt htgt_lt] at eq
  have decomp := Nat.mod_add_div (2 ^ h) mod58
  rw [eq] at decomp
  have bound : k ≤ 2 ^ h := by
    apply le_trans (b := h) _ Nat.lt_two_pow_self.le
    dsimp [h, period]
    have hP : 1 ≤ 2 * 3 ^ 57 := by decide
    have : 1 * k ≤ (2 * 3 ^ 57) * k := Nat.mul_le_mul_right k hP
    omega
  refine ⟨2 ^ h / mod58, h, ?_, ?_⟩
  · have hmul : mod58 * M ≤ mod58 * (2 ^ h / mod58) := by
      dsimp [k] at bound
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < mod58)
  · have hmul : 3 ^ 10 * (tgt + mod58 * (2 ^ h / mod58)) = 3 ^ 10 * 2 ^ h :=
      congrArg (3 ^ 10 * ·) decomp
    have hpow : 3 ^ 10 * mod58 = mod68 := by decide
    calc
      U + mod68 * (2 ^ h / mod58) + 1 = (U + 1) + mod68 * (2 ^ h / mod58) := by ring
      _ = 3 ^ 10 * tgt + (3 ^ 10 * mod58) * (2 ^ h / mod58) := by rw [hU, hpow]
      _ = 3 ^ 10 * (tgt + mod58 * (2 ^ h / mod58)) := by ring
      _ = 3 ^ 10 * 2 ^ h := hmul

private def Prefix (k a s : ℕ) : Prop :=
  ∀ i : Fin (k + 1), 2 ^ i.val ∣ s ∧ a ≤ shortcutStep^[i.val] a ∧
    s ≤ shortcutSlope i.val a * (s / 2 ^ i.val)

private instance (k a s : ℕ) : Decidable (Prefix k a s) := by unfold Prefix; infer_instance

private theorem prefix_ge {k a s : ℕ} (good : Prefix k a s) (z i : ℕ) (hi : i ≤ k) :
    a + s * z ≤ shortcutStep^[i] (a + s * z) := by
  obtain ⟨div, base, slope⟩ := good ⟨i, by omega⟩
  rw [affine_run i a s z div]
  exact Nat.add_le_add base (Nat.mul_le_mul_right z slope)

private theorem live_prefix310 {k a s U z h : ℕ} (good : Prefix k a s) (depth : 16 ≤ k)
    (base : shortcutStep^[k] a = U) (slope : shortcutSlope k a * (s / 2 ^ k) = mod68)
    (shape : U + mod68 * z + 1 = 3 ^ 10 * 2 ^ h) :
    ∀ i ≤ Nat.size (a + s * z), a + s * z ≤ shortcutStep^[i] (a + s * z) := by
  let n := a + s * z
  let u := U + mod68 * z
  have at_k : shortcutStep^[k] n = u := by
    rw [show n = a + s * z by rfl, affine_run k a s z (good ⟨k, by omega⟩).1, base, slope]
  have low : n ≤ u := at_k ▸ prefix_ge good z k le_rfl
  have horizon : Nat.size n ≤ h + 16 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have h310 : 3 ^ 10 ≤ 2 ^ 16 := by decide
    have hlt : n < 3 ^ 10 * 2 ^ h := by change u + 1 = 3 ^ 10 * 2 ^ h at shape; omega
    have hle : 3 ^ 10 * 2 ^ h ≤ 2 ^ h * 2 ^ 16 := by
      rw [Nat.mul_comm (2 ^ h) (2 ^ 16)]
      exact Nat.mul_le_mul_right (2 ^ h) h310
    exact lt_of_lt_of_le hlt hle
  intro i hi
  by_cases early : i ≤ k
  · exact prefix_ge good z i early
  set d := i - k
  have hd : d ≤ h := by change i - k ≤ h; change i ≤ Nat.size n at hi; omega
  have clock : i = d + k := by dsimp [d]; omega
  have hp : 2 ^ d * (3 ^ 10 * 2 ^ (h - d)) = 3 ^ 10 * 2 ^ h := by
    have eq : d + (h - d) = h := by omega
    calc
      2 ^ d * (3 ^ 10 * 2 ^ (h - d)) = 3 ^ 10 * (2 ^ d * 2 ^ (h - d)) := by ring
      _ = 3 ^ 10 * 2 ^ (d + (h - d)) := by rw [← pow_add]
      _ = 3 ^ 10 * 2 ^ h := by rw [eq]
  have positive : 0 < 3 ^ 10 * 2 ^ (h - d) := by positivity
  have hu : u = 2 ^ d * (3 ^ 10 * 2 ^ (h - d)) - 1 := by
    rw [hp]; change u + 1 = 3 ^ 10 * 2 ^ h at shape; omega
  change n ≤ shortcutStep^[i] n
  rw [clock, Function.iterate_add_apply, at_k, hu, odd_run d _ positive]
  have ge := Nat.mul_le_mul_right (3 ^ 10 * 2 ^ (h - d)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)
  omega

private theorem not_covered_of_mod512 {m : ℕ} (hm : m % 512 = 253) :
    ¬ SparseOwnerReturns.Covered m := by
  rintro ⟨p, hp, j, rfl⟩
  simp only [SparseOwnerReturns.phases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hm <;> omega

private theorem witness_of_case {r j0 t0 aN aX U h0 tgt : ℕ}
    (hm_t : r + 59049 * j0 = 8 + 9 * t0)
    (ht0_mod : t0 % 512 = 141)
    (hm_512 : (r + 59049 * j0) % 512 = 253)
    (haN : 76211539649138025927327 + 86162309624498535530496 * (r + 59049 * j0) = aN)
    (haX : 27423 + 13824 * (5807921021882184568 + 6566248256706183168 * (r + 59049 * j0)) = aX)
    (hNmod : aN % 2 ^ 60 = 347732480319394463)
    (h2X : 2 * aX ≤ 3 * aN + 1)
    (hPrefN : Prefix 63 aN 2604952689160711180564612251648)
    (hPrefX : Prefix 71 aX 2744312298045852107919920726016)
    (hEndN : shortcutStep^[63] aN = U)
    (hSlopeN : shortcutSlope 63 aN * (2604952689160711180564612251648 / 2 ^ 63) = mod68)
    (hEndX : shortcutStep^[71] aX = U)
    (hSlopeX : shortcutSlope 71 aX * (2744312298045852107919920726016 / 2 ^ 71) = mod68)
    (hbits : h0 < 2 ^ 92) (htgt_lt : tgt < mod58) (hU : U + 1 = 3 ^ 10 * tgt)
    (hcert : binaryPower mod58 92 h0 = tgt)
    (hphase : r % 59049 = 13769 ∨ r % 59049 = 33452)
    (L : ℕ) :
    ∃ j t : ℕ, L < j ∧
      let m := r + 59049 * j
      let c := 203230772397701402472874 + 229766158998662761414656 * m
      m = 8 + 9 * t ∧ t % 512 = 141 ∧ L < c ∧
        OneFamilyOwnerReturnSourceBypass.SStarAvoidOwnerReturns c ∧
        ¬ OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns c := by
  obtain ⟨z, h, hz, shape⟩ := cofinal_tail hbits htgt_lt hU hcert (L + 1)
  let j := j0 + 512 * z
  let t := t0 + 3359232 * z
  let m := r + 59049 * j
  let N := 76211539649138025927327 + 86162309624498535530496 * m
  let e : Leaf := (28347, 3399, 3456)
  let i := 5807921021882184568 + 6566248256706183168 * m
  have hj_gt : L < j := by dsimp [j]; omega
  have hm_eq : m = 8 + 9 * t := by
    dsimp only [m, j, t]
    calc
      r + 59049 * (j0 + 512 * z) = (r + 59049 * j0) + 9 * (3359232 * z) := by ring
      _ = (8 + 9 * t0) + 9 * (3359232 * z) := by rw [hm_t]
      _ = 8 + 9 * (t0 + 3359232 * z) := by ring
  have ht_mod : t % 512 = 141 := by dsimp only [t]; omega
  have hm_mod512 : m % 512 = 253 := by
    have hsplit : m = (r + 59049 * j0) + 512 * (59049 * z) := by dsimp only [m, j]; ring
    rw [hsplit, Nat.add_mul_mod_self_left, hm_512]
  have hN_aff : N = aN + 2604952689160711180564612251648 * z := by
    dsimp only [N, m, j]
    rw [← haN]
    ring
  have hX_aff : start e + stride e * i = aX + 2744312298045852107919920726016 * z := by
    dsimp only [start, stride, e, i, m, j]
    rw [← haX]
    ring
  have hN_live : live N := by
    unfold live
    rw [hN_aff]
    exact survives _ _ _ (live_prefix310 hPrefN (by decide) hEndN hSlopeN shape)
  have hX_live : live (start e + stride e * i) := by
    unfold live
    rw [hX_aff]
    exact survives _ _ _ (live_prefix310 hPrefX (by decide) hEndX hSlopeX shape)
  have hN_keep : Keep N := by
    refine Or.inr (Or.inr ⟨e, row_member, 26031, 13122, row_term, i, ?_, hX_live, ?_⟩)
    · dsimp only [N, i]; ring
    · rw [hX_aff, hN_aff]; omega
  have hN_off : ∀ k : ℕ, N ≠ 1079428281107955455 + 2 ^ 60 * k := by
    intro k hk
    rw [hN_aff] at hk
    have hmod := congrArg (· % 2 ^ 60) hk
    have hdiv : 2604952689160711180564612251648 = 2 ^ 60 * 2259436291848 := by norm_num
    rw [hdiv, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hNmod] at hmod
    norm_num at hmod
  have hN_uncov : ∀ m' : ℕ, SparseOwnerReturns.Covered m' → N ≠ SparseOwnerReturns.source m' := by
    intro m' hcov heq
    unfold SparseOwnerReturns.source at heq
    have hmm' : m = m' := by dsimp only [N] at heq; omega
    subst hmm'
    exact not_covered_of_mod512 hm_mod512 hcov
  have hnot_tern : ¬ OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns
      (203230772397701402472874 + 229766158998662761414656 * m) := by
    apply OneFamilyTernaryOwnerSourceBypass.owner11400_phase_not_requested m
    have hm_mod : m % 59049 = r % 59049 := by
      dsimp only [m]; exact Nat.add_mul_mod_self_left r 59049 j
    rcases hphase with h1 | h2
    · exact Or.inr (Or.inr (Or.inl (hm_mod.trans h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hm_mod.trans h2))))
  let treq := 459415627707477489 + 519400496868360192 * m
  have hsrc : source retainedRequest treq = N := by
    dsimp only [source, retainedRequest, treq, N]; ring
  have hpar : parent retainedRequest treq =
      203230772397701402472874 + 229766158998662761414656 * m := by
    dsimp only [parent, retainedRequest, treq]; ring
  have hc_gt : L < 203230772397701402472874 + 229766158998662761414656 * m := by
    dsimp only [m]; omega
  refine ⟨j, t, hj_gt, hm_eq, ht_mod, hc_gt, ?_, hnot_tern⟩
  refine ⟨retainedRequest, request_member, treq, by decide, hpar, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hsrc]; exact hN_live
  · rw [hsrc]; exact hN_keep
  · rintro ⟨k, hk⟩; exact hN_off k (hsrc.symm.trans hk)
  · rintro ⟨m', hcov, heq⟩; exact hN_uncov m' hcov (hsrc.symm.trans heq)

private theorem case1_prefN :
    Prefix 63 102942409473099649964550492831 2604952689160711180564612251648 := by decide +kernel
private theorem case1_prefX :
    Prefix 71 108449616564253129180761013023 2744312298045852107919920726016 := by decide +kernel
private theorem case1_endN :
    shortcutStep^[63] 102942409473099649964550492831 = 10991065853649381356770509597407 := by
  decide +kernel
private theorem case1_slopeN :
    shortcutSlope 63 102942409473099649964550492831 * (2604952689160711180564612251648 / 2 ^ 63) =
      mod68 := by decide +kernel
private theorem case1_endX :
    shortcutStep^[71] 108449616564253129180761013023 = 10991065853649381356770509597407 := by
  decide +kernel
private theorem case1_slopeX :
    shortcutSlope 71 108449616564253129180761013023 * (2744312298045852107919920726016 / 2 ^ 71) =
      mod68 := by decide +kernel
private theorem case1_pow :
    binaryPower mod58 92 3138450772409882954180812933 = 186134665339792060098740192 := by
  decide +kernel

private theorem case2_prefN :
    Prefix 63 1839577535580240437007625327263 2604952689160711180564612251648 := by decide +kernel
private theorem case2_prefX :
    Prefix 71 1937991148594821201127374830367 2744312298045852107919920726016 := by decide +kernel
private theorem case2_endN :
    shortcutStep^[63] 1839577535580240437007625327263 = 196409992149445055528294360418581 := by
  decide +kernel
private theorem case2_slopeN :
    shortcutSlope 63 1839577535580240437007625327263 * (2604952689160711180564612251648 / 2 ^ 63) =
      mod68 := by decide +kernel
private theorem case2_endX :
    shortcutStep^[71] 1937991148594821201127374830367 = 196409992149445055528294360418581 := by
  decide +kernel
private theorem case2_slopeX :
    shortcutSlope 71 1937991148594821201127374830367 * (2744312298045852107919920726016 / 2 ^ 71) =
      mod68 := by decide +kernel
private theorem case2_pow :
    binaryPower mod58 92 1045060240300440805326766849 = 3326220463503955283379809318 := by
  decide +kernel

theorem cofinal_strict :
    (∀ c : ℕ, OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns c →
      OneFamilyOwnerReturnSourceBypass.SStarAvoidOwnerReturns c) ∧
    ∀ r L : ℕ, (r=13769 ∨ r=33452) → ∃ j t : ℕ, L<j ∧
      let m := r+59049*j
      let c := 203230772397701402472874+229766158998662761414656*m
      m=8+9*t ∧ t%512=141 ∧ L<c ∧
        OneFamilyOwnerReturnSourceBypass.SStarAvoidOwnerReturns c ∧
        ¬OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns c := by
  refine ⟨OneFamilyTernaryOwnerSupport.support_inclusion, fun r L hr => ?_⟩
  rcases hr with rfl | rfl
  · exact witness_of_case (r := 13769) (j0 := 20) (t0 := 132749)
      (aN := 102942409473099649964550492831) (aX := 108449616564253129180761013023)
      (U := 10991065853649381356770509597407) (h0 := 3138450772409882954180812933)
      (tgt := 186134665339792060098740192)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case1_prefN case1_prefX case1_endN case1_slopeN case1_endX case1_slopeX
      (by decide) (by decide) (by decide) case1_pow (Or.inl (by decide)) L
  · exact witness_of_case (r := 33452) (j0 := 361) (t0 := 2372237)
      (aN := 1839577535580240437007625327263) (aX := 1937991148594821201127374830367)
      (U := 196409992149445055528294360418581) (h0 := 1045060240300440805326766849)
      (tgt := 3326220463503955283379809318)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case2_prefN case2_prefX case2_endN case2_slopeN case2_endX case2_slopeX
      (by decide) (by decide) (by decide) case2_pow (Or.inr (by decide)) L

#print axioms cofinal_strict

end CollatzConjecture.OneFamilyTernaryOwnerStrict
