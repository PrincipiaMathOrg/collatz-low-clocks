import Collatz.Community.Ledger.Row224SingleHelper1551304

/-! # One external helper pays three more row-224 cylinders (part lean-d0fa8fe4f9d3)

Row 224 callers are `B = 244 + 576 k` (in the callback's `288`-indexing, `B = 244 + 288 (2k)`).
Every helper below lies on row 303 with `H ≡ 379 (mod 1152)` and `v₂(3H-1) = 4`. So
`Row224SingleHelper1551304.w_row303` gives `W H = 81 H` at `ThreeHeightSixRank.W`, and
`Row224SingleHelper1551304.w_row224` gives `W B = 57·81·B`. Each helper satisfies `H < 57 B`, so its
gate is a strictly cheaper comparison.

* `k = 17004474658 + 3^22 n` (crossed word): `H = 343176804040699 + 633318697598976 n`
  (`H ≈ 35 B`), with `T^40 H = 9B-1` and `T^40 (9H-1) = B`.
* `k = 92793198394 + 3^23 n`: `H = 624237127802875 + 633318697598976 n` (`H ≈ 11.7 B`), with
  `T^43 H = T^3 B` and `T^44 (9H-1) = T^4 (9B-1)`.
* Original rows 764/824, `k = 7278916688587 + 3^27 t`: this is the sub-cylinder
  `n = 4565521 + 3^14 t` of `Row224SingleHelper1551304.row224_cylinder`.

Each `*_cylinder` theorem is in the exact shape of the row-224 callback of
`ThreeHeightSixRank.residue_agreement_iff_remaining`. -/

namespace CollatzConjecture.Row224OneGateCoarse
open Function TriplingNineStackedThree ThreeSourceNormalForms ThreeOriginalPrices
open Row224SingleHelper1551304 (w_row303 w_row224)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem affine_run (k a s j : ℕ) (hd : 2^k ∣ s) :
    shortcutStep^[k] (a+s*j) = shortcutStep^[k] a + shortcutSlope k a*(s/2^k)*j := by
  obtain ⟨z,hz⟩ := hd
  have he : s/2^k=z := by rw [hz,Nat.mul_comm,Nat.mul_div_cancel]; exact Nat.two_pow_pos k
  rw [he,show a+s*j=a+2^k*(z*j) by rw [hz]; ring,shortcutIterate_add_pow]
  ring

private theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-! ## Cylinder `k ≡ 17004474658 (mod 3^22)`: the crossed word -/

private theorem a_helper_run (n : ℕ) :
    shortcutStep^[40] (343176804040699+633318697598976*n) = 88151196629267+162679413013056*n := by
  rw [affine_run 40 _ _ n (by decide +kernel),
    show shortcutStep^[40] 343176804040699 = 88151196629267 by decide +kernel,
    show shortcutSlope 40 343176804040699 * (633318697598976/2^40) = 162679413013056 by
      decide +kernel]

private theorem a_gate_run (n : ℕ) :
    shortcutStep^[40] (3088591236366290+5699868278390784*n) = 9794577403252+18075490334784*n := by
  rw [affine_run 40 _ _ n (by decide +kernel),
    show shortcutStep^[40] 3088591236366290 = 9794577403252 by decide +kernel,
    show shortcutSlope 40 3088591236366290 * (5699868278390784/2^40) = 18075490334784 by
      decide +kernel]

theorem paid_a {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(17004474658+31381059609*n))) :
    P (244+576*(17004474658+31381059609*n)) ↔ P (9*(244+576*(17004474658+31381059609*n))-1) := by
  have eB : 244+576*(17004474658+31381059609*n) = 9794577403252+18075490334784*n := by ring
  rw [eB] at below ⊢
  have price : ThreeHeightSixRank.W (343176804040699+633318697598976*n) <
      ThreeHeightSixRank.W (9794577403252+18075490334784*n) := by
    rw [w_row303 _ (by omega) (by omega), w_row224 _ (by omega) (by omega) (by omega) (by omega)]
    omega
  have gate := below (343176804040699+633318697598976*n) (by omega) (by omega) price
  rw [show 9*(343176804040699+633318697598976*n)-1 = 3088591236366290+5699868278390784*n by omega]
    at gate
  rw [show 9*(9794577403252+18075490334784*n)-1 = 88151196629267+162679413013056*n by omega]
  have l1 : P (343176804040699+633318697598976*n) ↔ P (88151196629267+162679413013056*n) := by
    rw [← a_helper_run n]; exact transport inv 40 _
  have l2 : P (3088591236366290+5699868278390784*n) ↔ P (9794577403252+18075490334784*n) := by
    rw [← a_gate_run n]; exact transport inv 40 _
  exact l2.symm.trans (gate.symm.trans l1)

theorem cylinder_a {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    let k := 34008949316+62762119218*n
    ¬ 2^8 ∣ 56+72*k ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) := by
  dsimp only
  have e : 244+288*(34008949316+62762119218*n) = 244+576*(17004474658+31381059609*n) := by ring
  refine ⟨by simp only [Nat.reducePow]; omega, ?_⟩
  rw [e]
  exact paid_a inv n

/-! ## Cylinder `k ≡ 92793198394 (mod 3^23)` -/

private theorem b_helper_run (n : ℕ) :
    shortcutStep^[43] (624237127802875+633318697598976*n) = 20043330853196+20334926626632*n := by
  rw [affine_run 43 _ _ n (by decide +kernel),
    show shortcutStep^[43] 624237127802875 = 20043330853196 by decide +kernel,
    show shortcutSlope 43 624237127802875 * (633318697598976/2^43) = 20334926626632 by
      decide +kernel]

private theorem b_caller_run (n : ℕ) :
    shortcutStep^[3] (53448882275188+54226471004352*n) = 20043330853196+20334926626632*n := by
  rw [affine_run 3 _ _ n (by decide +kernel),
    show shortcutStep^[3] 53448882275188 = 20043330853196 by decide +kernel,
    show shortcutSlope 3 53448882275188 * (54226471004352/2^3) = 20334926626632 by decide +kernel]

private theorem b_upper_run (n : ℕ) :
    shortcutStep^[44] (5618134150225874+5699868278390784*n) = 270584966518139+274521509459532*n := by
  rw [affine_run 44 _ _ n (by decide +kernel),
    show shortcutStep^[44] 5618134150225874 = 270584966518139 by decide +kernel,
    show shortcutSlope 44 5618134150225874 * (5699868278390784/2^44) = 274521509459532 by
      decide +kernel]

private theorem b_lower_run (n : ℕ) :
    shortcutStep^[4] (481039940476691+488038239039168*n) = 270584966518139+274521509459532*n := by
  rw [affine_run 4 _ _ n (by decide +kernel),
    show shortcutStep^[4] 481039940476691 = 270584966518139 by decide +kernel,
    show shortcutSlope 4 481039940476691 * (488038239039168/2^4) = 274521509459532 by
      decide +kernel]

theorem paid_b {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244+576*(92793198394+94143178827*n))) :
    P (244+576*(92793198394+94143178827*n)) ↔ P (9*(244+576*(92793198394+94143178827*n))-1) := by
  have eB : 244+576*(92793198394+94143178827*n) = 53448882275188+54226471004352*n := by ring
  rw [eB] at below ⊢
  have price : ThreeHeightSixRank.W (624237127802875+633318697598976*n) <
      ThreeHeightSixRank.W (53448882275188+54226471004352*n) := by
    rw [w_row303 _ (by omega) (by omega), w_row224 _ (by omega) (by omega) (by omega) (by omega)]
    omega
  have gate := below (624237127802875+633318697598976*n) (by omega) (by omega) price
  rw [show 9*(624237127802875+633318697598976*n)-1 = 5618134150225874+5699868278390784*n by omega]
    at gate
  rw [show 9*(53448882275188+54226471004352*n)-1 = 481039940476691+488038239039168*n by omega]
  have l1 : P (624237127802875+633318697598976*n) ↔ P (20043330853196+20334926626632*n) := by
    rw [← b_helper_run n]; exact transport inv 43 _
  have l1' : P (53448882275188+54226471004352*n) ↔ P (20043330853196+20334926626632*n) := by
    rw [← b_caller_run n]; exact transport inv 3 _
  have l2 : P (5618134150225874+5699868278390784*n) ↔ P (270584966518139+274521509459532*n) := by
    rw [← b_upper_run n]; exact transport inv 44 _
  have l3 : P (481039940476691+488038239039168*n) ↔ P (270584966518139+274521509459532*n) := by
    rw [← b_lower_run n]; exact transport inv 4 _
  exact l1'.trans (l1.symm.trans (gate.trans (l2.trans l3.symm)))

theorem cylinder_b {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    let k := 185586396788+188286357654*n
    ¬ 2^8 ∣ 56+72*k ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) := by
  dsimp only
  have e : 244+288*(185586396788+188286357654*n) = 244+576*(92793198394+94143178827*n) := by ring
  refine ⟨by simp only [Nat.reducePow]; omega, ?_⟩
  rw [e]
  exact paid_b inv n

/-! ## Original rows 764/824: `k = 7278916688587 + 3^27 t` -/

theorem cylinder_rows764_824 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    let k := 14557833377174+15251194969974*t
    ¬ 2^8 ∣ 56+72*k ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) := by
  have h := Row224SingleHelper1551304.row224_cylinder inv (4565521+4782969*t)
  dsimp only at h ⊢
  rw [show 14557833377174+15251194969974*t = 3102608+3188646*(4565521+4782969*t) by ring]
  exact h

#print axioms cylinder_a
#print axioms cylinder_b
#print axioms cylinder_rows764_824
end CollatzConjecture.Row224OneGateCoarse
