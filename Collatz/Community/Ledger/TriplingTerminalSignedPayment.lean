import Collatz.Community.Ledger.CrestMergeActive

namespace CollatzConjecture


/-!
# Direct terminal clock-three payments at the original parent

Part `lean-bbba5a1a8d45`, asked for by @JulianJuan from the part
"Remove the terminal one of four remaining clock-three comparisons"
(Findings `n-619c84c478`).

## Setting

The original parent of the clock-three branch at physical depth `57 ≤ r` is
`27*B + 7 = 8*(2^r*u)`, and the terminal crest leg asks for `P (3^j*u - 1)`.
On the light subfamily `u ≡ -1 mod 2^H` the forward orbit of `3^j*u - 1` is the lift of
an exact SIGNED trace that starts at `p₀ = -3^j - 1`: after `q ≤ H` steps, `O` of them
odd, it sits at `p_q + 3^(j+O)*(u+1)/2^q`.

The signed point `p_q` is carried here as the pair `(c, K)` with
`c = T^[q] (3^j*(2^q-1) - 1)` the natural-number value of the trace at `u = 2^q - 1`,
`c + K = 3^(j+O)` and `0 < K`; the last condition says exactly `p_q = -K < 0`. The step
count and the odd count enter as the two decidable hypotheses `he` and `hs`, so no
`q`-fold induction is needed: `signed_lift` is the ledger's affine prefix identity
`shortcutIterate_add_pow` applied at the `m = 1` base point, exactly as
`CrestMergeActive` does for the merge direction.

`terminal_payment` then pays the leg outright. Under `76*27*3^(j+O) < 8*2^(r+q)` the
lifted endpoint costs strictly less than `B` at receiver fee 38, so the original `Below`
hypothesis already proves `P` there.

## What is and is not claimed

The interval and original `Below` hypotheses are kept as the named premise
`interval38 : ∀ y, 0 < y → 38*y < B → P y`. The CRT light and rank conditions that
would derive it from `TriplingAgreementBelowWith` are NOT proved; the price premise is
left explicit, as the task allows. The unrestricted terminal comparison remains a
separate callback, and this result closes no `(g;d,D)` profile row.

Numerics behind the rows (independent Python replay of `n-619c84c478`): all 173 even `j`
in `[56,400]` reach `{-1,-5,-17}` under the deterministic signed trace, with
`q ∈ [355,2974]` and `O ∈ [168,1505]`, and the price holds for `r = j` and `r = j+1` on
every one of the 346 pairs (tightest ratio about `1.6e-14`, so the bound is far from
tight). Taking instead the first affordable prefix, which this statement also supports
because only `p_q < 0` is required, all 346 pairs are affordable with `q ∈ [161,1440]`.
Only the rows instantiated below are kernel-checked; the rest of the table is the Python
replay, because `q` up to 2974 across 173 rows does not fit the build server's limit.
-/

namespace TriplingTerminalSignedPayment

open Function

/-- **The signed-trace lift.** The `q`-step forward image of `3^j*u - 1`, for
`u + 1 = 2^q*(v+1)`, is `p_q + 3^(j+O)*(u+1)/2^q`, written here without subtraction as
`T^[q](3^j*u - 1) + K = 3^(j+O)*(v+1)`. -/
theorem signed_lift {j q O v c K : ℕ} (hq : 1 ≤ q)
    (he : shortcutStep^[q] (3^j*(2^q-1)-1) = c)
    (hs : shortcutSlope q (3^j*(2^q-1)-1) = 3^O)
    (hneg : c + K = 3^(j+O)) :
    shortcutStep^[q] (3^j*(2^q*(v+1)-1)-1) + K = 3^(j+O)*(v+1) := by
  rw [CrestMergeActive.crest_shape j q v hq, shortcutIterate_add_pow, he, hs]
  have e2 : 3^O*(3^j*v) = 3^(j+O)*v := by rw [pow_add]; ring
  have e3 : 3^(j+O)*(v+1) = 3^(j+O)*v + 3^(j+O) := by ring
  rw [e2, e3]
  omega

/-- **The direct terminal payment.** `27*B + 7 = 8*(2^r*u)` is the original parent of the
clock-three branch at physical depth `57 ≤ r`; `u + 1 = 2^H*w` is the light dyadic
condition `u ≡ -1 mod 2^H`; `interval38` is the original `Below` hypothesis at receiver
fee 38, kept as an explicit premise; `(he, hs, hneg, hc, hK)` is the certified signed
trace of `p₀ = -3^j - 1` through `q` steps with `O` odd steps and `p_q = -K < 0`; and
`price` is the stated cost bound. Then the terminal crest value `3^j*u - 1` is paid. -/
theorem terminal_payment {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j q O H w c K r u B : ℕ}
    (deep : 57 ≤ r) (hq : 2 ≤ q) (hqH : q ≤ H) (hw : 1 ≤ w)
    (dyadic : u + 1 = 2^H*w)
    (parent : 27*B + 7 = 8*(2^r*u))
    (interval38 : ∀ y, 0 < y → 38*y < B → P y)
    (he : shortcutStep^[q] (3^j*(2^q-1)-1) = c)
    (hs : shortcutSlope q (3^j*(2^q-1)-1) = 3^O)
    (hneg : c + K = 3^(j+O)) (hc : 0 < c) (hK : 0 < K)
    (price : 76*27*3^(j+O) < 8*2^(r+q)) :
    P (3^j*u-1) := by
  -- sizes of the powers that the price argument needs
  have hQ : 4 ≤ 2^q := by
    calc (4:ℕ) = 2^2 := by norm_num
      _ ≤ 2^q := Nat.pow_le_pow_right (by norm_num) hq
  have hR : 2 ≤ 2^r := by
    calc (2:ℕ) = 2^1 := by norm_num
      _ ≤ 2^r := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the dyadic condition `u ≡ -1 mod 2^H` read at depth `q`
  have hWpos : 1 ≤ 2^(H-q)*w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨v, hv⟩ : ∃ v, 2^(H-q)*w = v+1 := ⟨2^(H-q)*w - 1, by omega⟩
  have hpowsplit : (2:ℕ)^H = 2^q * 2^(H-q) := by
    rw [← pow_add]; congr 1; omega
  have hsplit : u + 1 = 2^q*(v+1) := by
    rw [dyadic, hpowsplit, ← hv]; ring
  have hu : u = 2^q*(v+1) - 1 := by omega
  -- the lifted endpoint
  obtain ⟨E, hEdef⟩ : ∃ E, shortcutStep^[q] (3^j*(2^q*(v+1)-1)-1) = E := ⟨_, rfl⟩
  have hEK : E + K = 3^(j+O)*(v+1) := by
    rw [← hEdef]; exact signed_lift (by omega) he hs hneg
  have h3 : 1 ≤ 3^(j+O) := Nat.one_le_pow _ _ (by norm_num)
  have hEpos : 0 < E := by
    have h1 : 3^(j+O) ≤ 3^(j+O)*(v+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the endpoint costs strictly less than `B` at fee 38
  have hprice : 38*E < B := by
    have hEm : E ≤ 3^(j+O)*(v+1) := by omega
    have hpv : 2052*(3^(j+O)*(v+1)) < 8*(2^(r+q)*(v+1)) := by
      have h1 : 2052*(3^(j+O)*(v+1)) = (76*27*3^(j+O))*(v+1) := by ring
      have h2 : 8*(2^(r+q)*(v+1)) = (8*2^(r+q))*(v+1) := by ring
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right price (by omega)
    have hcollapse : (2:ℕ)^(r+q)*(v+1) = 2^r*(2^q*(v+1)) := by rw [pow_add]; ring
    have hYV : 4*(2^r) ≤ 2^(r+q)*(v+1) := by
      rw [hcollapse]
      have h2 : 4 ≤ 2^q*(v+1) := le_trans hQ (Nat.le_mul_of_pos_right _ (by omega))
      calc 4*(2^r) = 2^r*4 := by ring
        _ ≤ 2^r*(2^q*(v+1)) := Nat.mul_le_mul_left _ h2
    have hparent27 : 27*B + 7 + 8*(2^r) = 8*(2^(r+q)*(v+1)) := by
      rw [hcollapse, ← hsplit]
      have h2 : (2:ℕ)^r*(u+1) = 2^r*u + 2^r := by ring
      rw [h2]
      omega
    have hfin : 27*(38*E) < 27*B := by omega
    exact Nat.lt_of_mul_lt_mul_left hfin
  -- pay it, then walk back along the orbit
  have hPE : P (shortcutStep^[q] (3^j*(2^q*(v+1)-1)-1)) := by
    rw [hEdef]; exact interval38 E hEpos hprice
  rw [hu]
  exact (CrestMergeActive.iterate_label hp q _).mpr hPE

/-! ### Kernel-checked rows of the trace table

`j = 56`: the signed trace of `p₀ = -3^56 - 1` reaches `-1` after `q = 355` steps with
`O = 168` odd steps, so `K = 1` and `c = 3^224 - 1`.

`j = 58`: it reaches `-17` after `q = 446` steps with `O = 226` odd steps, so `K = 17`
and `c = 3^284 - 17`. The two rows exhibit two of the three negative cycles.
-/

set_option maxRecDepth 20000 in
/-- The `j = 56` row: 355 steps, endpoint `-1`. -/
theorem row_56_value : shortcutStep^[355] (3^56*(2^355-1)-1) = 3^224 - 1 := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- The `j = 56` slope: 168 odd steps among the first 355. -/
theorem row_56_slope : shortcutSlope 355 (3^56*(2^355-1)-1) = 3^168 := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- The `j = 58` row: 446 steps, endpoint `-17`. -/
theorem row_58_value : shortcutStep^[446] (3^58*(2^446-1)-1) = 3^284 - 17 := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- The `j = 58` slope: 226 odd steps among the first 446. -/
theorem row_58_slope : shortcutSlope 446 (3^58*(2^446-1)-1) = 3^226 := by
  decide +kernel

set_option exponentiation.threshold 3000 in
private theorem price_56 : 76*27*3^(56+168) < 8*2^(57+355) := by norm_num

set_option exponentiation.threshold 3000 in
private theorem price_58 : 76*27*3^(58+226) < 8*2^(59+446) := by norm_num

private theorem pos_56 : (0:ℕ) < 3^224 - 1 ∧ (3^224 - 1) + 1 = 3^(56+168) := by
  have h : (9:ℕ) ≤ 3^224 := by
    calc (9:ℕ) = 3^2 := by norm_num
      _ ≤ 3^224 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e : (56:ℕ)+168 = 224 := by norm_num
  rw [e]
  omega

private theorem pos_58 : (0:ℕ) < 3^284 - 17 ∧ (3^284 - 17) + 17 = 3^(58+226) := by
  have h : (81:ℕ) ≤ 3^284 := by
    calc (81:ℕ) = 3^4 := by norm_num
      _ ≤ 3^284 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e : (58:ℕ)+226 = 284 := by norm_num
  rw [e]
  omega

/-- Non-vacuity, row `j = 56` at `r = 57`: the terminal crest leg `P (3^56*u - 1)` is paid
for every light `u ≡ -1 mod 2^H` with `355 ≤ H`, at the original parent
`27*B + 7 = 8*(2^57*u)` and receiver fee 38. -/
theorem row_56_payment {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H w u B : ℕ} (hH : 355 ≤ H) (hw : 1 ≤ w)
    (dyadic : u + 1 = 2^H*w)
    (parent : 27*B + 7 = 8*(2^57*u))
    (interval38 : ∀ y, 0 < y → 38*y < B → P y) :
    P (3^56*u-1) :=
  terminal_payment hp (j := 56) (q := 355) (O := 168) (c := 3^224 - 1) (K := 1)
    (le_refl 57) (by norm_num) hH hw dyadic parent interval38 row_56_value row_56_slope
    pos_56.2 pos_56.1 (by norm_num) price_56

/-- Non-vacuity, row `j = 58` at `r = 59`, whose signed trace ends on the 11-cycle at
`-17` rather than at the fixed point `-1`. -/
theorem row_58_payment {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H w u B : ℕ} (hH : 446 ≤ H) (hw : 1 ≤ w)
    (dyadic : u + 1 = 2^H*w)
    (parent : 27*B + 7 = 8*(2^59*u))
    (interval38 : ∀ y, 0 < y → 38*y < B → P y) :
    P (3^58*u-1) :=
  terminal_payment hp (j := 58) (q := 446) (O := 226) (c := 3^284 - 17) (K := 17)
    (by norm_num) (by norm_num) hH hw dyadic parent interval38 row_58_value row_58_slope
    pos_58.2 pos_58.1 (by norm_num) price_58

#print axioms signed_lift
#print axioms terminal_payment
#print axioms row_56_value
#print axioms row_56_slope
#print axioms row_58_value
#print axioms row_58_slope
#print axioms row_56_payment
#print axioms row_58_payment

end TriplingTerminalSignedPayment


end CollatzConjecture
