import Collatz.Community.Ledger.ExceptionalSafetyObstruction

/-!
# Exceptional `j = 0` certificate: `q = 77`, `m = 266056`, `n = 363`, `i = 206`

Reflective checker for the isolated exceptional safety-`X` gate payment
constructed in `n-1eca2fbf22` (source part `think-4c7db3ad244d`), with the
hypotheses of `ExceptionalSafetyObstruction.exceptional_safety_obstruction`:
`B(k) = 10 + 144k`, `X(k) = 89 + 1296k`, helper `z` with `z + 1 = 3^(q+2) * m`,
`t(v) = 17 + 243v = 2^q * m`, `v < k`, `q ≥ 77`, a forward shortcut path
`shortcutStep^[n] z = X(k)` with `i` odd steps, exceptional
`X(k) * 2^i < 2 * 3^i`, and safe at height `X(k)`.

The witnesses are `q = 77`, `m = 266056`, `n = 363`, `i = 206`,
`v = 165453687172525606844458005`, `k = 104240677406377078441016997824`,
`z = 3^79 * 266056 - 1`.  Every condition is verified by kernel computation
(`decide +kernel` / `norm_num`); no `sorry`, no extra axioms.  This certifies
that an isolated exceptional payment *exists* at these parameters; it does
not exclude it, and it does not discharge StepOnS or either Row314 callback.
-/

namespace CollatzConjecture.ExceptionalJ0Certificate

open SparseBallot (shortcutWord)
open SparseBlockKraftCount (offset)

/-- Helper endpoint `z` with `z + 1 = 3^(77+2) * 266056`. -/
def certZ : ℕ := 3 ^ 79 * 266056 - 1

/-- Gate index `v` with `17 + 243 * v = 2^77 * 266056`. -/
def certV : ℕ := 165453687172525606844458005

/-- Buyer index `k` with `v < k` and endpoint `89 + 1296 * k`. -/
def certK : ℕ := 104240677406377078441016997824

theorem cert_ht : 17 + 243 * certV = 2 ^ 77 * 266056 := by
  norm_num [certV]

theorem cert_hz : certZ + 1 = 3 ^ (77 + 2) * 266056 := by
  have hpos : 0 < 3 ^ 79 * 266056 := by positivity
  dsimp only [certZ]
  omega

theorem cert_v_lt_k : certV < certK := by
  norm_num [certV, certK]

theorem cert_endpoint :
    shortcutStep^[363] certZ = 89 + 1296 * certK := by
  decide +kernel

theorem cert_oddcount : shortcutOddCount 363 certZ = 206 := by
  decide +kernel

theorem cert_exceptional :
    (89 + 1296 * certK) * 2 ^ 206 < 2 * 3 ^ 206 := by
  norm_num [certK]

theorem cert_safety :
    ∀ s < 364, 89 + 1296 * certK ≤ shortcutStep^[s] certZ := by
  decide +kernel

/-- The exceptional bundle conclusions at the certificate parameters,
instantiating `ExceptionalSafetyObstruction.exceptional_safety_obstruction`. -/
theorem cert_bundle :
    2 * offset (shortcutWord 363 certZ) ≤ 206 * 2 ^ 363 ∧
    8 * 2 ^ (206 + 77) < 3 ^ (206 + 1) ∧
    648 * certK * 2 ^ 206 < 3 ^ 206 ∧
    3 ^ 206 < 2 ^ 363 := by
  have hmain := ExceptionalSafetyObstruction.exceptional_safety_obstruction
    (k := certK) (v := certV) (q := 77) (z := certZ) (n := 363) (m := 266056)
    cert_v_lt_k (by norm_num) (by norm_num) cert_ht cert_hz cert_endpoint
    (by rw [cert_oddcount]; exact cert_exceptional)
    (fun s hs => cert_safety s (Nat.lt_succ_of_le hs))
  rw [cert_oddcount] at hmain
  exact ⟨hmain.2.2.2.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.2.1⟩

end CollatzConjecture.ExceptionalJ0Certificate
