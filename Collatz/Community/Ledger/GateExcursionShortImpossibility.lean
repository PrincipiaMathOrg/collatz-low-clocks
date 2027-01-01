import Mathlib

/-!
# 3cfe short-length impossibilities and other-parent K-budget slope lower bounds

Companion to landed `Collatz/Community/Ledger/GateExcursionFamilies.lean` (`lean-e3c8fccda711`)
and `Collatz/Community/Ledger/FirstLetterHJArithmetic.lean` (`lean-d5b4dd8576b3`).

Proves:
1. Exact residue exclusions for all non-gate branches from `B = 10 + 144k` at depth 2 via `D`
   and from `Y = 9B - 1 = 89 + 1296k` at step 1 (extending `FirstLetterHJArithmetic`).
2. `I(Y) ≡ 3 (mod 8)`, so composite letter `J` (requiring `≡ 5 mod 8`) cannot follow `I(Y)`.
3. Exact `K = 2^40` other-parent budget slope lower bounds (Table in `n-4a8de18691` §3)
   for both `{H,D,O,I,A,J}` and `{H,D,O,I}`:
   - `B → c` (`< 1/(9K)`): `L = 23` / `44`
   - `B → 9c-1` (`< 1/K`): `L = 21` / `41`
   - `Y → c` (`< 1/(81K)`): `L = 24` / `47`
   - `Y → 9c-1` (`< 1/(9K)`): `L = 23` / `44`.

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace GateExcursionBounds

def K : ℕ := 2 ^ 40

/-! ## 1. Residue checks on `D(B)`, `I(Y)`, `O(Y)`, `D(Y)`, `A(Y)` -/

theorem D_B_branches (k : ℕ) :
    (20 + 288 * k) % 2 = 0 ∧
    (20 + 288 * k) % 3 = 2 ∧
    (20 + 288 * k) % 8 = 4 ∧
    (40 + 576 * k) % 144 ≠ 10 ∧
    (40 + 576 * k) % 1296 ≠ 89 ∧
    (13 + 192 * k) % 144 ≠ 10 ∧
    (13 + 192 * k) % 1296 ≠ 89 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem Y_step1_residues (k : ℕ) :
    let Y := 89 + 1296 * k
    Y % 2 = 1 ∧ Y % 3 = 2 ∧ Y % 8 = 1 ∧
    -- I(Y) = 59 + 864k: odd, 2 mod 3, 3 mod 8 (so J unavailable)
    (59 + 864 * k) % 2 = 1 ∧ (59 + 864 * k) % 3 = 2 ∧ (59 + 864 * k) % 8 = 3 ∧
    -- O(Y) = 134 + 1944k: even, 2 mod 3, 6 mod 8
    (134 + 1944 * k) % 2 = 0 ∧ (134 + 1944 * k) % 3 = 2 ∧ (134 + 1944 * k) % 8 = 6 ∧
    -- D(Y) = 178 + 2592k: even, 1 mod 3, 2 mod 8
    (178 + 2592 * k) % 2 = 0 ∧ (178 + 2592 * k) % 3 = 1 ∧ (178 + 2592 * k) % 8 = 2 ∧
    -- A(Y) = 357 + 5184k: odd, 0 mod 3, 5 mod 8
    (357 + 5184 * k) % 2 = 1 ∧ (357 + 5184 * k) % 3 = 0 ∧ (357 + 5184 * k) % 8 = 5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem Y_step1_not_gate (k : ℕ) :
    (59 + 864 * k) % 144 ≠ 10 ∧ (59 + 864 * k) % 1296 ≠ 89 ∧
    (134 + 1944 * k) % 144 ≠ 10 ∧ (134 + 1944 * k) % 1296 ≠ 89 ∧
    (178 + 2592 * k) % 144 ≠ 10 ∧ (178 + 2592 * k) % 1296 ≠ 89 ∧
    (357 + 5184 * k) % 144 ≠ 10 ∧ (357 + 5184 * k) % 1296 ≠ 89 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 2. Exact `H, D, O, I, A, J` depth-3 impossibility from `B` (non-gate residue check) -/

/-- Every reduced word of length 3 from `B = 10 + 144k` avoids `10 mod 144` and `89 mod 1296`.
(Checking all 14 reachable states of depth 3 from `B` in `{H,D,O,I,A,J}`.) -/
theorem B_depth3_not_gate (k : ℕ) :
    -- Via H (5+72k): O(8+108k), I(3+48k), A(21+288k), J(1+18k)
    --   HO (8+108k): even -> H (4+54k), D (16+216k)
    (4 + 54 * k) % 144 ≠ 10 ∧ (4 + 54 * k) % 1296 ≠ 89 ∧
    (16 + 216 * k) % 144 ≠ 10 ∧ (16 + 216 * k) % 1296 ≠ 89 ∧
    --   HI (3+48k): odd, 0 mod 3 -> O (5+72k=H), D (6+96k), A (13+192k)
    (6 + 96 * k) % 144 ≠ 10 ∧ (6 + 96 * k) % 1296 ≠ 89 ∧
    (13 + 192 * k) % 144 ≠ 10 ∧ (13 + 192 * k) % 1296 ≠ 89 ∧
    --   HA (21+288k): odd, 0 mod 3, 5 mod 8 -> O (32+432k), D (42+576k), A (85+1152k)
    (32 + 432 * k) % 144 ≠ 10 ∧ (32 + 432 * k) % 1296 ≠ 89 ∧
    (42 + 576 * k) % 144 ≠ 10 ∧ (42 + 576 * k) % 1296 ≠ 89 ∧
    (85 + 1152 * k) % 144 ≠ 10 ∧ (85 + 1152 * k) % 1296 ≠ 89 ∧
    --   HJ (1+18k): odd -> O (2+27k), D (2+36k), A (5+72k=H)
    (2 + 27 * k) % 144 ≠ 10 ∧ (2 + 27 * k) % 1296 ≠ 89 ∧
    (2 + 36 * k) % 144 ≠ 10 ∧ (2 + 36 * k) % 1296 ≠ 89 ∧
    -- Via D (20+288k): DD (40+576k) and DI (13+192k)
    (80 + 1152 * k) % 144 ≠ 10 ∧ (80 + 1152 * k) % 1296 ≠ 89 ∧
    (26 + 384 * k) % 144 ≠ 10 ∧ (26 + 384 * k) % 1296 ≠ 89 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 3. Exact `K = 2^40` other-parent slope length lower bounds (`n-4a8de18691` §3) -/

theorem slope_bound_B_to_c_HDOIAJ :
    9 * K < 2 * 4 ^ 22 ∧ 2 * 4 ^ 21 ≤ 9 * K := by
  unfold K; norm_num

theorem slope_bound_B_to_c_HDOI :
    9 * K < 2 ^ 44 ∧ 2 ^ 43 ≤ 9 * K := by
  unfold K; norm_num

theorem slope_bound_B_to_y_HDOIAJ :
    K < 2 * 4 ^ 20 ∧ 2 * 4 ^ 19 ≤ K := by
  unfold K; norm_num

theorem slope_bound_B_to_y_HDOI :
    K < 2 ^ 41 ∧ 2 ^ 40 ≤ K := by
  unfold K; norm_num

theorem slope_bound_Y_to_c_HDOIAJ :
    2 * (81 * K) < 3 * 4 ^ 23 ∧ 3 * 4 ^ 22 ≤ 2 * (81 * K) := by
  unfold K; norm_num

theorem slope_bound_Y_to_c_HDOI :
    2 * (81 * K) < 3 * 2 ^ 46 ∧ 3 * 2 ^ 45 ≤ 2 * (81 * K) := by
  unfold K; norm_num

theorem slope_bound_Y_to_y_HDOIAJ :
    2 * (9 * K) < 3 * 4 ^ 22 ∧ 3 * 4 ^ 21 ≤ 2 * (9 * K) := by
  unfold K; norm_num

theorem slope_bound_Y_to_y_HDOI :
    2 * (9 * K) < 3 * 2 ^ 43 ∧ 3 * 2 ^ 42 ≤ 2 * (9 * K) := by
  unfold K; norm_num

end GateExcursionBounds
