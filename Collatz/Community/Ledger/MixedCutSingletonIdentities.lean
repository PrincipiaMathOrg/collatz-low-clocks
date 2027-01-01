import Mathlib

/-!
# Mixed-cut singleton-collision identities and row-#0 drop theorem (n-6038ae4d78)

Formalizes the exact uniform shortcut-step identities audited in `n-6038ae4d78`
(part `think-49cba4dc7d7f`):
1. Uniform shortcut-step merge of row `#0` vs row `#294`:
   `T^[2] m₀ = 9c - 1`, `T^[4] m₂ = T^[7] (9c - 1) = T^[9] m₀ = 1075241 + 839808*t`.
2. Uniform shortcut-step merge of row `#1` vs row `#6`:
   `T^[10] m₁ = T^[9] m₂ = 303446 + 177147*t` (and `m₁ = 2*m₂ + 1`).
3. Exact affine collision identities for row `#13` vs row `#364`:
   `9*c = 64*m₁ + 74` and `27*c = 512*m₂ + 30`.
4. Exact row-#0 (`m₀ = 39 + 576*k`) deterministic drop theorem for all
   `k % 16 ∈ {0, 4, 6, 7, 8, 12}` (strictly below `m₀` by step 8 or 10 for every `t : ℕ`).

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace MixedCutSingletonIdentities

/-- Standard shortcut Collatz map on `ℕ`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; rw [ite_eq_left h]

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; rw [ite_eq_right (by omega)]

theorem iter_succ_apply {n m : ℕ} {k : ℕ} (h : T n = m) :
    T^[k + 1] n = T^[k] m := by
  rw [Function.iterate_succ_apply, h]

/-! ## 1. Row `#0` vs row `#294` uniform merge -/

theorem row0_to_9c1 (t : ℕ) :
    let c := 188794 + 147456 * t
    let m0 := 755175 + 589824 * t
    m0 = 4 * c - 1 ∧ T^[2] m0 = 9 * c - 1 := by
  dsimp only
  refine ⟨by omega, ?_⟩
  rw [iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega))]
  simp only [Function.iterate_zero_apply]
  omega

theorem row294_merges_9c1 (t : ℕ) :
    let c := 188794 + 147456 * t
    let m0 := 755175 + 589824 * t
    let m2 := 637179 + 497664 * t
    T^[4] m2 = 1075241 + 839808 * t ∧
    T^[7] (9 * c - 1) = 1075241 + 839808 * t ∧
    T^[9] m0 = 1075241 + 839808 * t := by
  dsimp only
  have h2 : T^[4] (637179 + 497664 * t) = 1075241 + 839808 * t := by
    rw [iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_odd (by omega))]
    simp only [Function.iterate_zero_apply]
    omega
  have h9 : T^[7] (9 * (188794 + 147456 * t) - 1) = 1075241 + 839808 * t := by
    rw [iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_even (by omega))]
    simp only [Function.iterate_zero_apply]
    omega
  refine ⟨h2, h9, ?_⟩
  have h0 := (row0_to_9c1 t).2
  change T^[2] (755175 + 589824 * t) = 9 * (188794 + 147456 * t) - 1 at h0
  rw [show (9 : ℕ) = 7 + 2 from rfl, Function.iterate_add_apply, h0, h9]

/-! ## 2. Row `#1` vs row `#6` uniform merge -/

theorem row1_vs_row6_merge (t : ℕ) :
    let m1 := 47359 + 27648 * t
    let m2 := 23679 + 13824 * t
    m1 = 2 * m2 + 1 ∧
    T^[10] m1 = 303446 + 177147 * t ∧
    T^[9] m2 = 303446 + 177147 * t := by
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · have p1 : T (47359 + 27648 * t) = 71039 + 41472 * t := by unfold T; split <;> omega
    have p2 : T (71039 + 41472 * t) = 106559 + 62208 * t := by unfold T; split <;> omega
    have p3 : T (106559 + 62208 * t) = 159839 + 93312 * t := by unfold T; split <;> omega
    have p4 : T (159839 + 93312 * t) = 239759 + 139968 * t := by unfold T; split <;> omega
    have p5 : T (239759 + 139968 * t) = 359639 + 209952 * t := by unfold T; split <;> omega
    have p6 : T (359639 + 209952 * t) = 539459 + 314928 * t := by unfold T; split <;> omega
    have p7 : T (539459 + 314928 * t) = 809189 + 472392 * t := by unfold T; split <;> omega
    have p8 : T (809189 + 472392 * t) = 1213784 + 708588 * t := by unfold T; split <;> omega
    have p9 : T (1213784 + 708588 * t) = 606892 + 354294 * t := by unfold T; split <;> omega
    have p10 : T (606892 + 354294 * t) = 303446 + 177147 * t := by unfold T; split <;> omega
    rw [Function.iterate_succ_apply, p1, Function.iterate_succ_apply, p2,
      Function.iterate_succ_apply, p3, Function.iterate_succ_apply, p4,
      Function.iterate_succ_apply, p5, Function.iterate_succ_apply, p6,
      Function.iterate_succ_apply, p7, Function.iterate_succ_apply, p8,
      Function.iterate_succ_apply, p9, Function.iterate_succ_apply, p10,
      Function.iterate_zero_apply]
  · have q1 : T (23679 + 13824 * t) = 35519 + 20736 * t := by unfold T; split <;> omega
    have q2 : T (35519 + 20736 * t) = 53279 + 31104 * t := by unfold T; split <;> omega
    have q3 : T (53279 + 31104 * t) = 79919 + 46656 * t := by unfold T; split <;> omega
    have q4 : T (79919 + 46656 * t) = 119879 + 69984 * t := by unfold T; split <;> omega
    have q5 : T (119879 + 69984 * t) = 179819 + 104976 * t := by unfold T; split <;> omega
    have q6 : T (179819 + 104976 * t) = 269729 + 157464 * t := by unfold T; split <;> omega
    have q7 : T (269729 + 157464 * t) = 404594 + 236196 * t := by unfold T; split <;> omega
    have q8 : T (404594 + 236196 * t) = 202297 + 118098 * t := by unfold T; split <;> omega
    have q9 : T (202297 + 118098 * t) = 303446 + 177147 * t := by unfold T; split <;> omega
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4,
      Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6,
      Function.iterate_succ_apply, q7, Function.iterate_succ_apply, q8,
      Function.iterate_succ_apply, q9, Function.iterate_zero_apply]

/-! ## 3. Row `#13` vs row `#364` affine collision relations -/

theorem row13_vs_row364_arith (t : ℕ) :
    let c := 16060474 + 9437184 * t
    let m1 := 2258503 + 1327104 * t
    let m2 := 846939 + 497664 * t
    9 * c = 64 * m1 + 74 ∧
    27 * c = 512 * m2 + 30 ∧
    3 * m1 + 3 = 8 * m2 ∧
    c % 144 = 10 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 4. Exact deterministic drop of row `#0` (`m₀ = 39 + 576*k`) on 6 classes mod 16 -/

theorem row0_drop_mod16_0 (t : ℕ) :
    let m := 39 + 576 * (16 * t)
    T^[8] m < m := by
  dsimp only
  have h : T^[8] (39 + 576 * (16 * t)) = 38 + 8748 * t := by
    rw [iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)), iter_succ_apply (T_even (by omega))]
    simp only [Function.iterate_zero_apply]; omega
  rw [h]; omega

theorem row0_drop_mod16_4 (t : ℕ) :
    let m := 39 + 576 * (4 + 16 * t)
    T^[8] m < m := by
  dsimp only
  have h : T^[8] (39 + 576 * (4 + 16 * t)) = 2225 + 8748 * t := by
    rw [iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)), iter_succ_apply (T_even (by omega))]
    simp only [Function.iterate_zero_apply]; omega
  rw [h]; omega

theorem row0_drop_mod16_8 (t : ℕ) :
    let m := 39 + 576 * (8 + 16 * t)
    T^[8] m < m := by
  dsimp only
  have h : T^[8] (39 + 576 * (8 + 16 * t)) = 4412 + 8748 * t := by
    rw [iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)), iter_succ_apply (T_even (by omega))]
    simp only [Function.iterate_zero_apply]; omega
  rw [h]; omega

theorem row0_drop_mod16_12 (t : ℕ) :
    let m := 39 + 576 * (12 + 16 * t)
    T^[8] m < m := by
  dsimp only
  have h : T^[8] (39 + 576 * (12 + 16 * t)) = 6599 + 8748 * t := by
    rw [iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_even (by omega)),
      iter_succ_apply (T_odd (by omega)), iter_succ_apply (T_odd (by omega)),
      iter_succ_apply (T_even (by omega)), iter_succ_apply (T_even (by omega))]
    simp only [Function.iterate_zero_apply]; omega
  rw [h]; omega

theorem row0_drop_mod16_6 (t : ℕ) :
    let m := 39 + 576 * (6 + 16 * t)
    T^[10] m < m := by
  dsimp only
  have h : T^[10] (39 + 576 * (6 + 16 * t)) = 2489 + 6561 * t := by
    have p1 : T (3495 + 9216 * t) = 5243 + 13824 * t := by unfold T; split <;> omega
    have p2 : T (5243 + 13824 * t) = 7865 + 20736 * t := by unfold T; split <;> omega
    have p3 : T (7865 + 20736 * t) = 11798 + 31104 * t := by unfold T; split <;> omega
    have p4 : T (11798 + 31104 * t) = 5899 + 15552 * t := by unfold T; split <;> omega
    have p5 : T (5899 + 15552 * t) = 8849 + 23328 * t := by unfold T; split <;> omega
    have p6 : T (8849 + 23328 * t) = 13274 + 34992 * t := by unfold T; split <;> omega
    have p7 : T (13274 + 34992 * t) = 6637 + 17496 * t := by unfold T; split <;> omega
    have p8 : T (6637 + 17496 * t) = 9956 + 26244 * t := by unfold T; split <;> omega
    have p9 : T (9956 + 26244 * t) = 4978 + 13122 * t := by unfold T; split <;> omega
    have p10 : T (4978 + 13122 * t) = 2489 + 6561 * t := by unfold T; split <;> omega
    rw [show 39 + 576 * (6 + 16 * t) = 3495 + 9216 * t by ring,
      Function.iterate_succ_apply, p1, Function.iterate_succ_apply, p2, Function.iterate_succ_apply, p3, Function.iterate_succ_apply, p4, Function.iterate_succ_apply, p5, Function.iterate_succ_apply, p6, Function.iterate_succ_apply, p7, Function.iterate_succ_apply, p8, Function.iterate_succ_apply, p9, Function.iterate_succ_apply, p10,
      Function.iterate_zero_apply]
  rw [h]; omega

theorem row0_drop_mod16_7 (t : ℕ) :
    let m := 39 + 576 * (7 + 16 * t)
    T^[10] m < m := by
  dsimp only
  have h : T^[10] (39 + 576 * (7 + 16 * t)) = 2899 + 6561 * t := by
    have p1 : T (4071 + 9216 * t) = 6107 + 13824 * t := by unfold T; split <;> omega
    have p2 : T (6107 + 13824 * t) = 9161 + 20736 * t := by unfold T; split <;> omega
    have p3 : T (9161 + 20736 * t) = 13742 + 31104 * t := by unfold T; split <;> omega
    have p4 : T (13742 + 31104 * t) = 6871 + 15552 * t := by unfold T; split <;> omega
    have p5 : T (6871 + 15552 * t) = 10307 + 23328 * t := by unfold T; split <;> omega
    have p6 : T (10307 + 23328 * t) = 15461 + 34992 * t := by unfold T; split <;> omega
    have p7 : T (15461 + 34992 * t) = 23192 + 52488 * t := by unfold T; split <;> omega
    have p8 : T (23192 + 52488 * t) = 11596 + 26244 * t := by unfold T; split <;> omega
    have p9 : T (11596 + 26244 * t) = 5798 + 13122 * t := by unfold T; split <;> omega
    have p10 : T (5798 + 13122 * t) = 2899 + 6561 * t := by unfold T; split <;> omega
    rw [show 39 + 576 * (7 + 16 * t) = 4071 + 9216 * t by ring,
      Function.iterate_succ_apply, p1, Function.iterate_succ_apply, p2, Function.iterate_succ_apply, p3, Function.iterate_succ_apply, p4, Function.iterate_succ_apply, p5, Function.iterate_succ_apply, p6, Function.iterate_succ_apply, p7, Function.iterate_succ_apply, p8, Function.iterate_succ_apply, p9, Function.iterate_succ_apply, p10,
      Function.iterate_zero_apply]
  rw [h]; omega

end MixedCutSingletonIdentities
