import Mathlib.Tactic

/-! Fourteen merger subprogressions vs direct residual (lean-a7d0beacbb5e),
after kelvinleung / mali n-15761ec1f7.

Plain significance: formalization/verification, not a new mechanism and
no callback discharged. The 14 stated subprogressions
`t = r + 2^k (a + n z)`, `C = 82 + 576 t` are proved here to merge at a
common clock: `T^[j] C = T^[j] (9C-1)` for every `z`, where `T` is the
shortcut step. Hence, under the explicit veto hypothesis that an
`Active` direct-residual parent is neither `Merged` nor `PaidCrossed`
(the landed definition of `DirectOriginalObstruction.Active` was not
found in the ledger files read, so the veto is an explicit hypothesis,
not asserted), none of the 14 can be `Active`. The same holds for any
common-clock merger on any old word chart. -/
namespace CollatzConjecture.Row314FourteenMergerResidual

/-- Shortcut Collatz step. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd steps in the first `j` shortcut steps from `A`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, A => A % 2 + oddCount j (T A)

/-- Affine iterate lemma: a perturbation divisible by `2^j` does not
change the parity word over `j` steps and is scaled by `3^(odd steps)`. -/
theorem iter_affine : ∀ (j A d : ℕ),
    T^[j] (A + 2 ^ j * d) = T^[j] A + 3 ^ (oddCount j A) * d := by
  intro j
  induction j with
  | zero => intro A d; simp [oddCount]
  | succ j ih =>
      intro A d
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      by_cases hA : A % 2 = 0
      · have hstep : T (A + 2 ^ (j + 1) * d) = T A + 2 ^ j * d := by
          unfold T
          have hpar : (A + 2 ^ (j + 1) * d) % 2 = 0 := by
            have he : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by ring
            rw [he]; omega
          rw [if_pos hpar, if_pos hA]
          have : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by ring
          omega
        rw [hstep, ih]
        simp only [oddCount, hA, zero_add]
      · have hA1 : A % 2 = 1 := by omega
        have hstep : T (A + 2 ^ (j + 1) * d) = T A + 2 ^ j * (3 * d) := by
          unfold T
          have hpar : (A + 2 ^ (j + 1) * d) % 2 ≠ 0 := by
            have he : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by ring
            rw [he]; omega
          rw [if_neg hpar, if_neg hA]
          have : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by ring
          rw [this]
          have h3 : 2 ^ j * (3 * d) = 3 * (2 ^ j * d) := by ring
          rw [h3]; omega
        rw [hstep, ih]
        simp only [oddCount, hA1]
        rw [Nat.add_comm 1 (oddCount j (T A)), pow_succ]
        ring

/-- Common-clock merger of the two arms of a parent. -/
def Merged (C : ℕ) : Prop := ∃ j, T^[j] C = T^[j] (9 * C - 1)

/-- Veto interface: an active direct-residual parent is neither merged
nor PaidCrossed. Explicit hypothesis (see header). -/
theorem not_active_of_merged {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C)
    {C : ℕ} (h : Merged C) : ¬ Active C :=
  fun hact => (veto C hact).1 h

/-- Generalization: every common-clock merger, on any word chart,
is excluded from the active direct residual under the veto. -/
theorem not_active_of_common_clock {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C)
    {C j : ℕ} (h : T^[j] C = T^[j] (9 * C - 1)) : ¬ Active C :=
  not_active_of_merged veto ⟨j, h⟩

/-- Row 0: (k,r,a,n,j) = (7,66,165207695,27518828544,35); merges at clock 35. -/
theorem row0_merged (z : ℕ) :
    Merged (82 + 576 * (66 + 2 ^ 7 * (165207695 + 27518828544 * z))) := by
  refine ⟨35, ?_⟩
  have hC : 82 + 576 * (66 + 2 ^ 7 * (165207695 + 27518828544 * z))
      = 12180432975058 + 2 ^ 35 * (59049 * z) := by ring
  have hU : 9 * (82 + 576 * (66 + 2 ^ 7 * (165207695 + 27518828544 * z))) - 1
      = 109623896775521 + 2 ^ 35 * (531441 * z) := by
    have h9 : 9 * (82 + 576 * (66 + 2 ^ 7 * (165207695 + 27518828544 * z)))
        = (109623896775521 + 2 ^ 35 * (531441 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(35 : ℕ)] 12180432975058 = T^[(35 : ℕ)] 109623896775521 := by decide
  have ho : 3 ^ (oddCount 35 12180432975058) * (59049 * z)
      = 3 ^ (oddCount 35 109623896775521) * (531441 * z) := by
    have hc : 3 ^ (oddCount 35 12180432975058) * 59049
        = 3 ^ (oddCount 35 109623896775521) * 531441 := by decide
    calc 3 ^ (oddCount 35 12180432975058) * (59049 * z)
        = (3 ^ (oddCount 35 12180432975058) * 59049) * z := by ring
      _ = (3 ^ (oddCount 35 109623896775521) * 531441) * z := by rw [hc]
      _ = 3 ^ (oddCount 35 109623896775521) * (531441 * z) := by ring
  rw [hf, ho]

theorem row0_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (66 + 2 ^ 7 * (165207695 + 27518828544 * z))) :=
  not_active_of_merged veto (row0_merged z)

/-- Row 1: (k,r,a,n,j) = (8,34,123776583,429981696,30); merges at clock 30. -/
theorem row1_merged (z : ℕ) :
    Merged (82 + 576 * (34 + 2 ^ 8 * (123776583 + 429981696 * z))) := by
  refine ⟨30, ?_⟩
  have hC : 82 + 576 * (34 + 2 ^ 8 * (123776583 + 429981696 * z))
      = 18251599842514 + 2 ^ 30 * (59049 * z) := by ring
  have hU : 9 * (82 + 576 * (34 + 2 ^ 8 * (123776583 + 429981696 * z))) - 1
      = 164264398582625 + 2 ^ 30 * (531441 * z) := by
    have h9 : 9 * (82 + 576 * (34 + 2 ^ 8 * (123776583 + 429981696 * z)))
        = (164264398582625 + 2 ^ 30 * (531441 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(30 : ℕ)] 18251599842514 = T^[(30 : ℕ)] 164264398582625 := by decide
  have ho : 3 ^ (oddCount 30 18251599842514) * (59049 * z)
      = 3 ^ (oddCount 30 164264398582625) * (531441 * z) := by
    have hc : 3 ^ (oddCount 30 18251599842514) * 59049
        = 3 ^ (oddCount 30 164264398582625) * 531441 := by decide
    calc 3 ^ (oddCount 30 18251599842514) * (59049 * z)
        = (3 ^ (oddCount 30 18251599842514) * 59049) * z := by ring
      _ = (3 ^ (oddCount 30 164264398582625) * 531441) * z := by rw [hc]
      _ = 3 ^ (oddCount 30 164264398582625) * (531441 * z) := by ring
  rw [hf, ho]

theorem row1_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (34 + 2 ^ 8 * (123776583 + 429981696 * z))) :=
  not_active_of_merged veto (row1_merged z)

/-- Row 2: (k,r,a,n,j) = (9,98,612986260,859963392,29); merges at clock 29. -/
theorem row2_merged (z : ℕ) :
    Merged (82 + 576 * (98 + 2 ^ 9 * (612986260 + 859963392 * z))) := by
  refine ⟨29, ?_⟩
  have hC : 82 + 576 * (98 + 2 ^ 9 * (612986260 + 859963392 * z))
      = 180777003965650 + 2 ^ 29 * (472392 * z) := by ring
  have hU : 9 * (82 + 576 * (98 + 2 ^ 9 * (612986260 + 859963392 * z))) - 1
      = 1626993035690849 + 2 ^ 29 * (4251528 * z) := by
    have h9 : 9 * (82 + 576 * (98 + 2 ^ 9 * (612986260 + 859963392 * z)))
        = (1626993035690849 + 2 ^ 29 * (4251528 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(29 : ℕ)] 180777003965650 = T^[(29 : ℕ)] 1626993035690849 := by decide
  have ho : 3 ^ (oddCount 29 180777003965650) * (472392 * z)
      = 3 ^ (oddCount 29 1626993035690849) * (4251528 * z) := by
    have hc : 3 ^ (oddCount 29 180777003965650) * 472392
        = 3 ^ (oddCount 29 1626993035690849) * 4251528 := by decide
    calc 3 ^ (oddCount 29 180777003965650) * (472392 * z)
        = (3 ^ (oddCount 29 180777003965650) * 472392) * z := by ring
      _ = (3 ^ (oddCount 29 1626993035690849) * 4251528) * z := by rw [hc]
      _ = 3 ^ (oddCount 29 1626993035690849) * (4251528 * z) := by ring
  rw [hf, ho]

theorem row2_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (98 + 2 ^ 9 * (612986260 + 859963392 * z))) :=
  not_active_of_merged veto (row2_merged z)

/-- Row 3: (k,r,a,n,j) = (9,346,74226969,1719926784,24); merges at clock 24. -/
theorem row3_merged (z : ℕ) :
    Merged (82 + 576 * (346 + 2 ^ 9 * (74226969 + 1719926784 * z))) := by
  refine ⟨24, ?_⟩
  have hC : 82 + 576 * (346 + 2 ^ 9 * (74226969 + 1719926784 * z))
      = 21890424081106 + 2 ^ 24 * (30233088 * z) := by ring
  have hU : 9 * (82 + 576 * (346 + 2 ^ 9 * (74226969 + 1719926784 * z))) - 1
      = 197013816729953 + 2 ^ 24 * (272097792 * z) := by
    have h9 : 9 * (82 + 576 * (346 + 2 ^ 9 * (74226969 + 1719926784 * z)))
        = (197013816729953 + 2 ^ 24 * (272097792 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(24 : ℕ)] 21890424081106 = T^[(24 : ℕ)] 197013816729953 := by decide
  have ho : 3 ^ (oddCount 24 21890424081106) * (30233088 * z)
      = 3 ^ (oddCount 24 197013816729953) * (272097792 * z) := by
    have hc : 3 ^ (oddCount 24 21890424081106) * 30233088
        = 3 ^ (oddCount 24 197013816729953) * 272097792 := by decide
    calc 3 ^ (oddCount 24 21890424081106) * (30233088 * z)
        = (3 ^ (oddCount 24 21890424081106) * 30233088) * z := by ring
      _ = (3 ^ (oddCount 24 197013816729953) * 272097792) * z := by rw [hc]
      _ = 3 ^ (oddCount 24 197013816729953) * (272097792 * z) := by ring
  rw [hf, ho]

theorem row3_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (346 + 2 ^ 9 * (74226969 + 1719926784 * z))) :=
  not_active_of_merged veto (row3_merged z)

/-- Row 4: (k,r,a,n,j) = (10,4,201053698,644972544,26); merges at clock 26. -/
theorem row4_merged (z : ℕ) :
    Merged (82 + 576 * (4 + 2 ^ 10 * (201053698 + 644972544 * z))) := by
  refine ⟨26, ?_⟩
  have hC : 82 + 576 * (4 + 2 ^ 10 * (201053698 + 644972544 * z))
      = 118586296371538 + 2 ^ 26 * (5668704 * z) := by ring
  have hU : 9 * (82 + 576 * (4 + 2 ^ 10 * (201053698 + 644972544 * z))) - 1
      = 1067276667343841 + 2 ^ 26 * (51018336 * z) := by
    have h9 : 9 * (82 + 576 * (4 + 2 ^ 10 * (201053698 + 644972544 * z)))
        = (1067276667343841 + 2 ^ 26 * (51018336 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(26 : ℕ)] 118586296371538 = T^[(26 : ℕ)] 1067276667343841 := by decide
  have ho : 3 ^ (oddCount 26 118586296371538) * (5668704 * z)
      = 3 ^ (oddCount 26 1067276667343841) * (51018336 * z) := by
    have hc : 3 ^ (oddCount 26 118586296371538) * 5668704
        = 3 ^ (oddCount 26 1067276667343841) * 51018336 := by decide
    calc 3 ^ (oddCount 26 118586296371538) * (5668704 * z)
        = (3 ^ (oddCount 26 118586296371538) * 5668704) * z := by ring
      _ = (3 ^ (oddCount 26 1067276667343841) * 51018336) * z := by rw [hc]
      _ = 3 ^ (oddCount 26 1067276667343841) * (51018336 * z) := by ring
  rw [hf, ho]

theorem row4_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (4 + 2 ^ 10 * (201053698 + 644972544 * z))) :=
  not_active_of_merged veto (row4_merged z)

/-- Row 5: (k,r,a,n,j) = (10,218,3813935389,8707129344,30); merges at clock 30. -/
theorem row5_merged (z : ℕ) :
    Merged (82 + 576 * (218 + 2 ^ 10 * (3813935389 + 8707129344 * z))) := by
  refine ⟨30, ?_⟩
  have hC : 82 + 576 * (218 + 2 ^ 10 * (3813935389 + 8707129344 * z))
      = 2249550627007186 + 2 ^ 30 * (4782969 * z) := by ring
  have hU : 9 * (82 + 576 * (218 + 2 ^ 10 * (3813935389 + 8707129344 * z))) - 1
      = 20245955643064673 + 2 ^ 30 * (43046721 * z) := by
    have h9 : 9 * (82 + 576 * (218 + 2 ^ 10 * (3813935389 + 8707129344 * z)))
        = (20245955643064673 + 2 ^ 30 * (43046721 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(30 : ℕ)] 2249550627007186 = T^[(30 : ℕ)] 20245955643064673 := by decide
  have ho : 3 ^ (oddCount 30 2249550627007186) * (4782969 * z)
      = 3 ^ (oddCount 30 20245955643064673) * (43046721 * z) := by
    have hc : 3 ^ (oddCount 30 2249550627007186) * 4782969
        = 3 ^ (oddCount 30 20245955643064673) * 43046721 := by decide
    calc 3 ^ (oddCount 30 2249550627007186) * (4782969 * z)
        = (3 ^ (oddCount 30 2249550627007186) * 4782969) * z := by ring
      _ = (3 ^ (oddCount 30 20245955643064673) * 43046721) * z := by rw [hc]
      _ = 3 ^ (oddCount 30 20245955643064673) * (43046721 * z) := by ring
  rw [hf, ho]

theorem row5_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (218 + 2 ^ 10 * (3813935389 + 8707129344 * z))) :=
  not_active_of_merged veto (row5_merged z)

/-- Row 6: (k,r,a,n,j) = (10,482,10055354,107495424,30); merges at clock 30. -/
theorem row6_merged (z : ℕ) :
    Merged (82 + 576 * (482 + 2 ^ 10 * (10055354 + 107495424 * z))) := by
  refine ⟨30, ?_⟩
  have hC : 82 + 576 * (482 + 2 ^ 10 * (10055354 + 107495424 * z))
      = 5930889395410 + 2 ^ 30 * (59049 * z) := by ring
  have hU : 9 * (82 + 576 * (482 + 2 ^ 10 * (10055354 + 107495424 * z))) - 1
      = 53378004558689 + 2 ^ 30 * (531441 * z) := by
    have h9 : 9 * (82 + 576 * (482 + 2 ^ 10 * (10055354 + 107495424 * z)))
        = (53378004558689 + 2 ^ 30 * (531441 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(30 : ℕ)] 5930889395410 = T^[(30 : ℕ)] 53378004558689 := by decide
  have ho : 3 ^ (oddCount 30 5930889395410) * (59049 * z)
      = 3 ^ (oddCount 30 53378004558689) * (531441 * z) := by
    have hc : 3 ^ (oddCount 30 5930889395410) * 59049
        = 3 ^ (oddCount 30 53378004558689) * 531441 := by decide
    calc 3 ^ (oddCount 30 5930889395410) * (59049 * z)
        = (3 ^ (oddCount 30 5930889395410) * 59049) * z := by ring
      _ = (3 ^ (oddCount 30 53378004558689) * 531441) * z := by rw [hc]
      _ = 3 ^ (oddCount 30 53378004558689) * (531441 * z) := by ring
  rw [hf, ho]

theorem row6_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (482 + 2 ^ 10 * (10055354 + 107495424 * z))) :=
  not_active_of_merged veto (row6_merged z)

/-- Row 7: (k,r,a,n,j) = (10,616,106076252,967458816,24); merges at clock 24. -/
theorem row7_merged (z : ℕ) :
    Merged (82 + 576 * (616 + 2 ^ 10 * (106076252 + 967458816 * z))) := by
  refine ⟨24, ?_⟩
  have hC : 82 + 576 * (616 + 2 ^ 10 * (106076252 + 967458816 * z))
      = 62566319614546 + 2 ^ 24 * (34012224 * z) := by ring
  have hU : 9 * (82 + 576 * (616 + 2 ^ 10 * (106076252 + 967458816 * z))) - 1
      = 563096876530913 + 2 ^ 24 * (306110016 * z) := by
    have h9 : 9 * (82 + 576 * (616 + 2 ^ 10 * (106076252 + 967458816 * z)))
        = (563096876530913 + 2 ^ 24 * (306110016 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(24 : ℕ)] 62566319614546 = T^[(24 : ℕ)] 563096876530913 := by decide
  have ho : 3 ^ (oddCount 24 62566319614546) * (34012224 * z)
      = 3 ^ (oddCount 24 563096876530913) * (306110016 * z) := by
    have hc : 3 ^ (oddCount 24 62566319614546) * 34012224
        = 3 ^ (oddCount 24 563096876530913) * 306110016 := by decide
    calc 3 ^ (oddCount 24 62566319614546) * (34012224 * z)
        = (3 ^ (oddCount 24 62566319614546) * 34012224) * z := by ring
      _ = (3 ^ (oddCount 24 563096876530913) * 306110016) * z := by rw [hc]
      _ = 3 ^ (oddCount 24 563096876530913) * (306110016 * z) := by ring
  rw [hf, ho]

theorem row7_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (616 + 2 ^ 10 * (106076252 + 967458816 * z))) :=
  not_active_of_merged veto (row7_merged z)

/-- Row 8: (k,r,a,n,j) = (10,841,77644340106,2115832430592,20); merges at clock 20. -/
theorem row8_merged (z : ℕ) :
    Merged (82 + 576 * (841 + 2 ^ 10 * (77644340106 + 2115832430592 * z))) := by
  refine ⟨20, ?_⟩
  have hC : 82 + 576 * (841 + 2 ^ 10 * (77644340106 + 2115832430592 * z))
      = 45796495259165842 + 2 ^ 20 * (1190155742208 * z) := by ring
  have hU : 9 * (82 + 576 * (841 + 2 ^ 10 * (77644340106 + 2115832430592 * z))) - 1
      = 412168457332492577 + 2 ^ 20 * (10711401679872 * z) := by
    have h9 : 9 * (82 + 576 * (841 + 2 ^ 10 * (77644340106 + 2115832430592 * z)))
        = (412168457332492577 + 2 ^ 20 * (10711401679872 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(20 : ℕ)] 45796495259165842 = T^[(20 : ℕ)] 412168457332492577 := by decide
  have ho : 3 ^ (oddCount 20 45796495259165842) * (1190155742208 * z)
      = 3 ^ (oddCount 20 412168457332492577) * (10711401679872 * z) := by
    have hc : 3 ^ (oddCount 20 45796495259165842) * 1190155742208
        = 3 ^ (oddCount 20 412168457332492577) * 10711401679872 := by decide
    calc 3 ^ (oddCount 20 45796495259165842) * (1190155742208 * z)
        = (3 ^ (oddCount 20 45796495259165842) * 1190155742208) * z := by ring
      _ = (3 ^ (oddCount 20 412168457332492577) * 10711401679872) * z := by rw [hc]
      _ = 3 ^ (oddCount 20 412168457332492577) * (10711401679872 * z) := by ring
  rw [hf, ho]

theorem row8_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (841 + 2 ^ 10 * (77644340106 + 2115832430592 * z))) :=
  not_active_of_merged veto (row8_merged z)

/-- Row 9: (k,r,a,n,j) = (10,266,42824525,53747712,29); merges at clock 29. -/
theorem row9_merged (z : ℕ) :
    Merged (82 + 576 * (266 + 2 ^ 10 * (42824525 + 53747712 * z))) := by
  refine ⟨29, ?_⟩
  have hC : 82 + 576 * (266 + 2 ^ 10 * (42824525 + 53747712 * z))
      = 25258932786898 + 2 ^ 29 * (59049 * z) := by ring
  have hU : 9 * (82 + 576 * (266 + 2 ^ 10 * (42824525 + 53747712 * z))) - 1
      = 227330395082081 + 2 ^ 29 * (531441 * z) := by
    have h9 : 9 * (82 + 576 * (266 + 2 ^ 10 * (42824525 + 53747712 * z)))
        = (227330395082081 + 2 ^ 29 * (531441 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(29 : ℕ)] 25258932786898 = T^[(29 : ℕ)] 227330395082081 := by decide
  have ho : 3 ^ (oddCount 29 25258932786898) * (59049 * z)
      = 3 ^ (oddCount 29 227330395082081) * (531441 * z) := by
    have hc : 3 ^ (oddCount 29 25258932786898) * 59049
        = 3 ^ (oddCount 29 227330395082081) * 531441 := by decide
    calc 3 ^ (oddCount 29 25258932786898) * (59049 * z)
        = (3 ^ (oddCount 29 25258932786898) * 59049) * z := by ring
      _ = (3 ^ (oddCount 29 227330395082081) * 531441) * z := by rw [hc]
      _ = 3 ^ (oddCount 29 227330395082081) * (531441 * z) := by ring
  rw [hf, ho]

theorem row9_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (266 + 2 ^ 10 * (42824525 + 53747712 * z))) :=
  not_active_of_merged veto (row9_merged z)

/-- Row 10: (k,r,a,n,j) = (10,270,12790753,26873856,25); merges at clock 25. -/
theorem row10_merged (z : ℕ) :
    Merged (82 + 576 * (270 + 2 ^ 10 * (12790753 + 26873856 * z))) := by
  refine ⟨25, ?_⟩
  have hC : 82 + 576 * (270 + 2 ^ 10 * (12790753 + 26873856 * z))
      = 7544293253074 + 2 ^ 25 * (472392 * z) := by ring
  have hU : 9 * (82 + 576 * (270 + 2 ^ 10 * (12790753 + 26873856 * z))) - 1
      = 67898639277665 + 2 ^ 25 * (4251528 * z) := by
    have h9 : 9 * (82 + 576 * (270 + 2 ^ 10 * (12790753 + 26873856 * z)))
        = (67898639277665 + 2 ^ 25 * (4251528 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(25 : ℕ)] 7544293253074 = T^[(25 : ℕ)] 67898639277665 := by decide
  have ho : 3 ^ (oddCount 25 7544293253074) * (472392 * z)
      = 3 ^ (oddCount 25 67898639277665) * (4251528 * z) := by
    have hc : 3 ^ (oddCount 25 7544293253074) * 472392
        = 3 ^ (oddCount 25 67898639277665) * 4251528 := by decide
    calc 3 ^ (oddCount 25 7544293253074) * (472392 * z)
        = (3 ^ (oddCount 25 7544293253074) * 472392) * z := by ring
      _ = (3 ^ (oddCount 25 67898639277665) * 4251528) * z := by rw [hc]
      _ = 3 ^ (oddCount 25 67898639277665) * (4251528 * z) := by ring
  rw [hf, ho]

theorem row10_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (270 + 2 ^ 10 * (12790753 + 26873856 * z))) :=
  not_active_of_merged veto (row10_merged z)

/-- Row 11: (k,r,a,n,j) = (10,397,68784,995328,26); merges at clock 26. -/
theorem row11_merged (z : ℕ) :
    Merged (82 + 576 * (397 + 2 ^ 10 * (68784 + 995328 * z))) := by
  refine ⟨26, ?_⟩
  have hC : 82 + 576 * (397 + 2 ^ 10 * (68784 + 995328 * z))
      = 40570682770 + 2 ^ 26 * (8748 * z) := by ring
  have hU : 9 * (82 + 576 * (397 + 2 ^ 10 * (68784 + 995328 * z))) - 1
      = 365136144929 + 2 ^ 26 * (78732 * z) := by
    have h9 : 9 * (82 + 576 * (397 + 2 ^ 10 * (68784 + 995328 * z)))
        = (365136144929 + 2 ^ 26 * (78732 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(26 : ℕ)] 40570682770 = T^[(26 : ℕ)] 365136144929 := by decide
  have ho : 3 ^ (oddCount 26 40570682770) * (8748 * z)
      = 3 ^ (oddCount 26 365136144929) * (78732 * z) := by
    have hc : 3 ^ (oddCount 26 40570682770) * 8748
        = 3 ^ (oddCount 26 365136144929) * 78732 := by decide
    calc 3 ^ (oddCount 26 40570682770) * (8748 * z)
        = (3 ^ (oddCount 26 40570682770) * 8748) * z := by ring
      _ = (3 ^ (oddCount 26 365136144929) * 78732) * z := by rw [hc]
      _ = 3 ^ (oddCount 26 365136144929) * (78732 * z) := by ring
  rw [hf, ho]

theorem row11_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (397 + 2 ^ 10 * (68784 + 995328 * z))) :=
  not_active_of_merged veto (row11_merged z)

/-- Row 12: (k,r,a,n,j) = (10,857,41047338420,78364164096,30); merges at clock 30. -/
theorem row12_merged (z : ℕ) :
    Merged (82 + 576 * (857 + 2 ^ 10 * (41047338420 + 78364164096 * z))) := by
  refine ⟨30, ?_⟩
  have hC : 82 + 576 * (857 + 2 ^ 10 * (41047338420 + 78364164096 * z))
      = 24210705336731794 + 2 ^ 30 * (43046721 * z) := by ring
  have hU : 9 * (82 + 576 * (857 + 2 ^ 10 * (41047338420 + 78364164096 * z))) - 1
      = 217896348030586145 + 2 ^ 30 * (387420489 * z) := by
    have h9 : 9 * (82 + 576 * (857 + 2 ^ 10 * (41047338420 + 78364164096 * z)))
        = (217896348030586145 + 2 ^ 30 * (387420489 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(30 : ℕ)] 24210705336731794 = T^[(30 : ℕ)] 217896348030586145 := by decide
  have ho : 3 ^ (oddCount 30 24210705336731794) * (43046721 * z)
      = 3 ^ (oddCount 30 217896348030586145) * (387420489 * z) := by
    have hc : 3 ^ (oddCount 30 24210705336731794) * 43046721
        = 3 ^ (oddCount 30 217896348030586145) * 387420489 := by decide
    calc 3 ^ (oddCount 30 24210705336731794) * (43046721 * z)
        = (3 ^ (oddCount 30 24210705336731794) * 43046721) * z := by ring
      _ = (3 ^ (oddCount 30 217896348030586145) * 387420489) * z := by rw [hc]
      _ = 3 ^ (oddCount 30 217896348030586145) * (387420489 * z) := by ring
  rw [hf, ho]

theorem row12_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (857 + 2 ^ 10 * (41047338420 + 78364164096 * z))) :=
  not_active_of_merged veto (row12_merged z)

/-- Row 13: (k,r,a,n,j) = (10,345,21535078,57395628,17); merges at clock 17. -/
theorem row13_merged (z : ℕ) :
    Merged (82 + 576 * (345 + 2 ^ 10 * (21535078 + 57395628 * z))) := by
  refine ⟨17, ?_⟩
  have hC : 82 + 576 * (345 + 2 ^ 10 * (21535078 + 57395628 * z))
      = 12701906045074 + 2 ^ 17 * (258280326 * z) := by ring
  have hU : 9 * (82 + 576 * (345 + 2 ^ 10 * (21535078 + 57395628 * z))) - 1
      = 114317154405665 + 2 ^ 17 * (2324522934 * z) := by
    have h9 : 9 * (82 + 576 * (345 + 2 ^ 10 * (21535078 + 57395628 * z)))
        = (114317154405665 + 2 ^ 17 * (2324522934 * z)) + 1 := by ring
    omega
  rw [hU, hC, iter_affine, iter_affine]
  have hf : T^[(17 : ℕ)] 12701906045074 = T^[(17 : ℕ)] 114317154405665 := by decide
  have ho : 3 ^ (oddCount 17 12701906045074) * (258280326 * z)
      = 3 ^ (oddCount 17 114317154405665) * (2324522934 * z) := by
    have hc : 3 ^ (oddCount 17 12701906045074) * 258280326
        = 3 ^ (oddCount 17 114317154405665) * 2324522934 := by decide
    calc 3 ^ (oddCount 17 12701906045074) * (258280326 * z)
        = (3 ^ (oddCount 17 12701906045074) * 258280326) * z := by ring
      _ = (3 ^ (oddCount 17 114317154405665) * 2324522934) * z := by rw [hc]
      _ = 3 ^ (oddCount 17 114317154405665) * (2324522934 * z) := by ring
  rw [hf, ho]

theorem row13_not_active {Active PaidCrossed : ℕ → Prop}
    (veto : ∀ C, Active C → ¬ Merged C ∧ ¬ PaidCrossed C) (z : ℕ) :
    ¬ Active (82 + 576 * (345 + 2 ^ 10 * (21535078 + 57395628 * z))) :=
  not_active_of_merged veto (row13_merged z)

#print axioms iter_affine
#print axioms not_active_of_common_clock
#print axioms row0_merged
#print axioms row13_not_active
end CollatzConjecture.Row314FourteenMergerResidual
