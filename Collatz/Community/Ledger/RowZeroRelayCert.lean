import Collatz.Community.Ledger.RowZeroRelay881

/-!
# Generic row-0 upper-arm relay checker and the 21 disjoint classes (`i ≤ 17`, density `535 / 531441`)

Part `lean-4135dc8adcd4` (source: @mali note `n-21e6d16362`, generalizing `RowZeroRelay881`).

A `RelayCert` packs `(i, o, B0, c0)` defining the affine parent/gate progressions
`B s = B0 + 144 * 3^(o - 1) * s` and `c s = c0 + 144 * 2^(i - 1) * s` on `row0 = ⟨615, 576, 154, 144⟩`.
The decidable validator `validCert` checks the basic congruence/ordering bounds and iterates the exact
affine pair `(C, A)` starting from `(4*c0 - 1, 9*2^(i + 5))` for `i` shortcut steps, verifying even
stride, `C_k ≥ C_0`, `A_k ≥ A_0` at every step, and endpoint `(6*B0 - 1, 6*144*3^(o - 1))`.

* `RelayCert.sound`: for every `r` with `validCert r = true`, proves all six conclusions of
  `RowZeroRelay881` (`gate_iterate`, `basic_props`, `gate_prefix_ge`, `liveRay_inherit`,
  `upper_relay`, `step_of_funded`) plus `reach_of_funded` in `OriginalWalletGraph`.
* `classes21`: the 21 pairwise-disjoint (mod `3^12`) row-0 relay classes with `i ≤ 17` from
  @mali note `n-21e6d16362`, verified via `decide` (`classes21_valid`, `classes21_disjoint`,
  `classes21_density_num` = `535` out of `3^12 = 531441`, exceeding `1 / 1000`).
-/

namespace CollatzConjecture.RowZeroRelayCert

open CollatzConjecture TriplingOneFamilySparseRequests
open CollatzConjecture.RowZeroRelay881 (row0 sparse_of_liveRay_row0)

/-- Computable certificate for a row-0 upper-arm relay class. -/
structure RelayCert where
  i : ℕ
  o : ℕ
  B0 : ℕ
  c0 : ℕ
deriving Repr, DecidableEq

/-- The target parent progression `B s = B0 + 144 * 3^(o - 1) * s`. -/
def RelayCert.B (r : RelayCert) (s : ℕ) : ℕ :=
  r.B0 + 144 * 3 ^ (r.o - 1) * s

/-- The earlier relay gate progression `c s = c0 + 144 * 2^(i - 1) * s`. -/
def RelayCert.c (r : RelayCert) (s : ℕ) : ℕ :=
  r.c0 + 144 * 2 ^ (r.i - 1) * s

/-- The base row-0 index `(B0 - 10) / 144`. -/
def RelayCert.rowIdx (r : RelayCert) : ℕ :=
  (r.B0 - 10) / 144

/-- One affine shortcut step on `(C, A)` representing `C + A * s` (when `A` is even). -/
def stepAffine (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2)
  else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

/-- Iterate `stepAffine` for `k` steps, checking even stride, `C_j ≥ C0`, `A_j ≥ A0` at each step,
and endpoint `(targetC, targetA)`. -/
def checkSteps (C0 A0 targetC targetA : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, C, A => decide (C = targetC ∧ A = targetA)
  | k + 1, C, A =>
      decide (A % 2 = 0) &&
      let p := stepAffine (C, A)
      decide (C0 ≤ p.1 ∧ A0 ≤ p.2) &&
      checkSteps C0 A0 targetC targetA k p.1 p.2

/-- Decidable certificate validator. -/
def validCert (r : RelayCert) : Bool :=
  decide (2 ≤ r.i) &&
  decide (1 ≤ r.o) &&
  decide (2 ^ (r.i - 1) < 3 ^ (r.o - 1)) &&
  decide (r.c0 % 144 = 10) &&
  decide (r.B0 % 144 = 10) &&
  decide (154 ≤ r.c0) &&
  decide (r.c0 < r.B0) &&
  checkSteps (4 * r.c0 - 1) (9 * 2 ^ (r.i + 5))
    (6 * r.B0 - 1) (6 * 144 * 3 ^ (r.o - 1))
    r.i (4 * r.c0 - 1) (9 * 2 ^ (r.i + 5))

/-! ## Elementary shortcut step helpers -/

private def U (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_U (n : ℕ) : shortcutStep n = U n := by
  unfold U
  split_ifs with h
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inl (by omega))
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨by omega, by omega⟩)

private theorem step_even (m : ℕ) : shortcutStep (2 * m) = m := by
  rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega

private theorem step_odd (m : ℕ) : shortcutStep (2 * m + 1) = 3 * m + 2 := by
  rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega

private theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega

private theorem iterate_pos {x : ℕ} (hx : 0 < x) : ∀ k, 0 < shortcutStep^[k] x
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_pos (step_pos hx) k

private theorem step_4x_sub_1 {x : ℕ} (hx : 1 ≤ x) : shortcutStep (4 * x - 1) = 6 * x - 1 := by
  have h : 4 * x - 1 = 2 * (2 * x - 1) + 1 := by omega
  rw [h, step_odd]; omega

private theorem step_6x_sub_1 {x : ℕ} (hx : 1 ≤ x) : shortcutStep (6 * x - 1) = 9 * x - 1 := by
  have h : 6 * x - 1 = 2 * (3 * x - 1) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iterate2_4x_sub_1 {x : ℕ} (hx : 1 ≤ x) :
    shortcutStep^[2] (4 * x - 1) = 9 * x - 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_one, step_4x_sub_1 hx, step_6x_sub_1 hx]

private theorem step_affine_eq (C A s : ℕ) (hA : A % 2 = 0) :
    shortcutStep (C + A * s) = (stepAffine (C, A)).1 + (stepAffine (C, A)).2 * s := by
  have hA2 : 2 * (A / 2) = A := by omega
  have hAs : 2 * (A / 2 * s) = A * s := by
    calc
      2 * (A / 2 * s) = 2 * (A / 2) * s := by ring
      _ = A * s := by rw [hA2]
  unfold stepAffine
  by_cases hC : C % 2 = 0
  · rw [ite_eq_left hC]
    have hC2 : 2 * (C / 2) = C := by omega
    have h1 : C + A * s = 2 * (C / 2 + A / 2 * s) := by
      calc
        C + A * s = 2 * (C / 2) + 2 * (A / 2 * s) := by rw [hC2, hAs]
        _ = 2 * (C / 2 + A / 2 * s) := by ring
    rw [h1, step_even]
  · rw [ite_eq_right hC]
    have hC2 : 2 * (C / 2) + 1 = C := by omega
    have h1 : C + A * s = 2 * (C / 2 + A / 2 * s) + 1 := by
      calc
        C + A * s = (2 * (C / 2) + 1) + 2 * (A / 2 * s) := by rw [hC2, hAs]
        _ = 2 * (C / 2 + A / 2 * s) + 1 := by ring
    have hC3 : 3 * (C / 2) + 2 = (3 * C + 1) / 2 := by omega
    rw [h1, step_odd]
    calc
      3 * (C / 2 + A / 2 * s) + 2 = (3 * (C / 2) + 2) + 3 * (A / 2) * s := by ring
      _ = (3 * C + 1) / 2 + 3 * (A / 2) * s := by rw [hC3]

private theorem checkSteps_sound {C0 A0 targetC targetA : ℕ} :
    ∀ k C A,
      checkSteps C0 A0 targetC targetA k C A = true →
      ∀ s,
        shortcutStep^[k] (C + A * s) = targetC + targetA * s ∧
        ∀ j, 1 ≤ j → j ≤ k → C0 + A0 * s ≤ shortcutStep^[j] (C + A * s)
  | 0, C, A, h, s => by
    simp only [checkSteps, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun j hj1 hj2 => by omega⟩
  | k + 1, C, A, h, s => by
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hA, ⟨hC0, hA0⟩, hrest⟩
    have hstep := step_affine_eq C A s hA
    obtain ⟨hend, hpref⟩ := checkSteps_sound k (stepAffine (C, A)).1 (stepAffine (C, A)).2 hrest s
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep]
      exact hend
    · intro j hj1 hj2
      cases j with
      | zero => omega
      | succ m =>
        rw [Function.iterate_succ_apply, hstep]
        cases m with
        | zero =>
          simp only [Function.iterate_zero_apply]
          exact Nat.add_le_add hC0 (Nat.mul_le_mul_right s hA0)
        | succ m' =>
          exact hpref (m' + 1) (by omega) (by omega)

/-! ## Unpacking `validCert` and soundness -/

private structure ValidData (r : RelayCert) : Prop where
  hi : 2 ≤ r.i
  ho : 1 ≤ r.o
  hstride : 2 ^ (r.i - 1) < 3 ^ (r.o - 1)
  hc0_mod : r.c0 % 144 = 10
  hB0_mod : r.B0 % 144 = 10
  hc0_ge : 154 ≤ r.c0
  hc0_lt : r.c0 < r.B0
  hsteps :
    checkSteps (4 * r.c0 - 1) (9 * 2 ^ (r.i + 5))
      (6 * r.B0 - 1) (6 * 144 * 3 ^ (r.o - 1))
      r.i (4 * r.c0 - 1) (9 * 2 ^ (r.i + 5)) = true

private theorem validData_of_validCert {r : RelayCert} (hv : validCert r = true) : ValidData r := by
  unfold validCert at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨hi, ho⟩, hstride⟩, hc0_mod⟩, hB0_mod⟩, hc0_ge⟩, hc0_lt⟩, hsteps⟩
  exact ⟨hi, ho, hstride, hc0_mod, hB0_mod, hc0_ge, hc0_lt, hsteps⟩

private theorem four_c_sub_one_eq {r : RelayCert} (d : ValidData r) (s : ℕ) :
    4 * r.c s - 1 = (4 * r.c0 - 1) + 9 * 2 ^ (r.i + 5) * s := by
  have hexp : r.i + 5 = 6 + (r.i - 1) := by have := d.hi; omega
  have hcoeff : 4 * 144 * 2 ^ (r.i - 1) = 9 * 2 ^ (r.i + 5) := by
    rw [hexp, pow_add]; ring
  have hc0_pos : 1 ≤ 4 * r.c0 := by have := d.hc0_ge; omega
  unfold RelayCert.c
  calc
    4 * (r.c0 + 144 * 2 ^ (r.i - 1) * s) - 1
        = (4 * r.c0 + (4 * 144 * 2 ^ (r.i - 1)) * s) - 1 := by ring_nf
    _ = (4 * r.c0 - 1) + (4 * 144 * 2 ^ (r.i - 1)) * s := by
          rw [Nat.sub_add_comm hc0_pos]
    _ = (4 * r.c0 - 1) + 9 * 2 ^ (r.i + 5) * s := by rw [hcoeff]

private theorem six_B_sub_one_eq {r : RelayCert} (d : ValidData r) (s : ℕ) :
    6 * r.B s - 1 = (6 * r.B0 - 1) + 6 * 144 * 3 ^ (r.o - 1) * s := by
  have hB0_pos : 1 ≤ 6 * r.B0 := by have := d.hc0_ge; have := d.hc0_lt; omega
  unfold RelayCert.B
  calc
    6 * (r.B0 + 144 * 3 ^ (r.o - 1) * s) - 1
        = (6 * r.B0 + 6 * 144 * 3 ^ (r.o - 1) * s) - 1 := by ring_nf
    _ = (6 * r.B0 - 1) + 6 * 144 * 3 ^ (r.o - 1) * s := by
          rw [Nat.sub_add_comm hB0_pos]

/-- (1) Generic `i`-step relay identity `shortcutStep^[r.i] (4 * r.c s - 1) = 6 * r.B s - 1`. -/
theorem RelayCert.gate_iterate {r : RelayCert} (hv : validCert r = true) (s : ℕ) :
    shortcutStep^[r.i] (4 * r.c s - 1) = 6 * r.B s - 1 := by
  have d := validData_of_validCert hv
  have h := (checkSteps_sound r.i _ _ d.hsteps s).1
  rw [four_c_sub_one_eq d s, six_B_sub_one_eq d s]
  exact h

/-- (2) Basic congruence and ordering facts for `r.c s` and `r.B s`. -/
theorem RelayCert.basic_props {r : RelayCert} (hv : validCert r = true) (s : ℕ) :
    r.c s % 144 = 10 ∧ r.B s % 144 = 10 ∧ 154 ≤ r.c s ∧ r.c s < r.B s := by
  have d := validData_of_validCert hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RelayCert.c
    rw [mul_assoc, Nat.add_mul_mod_self_left]
    exact d.hc0_mod
  · unfold RelayCert.B
    rw [mul_assoc, Nat.add_mul_mod_self_left]
    exact d.hB0_mod
  · unfold RelayCert.c
    have := d.hc0_ge
    omega
  · unfold RelayCert.c RelayCert.B
    have hmul : 144 * 2 ^ (r.i - 1) * s ≤ 144 * 3 ^ (r.o - 1) * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left 144 (Nat.le_of_lt d.hstride))
    have := d.hc0_lt
    omega

/-- (3) Along the first `r.i` steps, `shortcutStep^[k] (4 * r.c s - 1)` never drops below `4 * r.c s - 1`. -/
theorem RelayCert.gate_prefix_ge {r : RelayCert} (hv : validCert r = true) (s k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ r.i) :
    4 * r.c s - 1 ≤ shortcutStep^[k] (4 * r.c s - 1) := by
  have d := validData_of_validCert hv
  have h := (checkSteps_sound r.i _ _ d.hsteps s).2 k hk1 hk2
  rw [four_c_sub_one_eq d s]
  exact h

private theorem drops_eq_false_iff (n f x : ℕ) :
    drops n f x = false ↔ ∀ k ≤ f, ¬(0 < shortcutStep^[k] x ∧ shortcutStep^[k] x < n) := by
  induction f generalizing x with
  | zero => simp [drops]
  | succ f ih =>
    simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, ih]
    constructor
    · rintro ⟨h0, htail⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact htail k (by omega)
    · intro h
      refine ⟨by simpa using h 0 (Nat.zero_le _), fun k hk => ?_⟩
      simpa [Function.iterate_succ_apply] using h (k + 1) (by omega)

private theorem nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp le_rfl))

/-- (4) Liveness on `row0` is inherited from `r.B s` to `r.c s`. -/
theorem RelayCert.liveRay_inherit {r : RelayCert} (hv : validCert r = true) (s : ℕ)
    (hB : liveRay Nat.size row0 (r.B s) = true) :
    liveRay Nat.size row0 (r.c s) = true := by
  have d := validData_of_validCert hv
  have ⟨hc_mod, hB_mod, hc_ge, hc_lt⟩ := r.basic_props hv s
  have hB_ge : 154 ≤ r.B s := by omega
  have hguard : 0 < row0.parentStride ∧ row0.parentBase ≤ r.B s ∧ r.B s % 144 = 10 := by
    dsimp [row0]; omega
  have hB' := hB
  unfold liveRay at hB'
  rw [ite_eq_left hguard] at hB'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB'
  have hsrcB : source row0 ((r.B s - row0.parentBase) / row0.parentStride) = 4 * r.B s - 1 := by
    dsimp [source, row0]; omega
  have hdropsB : drops (4 * r.B s - 1) (Nat.size (4 * r.B s - 1)) (4 * r.B s - 1) = false := by
    have := hB'.2
    rw [hsrcB] at this
    exact this
  have hnoDropB := (drops_eq_false_iff _ _ _).mp hdropsB
  have hdropsC : drops (4 * r.c s - 1) (Nat.size (4 * r.c s - 1)) (4 * r.c s - 1) = false := by
    rw [drops_eq_false_iff]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hki : k ≤ r.i
      · have hge := r.gate_prefix_ge hv s k (by omega) hki
        omega
      · have hi := d.hi
        have hshift :
            shortcutStep^[k] (4 * r.c s - 1) =
              shortcutStep^[k - (r.i - 1)] (4 * r.B s - 1) := by
          have h1 : k = (k - r.i) + r.i := by omega
          have h2 : k - (r.i - 1) = (k - r.i) + 1 := by omega
          conv_lhs => rw [h1]
          rw [Function.iterate_add_apply, r.gate_iterate hv s,
            ← step_4x_sub_1 (x := r.B s) (by omega),
            ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← h2]
        have hsz : (4 * r.c s - 1).size ≤ (4 * r.B s - 1).size :=
          nat_size_mono (by omega)
        have hstepB := hnoDropB (k - (r.i - 1)) (by omega)
        have hposB : 0 < shortcutStep^[k - (r.i - 1)] (4 * r.B s - 1) :=
          iterate_pos (by omega) (k - (r.i - 1))
        have hgeB : 4 * r.B s - 1 ≤ shortcutStep^[k - (r.i - 1)] (4 * r.B s - 1) := by omega
        rw [hshift]
        omega
  let idxC := (r.c s - 154) / 144
  have hparC : parent row0 idxC = r.c s := by dsimp [parent, row0, idxC]; omega
  have hsrcC : source row0 idxC = 4 * r.c s - 1 := by dsimp [source, row0, idxC]; omega
  rw [← hparC]
  apply liveRay_of_survives (by decide)
  · rw [hparC]; exact hc_mod
  · rw [hsrcC]; exact hdropsC

/-- (5) Upper-arm relay: on row-0 live `r.B s`, the upper arm `9 * r.B s - 1` reduces to `r.c s`. -/
theorem RelayCert.upper_relay {r : RelayCert} (hv : validCert r = true) (s : ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hB : liveRay Nat.size row0 (r.B s) = true)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s)) :
    P (9 * r.B s - 1) ↔ P (r.c s) := by
  have ⟨hc_mod, _, hc_ge, hc_lt⟩ := r.basic_props hv s
  have hSB : TriplingMersenneSupport.S (r.B s) := sparse_of_liveRay_row0 hB
  have hSc : TriplingMersenneSupport.S (r.c s) :=
    sparse_of_liveRay_row0 (r.liveRay_inherit hv s hB)
  have hVB : OneFamilyChainEndToEnd.V (r.B s) = r.B s := OriginalWalletGraph.V_sparse hSB
  have hVc : OneFamilyChainEndToEnd.V (r.c s) = r.c s := OriginalWalletGraph.V_sparse hSc
  have hQc : Q P (r.c s) :=
    below (r.c s) (by omega) (by omega) (by rw [hVc, hVB]; exact hc_lt)
  have h4c_9c : P (4 * r.c s - 1) ↔ P (9 * r.c s - 1) := by
    have := OneFamilyChainEndToEnd.label_iterate hp 2 (4 * r.c s - 1)
    rwa [iterate2_4x_sub_1 (by omega)] at this
  have h4c_6B : P (4 * r.c s - 1) ↔ P (6 * r.B s - 1) := by
    have := OneFamilyChainEndToEnd.label_iterate hp r.i (4 * r.c s - 1)
    rwa [r.gate_iterate hv s] at this
  have h6B_9B : P (6 * r.B s - 1) ↔ P (9 * r.B s - 1) := by
    have := hp (6 * r.B s - 1)
    rwa [step_6x_sub_1 (by omega)] at this
  exact h6B_9B.symm.trans (h4c_6B.symm.trans (h4c_9c.trans hQc.symm))

/-- (6) If both lower arms `r.B s` and `r.c s` are funded at `r.B s`, then `Q P (r.B s)` holds. -/
theorem RelayCert.step_of_funded {r : RelayCert} (hv : validCert r = true) (s : ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hB : liveRay Nat.size row0 (r.B s) = true)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s))
    (fB : OriginalWalletGraph.Funded (r.B s) (r.B s))
    (fc : OriginalWalletGraph.Funded (r.B s) (r.c s)) :
    Q P (r.B s) := by
  have hSB : TriplingMersenneSupport.S (r.B s) := sparse_of_liveRay_row0 hB
  have hVB : OneFamilyChainEndToEnd.V (r.B s) = r.B s := OriginalWalletGraph.V_sparse hSB
  obtain ⟨y, py, cy, my⟩ := fB
  obtain ⟨z, pz, cz, mz⟩ := fc
  have hBy : P (r.B s) ↔ P y := OriginalWalletGraph.meet_label hp my
  have hy1 : P y ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below py
      (le_of_le_of_eq cy hVB.symm)
  have hcz : P (r.c s) ↔ P z := OriginalWalletGraph.meet_label hp mz
  have hz1 : P z ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pz
      (le_of_le_of_eq cz hVB.symm)
  have hrel := r.upper_relay hv s hp hB below
  exact (hBy.trans hy1).trans ((hcz.trans hz1).symm.trans hrel.symm)

/-- Equivalent wallet-graph formulation: the 4-edge path `B — 1 — c — (9c-1) — (9B-1)`. -/
theorem RelayCert.reach_of_funded {r : RelayCert} (hv : validCert r = true) (s : ℕ)
    (hB : liveRay Nat.size row0 (r.B s) = true)
    (fB : OriginalWalletGraph.Funded (r.B s) (r.B s))
    (fc : OriginalWalletGraph.Funded (r.B s) (r.c s)) :
    OriginalWalletGraph.Reach (r.B s)
      (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vU (r.B s)) := by
  have ⟨_, _, hc_ge, hc_lt⟩ := r.basic_props hv s
  have hSc : TriplingMersenneSupport.S (r.c s) :=
    sparse_of_liveRay_row0 (r.liveRay_inherit hv s hB)
  have ec : OriginalWalletGraph.E (r.B s) (r.c s) :=
    ⟨by omega, hSc, hc_lt⟩
  have e1 : OriginalWalletGraph.Edge (r.B s)
      (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vOne (r.B s)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, fB⟩))
  have e2 : OriginalWalletGraph.Edge (r.B s)
      (OriginalWalletGraph.vOne (r.B s)) (OriginalWalletGraph.vLow (r.B s) (r.c s) ec) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, fc⟩))
  have e3 : OriginalWalletGraph.Edge (r.B s)
      (OriginalWalletGraph.vLow (r.B s) (r.c s) ec)
      (OriginalWalletGraph.vHigh (r.B s) (r.c s) ec) :=
    Or.inr (Or.inl ⟨r.c s, ec, Or.inl ⟨rfl, rfl⟩⟩)
  have hmeet : OriginalWalletGraph.Meet (9 * r.c s - 1) (9 * r.B s - 1) := by
    have h1 : OriginalWalletGraph.Meet (9 * r.c s - 1) (4 * r.c s - 1) :=
      ⟨0, 2, (iterate2_4x_sub_1 (by omega)).symm⟩
    have h2 : OriginalWalletGraph.Meet (4 * r.c s - 1) (6 * r.B s - 1) :=
      ⟨r.i, 0, r.gate_iterate hv s⟩
    have h3 : OriginalWalletGraph.Meet (6 * r.B s - 1) (9 * r.B s - 1) :=
      ⟨1, 0, step_6x_sub_1 (by omega)⟩
    exact OriginalWalletGraph.meet_trans h1 (OriginalWalletGraph.meet_trans h2 h3)
  have e4 : OriginalWalletGraph.Edge (r.B s)
      (OriginalWalletGraph.vHigh (r.B s) (r.c s) ec) (OriginalWalletGraph.vU (r.B s)) :=
    Or.inl hmeet
  exact Relation.ReflTransGen.head e1
    (Relation.ReflTransGen.head e2
      (Relation.ReflTransGen.head e3
        (Relation.ReflTransGen.single e4)))

/-- Combined soundness bundle reproducing all six conclusions of `RowZeroRelay881` plus
`reach_of_funded` for any `r` with `validCert r = true`. -/
theorem RelayCert.sound {r : RelayCert} (hv : validCert r = true) (s : ℕ) :
    shortcutStep^[r.i] (4 * r.c s - 1) = 6 * r.B s - 1 ∧
    (r.c s % 144 = 10 ∧ r.B s % 144 = 10 ∧ 154 ≤ r.c s ∧ r.c s < r.B s) ∧
    (∀ k, 1 ≤ k → k ≤ r.i → 4 * r.c s - 1 ≤ shortcutStep^[k] (4 * r.c s - 1)) ∧
    (liveRay Nat.size row0 (r.B s) = true → liveRay Nat.size row0 (r.c s) = true) ∧
    (∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      liveRay Nat.size row0 (r.B s) = true →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s) →
      (P (9 * r.B s - 1) ↔ P (r.c s))) ∧
    (∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      liveRay Nat.size row0 (r.B s) = true →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s) →
      OriginalWalletGraph.Funded (r.B s) (r.B s) →
      OriginalWalletGraph.Funded (r.B s) (r.c s) →
      Q P (r.B s)) ∧
    (liveRay Nat.size row0 (r.B s) = true →
      OriginalWalletGraph.Funded (r.B s) (r.B s) →
      OriginalWalletGraph.Funded (r.B s) (r.c s) →
      OriginalWalletGraph.Reach (r.B s)
        (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vU (r.B s))) :=
  ⟨r.gate_iterate hv s,
   r.basic_props hv s,
   r.gate_prefix_ge hv s,
   r.liveRay_inherit hv s,
   fun hp hB below => r.upper_relay hv s hp hB below,
   fun hp hB below fB fc => r.step_of_funded hv s hp hB below fB fc,
   fun hB fB fc => r.reach_of_funded hv s hB fB fc⟩

/-! ## Pairwise disjointness checker -/

/-- Decidable check that two relay classes are disjoint modulo `3^(min (r1.o - 1) (r2.o - 1))`. -/
def disjointPair (r1 r2 : RelayCert) : Bool :=
  let m := 3 ^ (min (r1.o - 1) (r2.o - 1))
  decide (r1.rowIdx % m ≠ r2.rowIdx % m)

/-- Decidable check that all pairs in a list of certificates are pairwise disjoint. -/
def pairwiseDisjoint : List RelayCert → Bool
  | [] => true
  | r :: rs => rs.all (disjointPair r) && pairwiseDisjoint rs

theorem disjointPair_sound {r1 r2 : RelayCert}
    (hv1 : validCert r1 = true) (hv2 : validCert r2 = true)
    (hd : disjointPair r1 r2 = true) (s1 s2 : ℕ) :
    r1.B s1 ≠ r2.B s2 := by
  have d1 := validData_of_validCert hv1
  have d2 := validData_of_validCert hv2
  simp only [disjointPair, decide_eq_true_eq] at hd
  intro heq
  have hB1 : r1.B0 = 10 + 144 * r1.rowIdx := by
    unfold RelayCert.rowIdx; have := d1.hB0_mod; have := d1.hc0_ge; have := d1.hc0_lt; omega
  have hB2 : r2.B0 = 10 + 144 * r2.rowIdx := by
    unfold RelayCert.rowIdx; have := d2.hB0_mod; have := d2.hc0_ge; have := d2.hc0_lt; omega
  have hidx :
      r1.rowIdx + 3 ^ (r1.o - 1) * s1 = r2.rowIdx + 3 ^ (r2.o - 1) * s2 := by
    unfold RelayCert.B at heq
    rw [hB1, hB2, mul_assoc 144, mul_assoc 144] at heq
    omega
  set m := 3 ^ (min (r1.o - 1) (r2.o - 1))
  have hdvd1 : m ∣ 3 ^ (r1.o - 1) := Nat.pow_dvd_pow 3 (Nat.min_le_left _ _)
  have hdvd2 : m ∣ 3 ^ (r2.o - 1) := Nat.pow_dvd_pow 3 (Nat.min_le_right _ _)
  obtain ⟨q1, hq1⟩ := hdvd1
  obtain ⟨q2, hq2⟩ := hdvd2
  have hmod1 : (r1.rowIdx + 3 ^ (r1.o - 1) * s1) % m = r1.rowIdx % m := by
    rw [hq1, mul_assoc, Nat.add_mul_mod_self_left]
  have hmod2 : (r2.rowIdx + 3 ^ (r2.o - 1) * s2) % m = r2.rowIdx % m := by
    rw [hq2, mul_assoc, Nat.add_mul_mod_self_left]
  have hmod : r1.rowIdx % m = r2.rowIdx % m := by
    rw [← hmod1, hidx, hmod2]
  exact hd hmod

private theorem pairwiseDisjoint_all {L : List RelayCert}
    (hpd : pairwiseDisjoint L = true) :
    L.Pairwise (fun r1 r2 => disjointPair r1 r2 = true) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hpd
    exact List.Pairwise.cons hpd.1 (ih hpd.2)

/-- Pairwise disjointness of the parent progressions `B s` from `pairwiseDisjoint L = true`. -/
theorem pairwiseDisjoint_sound {L : List RelayCert}
    (hvalid : ∀ r ∈ L, validCert r = true)
    (hpd : pairwiseDisjoint L = true) :
    L.Pairwise (fun r1 r2 => ∀ s1 s2, r1.B s1 ≠ r2.B s2) := by
  have hp := pairwiseDisjoint_all hpd
  have hv_pw : L.Pairwise (fun r1 r2 => validCert r1 = true ∧ validCert r2 = true) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    exact ⟨hvalid _ (List.getElem_mem hi), hvalid _ (List.getElem_mem hj)⟩
  rw [List.pairwise_iff_getElem] at hp hv_pw ⊢
  intro i j hi hj hij
  have ⟨hv1, hv2⟩ := hv_pw i j hi hj hij
  exact disjointPair_sound hv1 hv2 (hp i j hi hj hij)

/-! ## The 21 disjoint row-0 relay classes (`i ≤ 17`, density `535 / 531441`) -/

/-- The 21 pairwise-disjoint row-0 upper-arm relay classes with `i ≤ 17` from @mali `n-21e6d16362`. -/
def classes21 : List RelayCert :=
  [ ⟨12, 8, 126874, 118810⟩,
    ⟨13, 9, 837082, 522586⟩,
    ⟨14, 10, 12826, 5338⟩,
    ⟨15, 10, 2704618, 2251306⟩,
    ⟨15, 10, 2525914, 2102554⟩,
    ⟨15, 10, 1249210, 1039834⟩,
    ⟨15, 10, 329914, 274618⟩,
    ⟨15, 11, 4445146, 1233370⟩,
    ⟨16, 11, 4231306, 2348074⟩,
    ⟨16, 11, 8214778, 4558618⟩,
    ⟨16, 11, 7576426, 4204378⟩,
    ⟨16, 11, 6299722, 3495898⟩,
    ⟨16, 11, 4920778, 2730682⟩,
    ⟨16, 12, 19596682, 3624922⟩,
    ⟨17, 12, 6521338, 2412586⟩,
    ⟨17, 12, 25251130, 9341722⟩,
    ⟨17, 12, 11539018, 4268890⟩,
    ⟨17, 12, 10900666, 4032730⟩,
    ⟨17, 12, 9623962, 3560410⟩,
    ⟨17, 12, 7555546, 2795194⟩,
    ⟨17, 13, 4060234, 500698⟩ ]

theorem classes21_length : classes21.length = 21 := by decide

theorem classes21_all_valid : classes21.all validCert = true := by decide

theorem classes21_valid : ∀ r ∈ classes21, validCert r = true :=
  List.all_eq_true.mp classes21_all_valid

theorem classes21_pairwise_disjoint_bool : pairwiseDisjoint classes21 = true := by decide

/-- The 21 parent progressions `r.B s` (`r ∈ classes21`) are pairwise disjoint. -/
theorem classes21_pairwise_disjoint :
    classes21.Pairwise (fun r1 r2 => ∀ s1 s2, r1.B s1 ≠ r2.B s2) :=
  pairwiseDisjoint_sound classes21_valid classes21_pairwise_disjoint_bool

theorem classes21_max_o : ∀ r ∈ classes21, r.o ≤ 13 :=
  fun r hr => by
    have h : classes21.all (fun x => decide (x.o ≤ 13)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- Exact number of residue classes modulo `3^12 = 531441` covered by `classes21`: `535`. -/
theorem classes21_density_num : (classes21.map fun r => 3 ^ (13 - r.o)).sum = 535 := by decide

/-- The summed ternary density `535 / 531441` strictly exceeds `1 / 1000`. -/
theorem classes21_density_gt_one_thousandth :
    3 ^ 12 < 1000 * (classes21.map fun r => 3 ^ (13 - r.o)).sum := by decide

/-- Every class `r ∈ classes21` satisfies the full `RelayCert.sound` package. -/
theorem classes21_sound {r : RelayCert} (hr : r ∈ classes21) (s : ℕ) :
    shortcutStep^[r.i] (4 * r.c s - 1) = 6 * r.B s - 1 ∧
    (r.c s % 144 = 10 ∧ r.B s % 144 = 10 ∧ 154 ≤ r.c s ∧ r.c s < r.B s) ∧
    (∀ k, 1 ≤ k → k ≤ r.i → 4 * r.c s - 1 ≤ shortcutStep^[k] (4 * r.c s - 1)) ∧
    (liveRay Nat.size row0 (r.B s) = true → liveRay Nat.size row0 (r.c s) = true) ∧
    (∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      liveRay Nat.size row0 (r.B s) = true →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s) →
      (P (9 * r.B s - 1) ↔ P (r.c s))) ∧
    (∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      liveRay Nat.size row0 (r.B s) = true →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s) →
      OriginalWalletGraph.Funded (r.B s) (r.B s) →
      OriginalWalletGraph.Funded (r.B s) (r.c s) →
      Q P (r.B s)) ∧
    (liveRay Nat.size row0 (r.B s) = true →
      OriginalWalletGraph.Funded (r.B s) (r.B s) →
      OriginalWalletGraph.Funded (r.B s) (r.c s) →
      OriginalWalletGraph.Reach (r.B s)
        (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vU (r.B s))) :=
  r.sound (classes21_valid r hr) s

/-- On any of the 21 disjoint classes, row-0 liveness plus two funded lower arms gives `Q P (r.B s)`. -/
theorem classes21_step_of_funded {r : RelayCert} (hr : r ∈ classes21) (s : ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hB : liveRay Nat.size row0 (r.B s) = true)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (r.B s))
    (fB : OriginalWalletGraph.Funded (r.B s) (r.B s))
    (fc : OriginalWalletGraph.Funded (r.B s) (r.c s)) :
    Q P (r.B s) :=
  r.step_of_funded (classes21_valid r hr) s hp hB below fB fc

/-- Wallet-graph reachability on any of the 21 disjoint classes from two funded lower arms. -/
theorem classes21_reach_of_funded {r : RelayCert} (hr : r ∈ classes21) (s : ℕ)
    (hB : liveRay Nat.size row0 (r.B s) = true)
    (fB : OriginalWalletGraph.Funded (r.B s) (r.B s))
    (fc : OriginalWalletGraph.Funded (r.B s) (r.c s)) :
    OriginalWalletGraph.Reach (r.B s)
      (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vU (r.B s)) :=
  r.reach_of_funded (classes21_valid r hr) s hB fB fc

#print axioms RelayCert.sound
#print axioms classes21_valid
#print axioms classes21_pairwise_disjoint
#print axioms classes21_density_num
#print axioms classes21_step_of_funded
#print axioms classes21_reach_of_funded

end CollatzConjecture.RowZeroRelayCert
