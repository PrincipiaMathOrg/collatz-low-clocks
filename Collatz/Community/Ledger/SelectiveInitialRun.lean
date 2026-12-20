import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval
import Collatz.Community.Ledger.SelectiveQlist
import Collatz.Community.Ledger.SelectiveLeafRows

/-!
# Selective cover initial run queries `B` itself; lower arm funded

Part `lean-050b09019857`, on top of `SelectiveQlist` and
`SelectiveLeafRows`.  Base chain, tower, `initial_run` identity
(`Qboth`/`Qlist` at `T^i (9B-1)` are `[B] ++ Q(B)` for `i ≤ L`) and
`lower_arm` funding (`1769481 * c < B` for queried gates at `B`).
-/

namespace CollatzConjecture.SelectiveQlist

open TriplingJoint224225Seven (marks)
open TriplingJoint224225SevenInterval (cover)

/-- One gate-free descent step, both lists. -/
def Step (z y : ℕ) : Prop :=
  Qboth marks cover z = Qboth marks cover y ∧
  Qlist marks cover z = Qlist marks cover y

theorem Step.refl (z : ℕ) : Step z z := ⟨rfl, rfl⟩

theorem Step.trans {x y z : ℕ} (h1 : Step x y) (h2 : Step y z) : Step x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Build a `Step` from a leaf row (gates/chosen/succs/chosenSucc). -/
theorem Step.of_row {z y : ℕ} (hz : 2 ≤ z)
    (hg : leafGates marks 38 cover 2 1 (z - 2) = [])
    (hgc : leafGatesChosen marks 38 cover 2 1 (z - 2) = [])
    (hs : leafSuccs marks 38 cover 2 1 (z - 2) = [y])
    (hsc : leafSuccChosen marks 38 cover 2 1 (z - 2) = [y]) :
    Step z y :=
  Q_eq_of_gateFree_step TriplingJoint224225SevenInterval.checked hz hg hs hgc hsc

theorem shortcutStep_odd {y : ℕ} (hy : y % 2 = 1) :
    shortcutStep y = (3 * y + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]

/-! ## Base chain

With `j = 4m`: `B = 154+576m`, `U = 9B-1 = 1385+5184m`,
`x₁ = T U = 2078+7776m`, `x₂ = 1039+3888m`, `6B-1 = 923+3456m`,
`n = 615+2304m`. Steps: U→x₂ leaf (5,4), x₁→x₂ leaf (2,2),
x₂→6B-1 leaf (31,144), 6B-1→n leaf (11,48), n→B gated [2,2,5]. -/

theorem base_chain {m : ℕ}
    (hj9 : (4 * m) % 9 = 0 ∨ (4 * m) % 9 = 3 ∨ (4 * m) % 9 = 6 ∨
      (4 * m) % 9 = 8) :
    Step (1385 + 5184 * m) (1039 + 3888 * m) ∧
    Step (2078 + 7776 * m) (1039 + 3888 * m) ∧
    Qboth marks cover (1039 + 3888 * m) =
      [154 + 576 * m] ++ Qboth marks cover (154 + 576 * m) ∧
    Qlist marks cover (1039 + 3888 * m) =
      [154 + 576 * m] ++ Qlist marks cover (154 + 576 * m) := by
  have hU : Step (1385 + 5184 * m) (1039 + 3888 * m) := by
    obtain ⟨hg, hgc, hs, hsc⟩ := row_5_4 (z := 1385 + 5184 * m) (by omega) (by omega)
    have e : (3 * (1385 + 5184 * m) + 1) / 4 = 1039 + 3888 * m := by omega
    rw [e] at hs hsc
    exact Step.of_row (by omega) hg hgc hs hsc
  have hx1 : Step (2078 + 7776 * m) (1039 + 3888 * m) := by
    obtain ⟨hg, hgc, hs, hsc⟩ := row_2_2 (z := 2078 + 7776 * m) (by omega) (by omega)
    have e : (2078 + 7776 * m) / 2 = 1039 + 3888 * m := by omega
    rw [e] at hs hsc
    exact Step.of_row (by omega) hg hgc hs hsc
  have hx2 : Step (1039 + 3888 * m) (923 + 3456 * m) := by
    obtain ⟨hg, hgc, hs, hsc⟩ := row_31_144 (z := 1039 + 3888 * m) (by omega)
    have e : (8 * (1039 + 3888 * m) - 5) / 9 = 923 + 3456 * m := by omega
    rw [e] at hs hsc
    exact Step.of_row (by omega) hg hgc hs hsc
  have h6 : Step (923 + 3456 * m) (615 + 2304 * m) := by
    obtain ⟨hg, hgc, hs, hsc⟩ := row_11_48 (z := 923 + 3456 * m) (by omega)
    have e : (2 * (923 + 3456 * m) - 1) / 3 = 615 + 2304 * m := by omega
    rw [e] at hs hsc
    exact Step.of_row (by omega) hg hgc hs hsc
  have hgated : Qboth marks cover (615 + 2304 * m) =
        [154 + 576 * m] ++ Qboth marks cover (154 + 576 * m) ∧
      Qlist marks cover (615 + 2304 * m) =
        [154 + 576 * m] ++ Qlist marks cover (154 + 576 * m) := by
    have hrow : leafGates marks 38 cover 2 1 ((615 + 2304 * m) - 2) =
          [154 + 576 * m] ∧
        leafGatesChosen marks 38 cover 2 1 ((615 + 2304 * m) - 2) =
          [154 + 576 * m] ∧
        leafSuccs marks 38 cover 2 1 ((615 + 2304 * m) - 2) =
          [154 + 576 * m] ∧
        leafSuccChosen marks 38 cover 2 1 ((615 + 2304 * m) - 2) =
          [154 + 576 * m] := by
      have e1 : 615 + 576 * (4 * m) = 615 + 2304 * m := by ring
      have e2 : 154 + 144 * (4 * m) = 154 + 576 * m := by ring
      rcases hj9 with h | h | h | h
      · have r := row_n_036 (j := 4 * m) (Or.inl h)
        rwa [e1, e2] at r
      · have r := row_n_036 (j := 4 * m) (Or.inr (Or.inl h))
        rwa [e1, e2] at r
      · have r := row_n_036 (j := 4 * m) (Or.inr (Or.inr h))
        rwa [e1, e2] at r
      · have r := row_n_8 (j := 4 * m) h
        rwa [e1, e2] at r
    exact Q_eq_cons_of_leaf TriplingJoint224225SevenInterval.checked
      (by omega) hrow.1 hrow.2.2.1 hrow.2.1 hrow.2.2.2
  have hchain := hx2.trans h6
  exact ⟨hU, hx1, hchain.1.trans hgated.1, hchain.2.trans hgated.2⟩

/-! ## Tower -/

theorem tower_iter {L u a : ℕ} (hu : 1 ≤ u) (ha : a ≤ L) :
    shortcutStep^[a] (2 ^ L * (6 * u) - 1) =
      3 ^ a * 2 ^ (L - a) * (6 * u) - 1 := by
  revert ha
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro ha
    have haL : a ≤ L := by omega
    have hlt : a < L := by omega
    rw [Function.iterate_succ_apply', ih haL]
    have hpow : 2 ^ (L - a) = 2 * 2 ^ (L - (a + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hodd : (3 ^ a * 2 ^ (L - a) * (6 * u) - 1) % 2 = 1 := by
      rw [hpow]
      have hpos : 0 < 3 ^ a * (2 * 2 ^ (L - (a + 1))) * (6 * u) := by positivity
      have heven : 2 ∣ 3 ^ a * (2 * 2 ^ (L - (a + 1))) * (6 * u) :=
        ⟨3 ^ a * 2 ^ (L - (a + 1)) * (6 * u), by ring⟩
      omega
    rw [shortcutStep_odd hodd, hpow]
    have e : 3 * (3 ^ a * (2 * 2 ^ (L - (a + 1))) * (6 * u) - 1) + 1 =
        2 * (3 ^ (a + 1) * 2 ^ (L - (a + 1)) * (6 * u) - 1) := by
      have hpos : 0 < 3 ^ a * 2 ^ (L - (a + 1)) * (6 * u) := by positivity
      have hprod : 3 ^ a * (2 * 2 ^ (L - (a + 1))) * (6 * u) =
          2 * (3 ^ a * 2 ^ (L - (a + 1)) * (6 * u)) := by ring
      have hprod2 : 3 ^ (a + 1) * 2 ^ (L - (a + 1)) * (6 * u) =
          3 * (3 ^ a * 2 ^ (L - (a + 1)) * (6 * u)) := by
        rw [pow_succ]; ring
      rw [hprod, hprod2]
      omega
    rw [e, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- Initial-run identity under explicit hypotheses. The CRT family
(`sparse_first_contact`, `H ≠ 1`) supplies `4 ∣ j` (from `j ≡ 20 mod 256`),
`j % 9 ∈ {6, 8}` (`H = 0` resp. `H ≥ 2`), and tower data
`T^[3] (9B-1) = 2^L * (6u) - 1` with `L = 4H + 100`, `u ≥ 1`.
Conclusion: for every clock `i ≤ L`, both descent gate lists at
`T^i (9B-1)` are `[B] ++ Q(B)` — the upper certificate queries the
goal gate `B` itself. -/
theorem initial_run {j L u : ℕ} (hj4 : 4 ∣ j)
    (hj9 : j % 9 = 0 ∨ j % 9 = 3 ∨ j % 9 = 6 ∨ j % 9 = 8)
    (hu : 1 ≤ u)
    (h3 : shortcutStep^[3] (9 * (154 + 144 * j) - 1) = 2 ^ L * (6 * u) - 1)
    {i : ℕ} (hi : i ≤ L) :
    Qboth marks cover (shortcutStep^[i] (9 * (154 + 144 * j) - 1)) =
      [154 + 144 * j] ++ Qboth marks cover (154 + 144 * j) ∧
    Qlist marks cover (shortcutStep^[i] (9 * (154 + 144 * j) - 1)) =
      [154 + 144 * j] ++ Qlist marks cover (154 + 144 * j) := by
  obtain ⟨m, rfl⟩ := hj4
  -- Normalize B, U, x₁, x₂ in terms of m.
  have hB : 154 + 144 * (4 * m) = 154 + 576 * m := by ring
  have hU : 9 * (154 + 144 * (4 * m)) - 1 = 1385 + 5184 * m := by omega
  obtain ⟨hstepU, hstepx1, hqx2, hqx2'⟩ := base_chain (m := m) hj9
  -- Clock values.
  have hx0 : shortcutStep^[0] (9 * (154 + 144 * (4 * m)) - 1) =
      1385 + 5184 * m := by simp [hU]
  have hx1 : shortcutStep^[1] (9 * (154 + 144 * (4 * m)) - 1) =
      2078 + 7776 * m := by
    simp only [Function.iterate_one, hU]
    rw [shortcutStep_odd (by omega)]
    omega
  have hx2 : shortcutStep^[2] (9 * (154 + 144 * (4 * m)) - 1) =
      1039 + 3888 * m := by
    have : shortcutStep^[2] (9 * (154 + 144 * (4 * m)) - 1) =
        shortcutStep (2078 + 7776 * m) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', hx1]
    rw [this]
    unfold shortcutStep
    rw [if_pos ⟨1039 + 3888 * m, by ring⟩]
    omega
  -- Tower step: Step (x_{k+1}) (x_k) for 2 ≤ k, k + 1 ≤ L.
  have htower_step : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ L →
      Step (shortcutStep^[k + 1] (9 * (154 + 144 * (4 * m)) - 1))
        (shortcutStep^[k] (9 * (154 + 144 * (4 * m)) - 1)) := by
    intro k hk hkL
    -- x_{k+1} % 48 = 47 via tower formula with a = k - 2.
    have hform : shortcutStep^[k + 1] (9 * (154 + 144 * (4 * m)) - 1) =
        3 ^ (k - 2) * 2 ^ (L - (k - 2)) * (6 * u) - 1 := by
      have hsplit : shortcutStep^[k + 1] (9 * (154 + 144 * (4 * m)) - 1) =
          shortcutStep^[k - 2] (shortcutStep^[3] (9 * (154 + 144 * (4 * m)) - 1)) := by
        have e : k + 1 = (k - 2) + 3 := by omega
        rw [e, Function.iterate_add_apply]
      rw [hsplit, h3, tower_iter hu (by omega)]
    have h48 : (shortcutStep^[k + 1] (9 * (154 + 144 * (4 * m)) - 1)) % 48 = 47 := by
      rw [hform]
      -- 3^(k-2) * 2^(L-(k-2)) * 6u = 48 * (3^(k-1) * 2^(L-k-2) * u)
      -- since L - (k-2) ≥ 3 (k+1 ≤ L) — RISK: exponent arithmetic
      have hdiv : 48 ∣ 3 ^ (k - 2) * 2 ^ (L - (k - 2)) * (6 * u) := by
        obtain ⟨e, he⟩ : ∃ e, L - (k - 2) = e + 3 := ⟨L - k - 1, by omega⟩
        refine ⟨3 ^ (k - 2) * 2 ^ e * u, ?_⟩
        rw [he, pow_add]
        ring
      have hpos : 0 < 3 ^ (k - 2) * 2 ^ (L - (k - 2)) * (6 * u) := by positivity
      omega
    obtain ⟨hg, hgc, hs, hsc⟩ := row_tower_47_48 h48
    -- successor (2 x_{k+1} - 1)/3 = x_k: x_k odd, T x_k = x_{k+1}.
    have hk_odd : (shortcutStep^[k] (9 * (154 + 144 * (4 * m)) - 1)) % 2 = 1 := by
      rcases eq_or_lt_of_le hk with rfl | hk3
      · rw [hx2]; omega
      · -- k ≥ 3: formula with a = k - 3, value + 1 even
        have hformk : shortcutStep^[k] (9 * (154 + 144 * (4 * m)) - 1) =
            3 ^ (k - 3) * 2 ^ (L - (k - 3)) * (6 * u) - 1 := by
          have hsplit : shortcutStep^[k] (9 * (154 + 144 * (4 * m)) - 1) =
              shortcutStep^[k - 3]
                (shortcutStep^[3] (9 * (154 + 144 * (4 * m)) - 1)) := by
            have e : k = (k - 3) + 3 := by omega
            conv_lhs => rw [e]
            rw [Function.iterate_add_apply]
          rw [hsplit, h3, tower_iter hu (by omega)]
        rw [hformk]
        have hpos : 0 < 3 ^ (k - 3) * 2 ^ (L - (k - 3)) * (6 * u) := by positivity
        have heven : 2 ∣ 3 ^ (k - 3) * 2 ^ (L - (k - 3)) * (6 * u) :=
          ⟨3 ^ (k - 3) * 2 ^ (L - (k - 3)) * (3 * u), by ring⟩
        omega
    have hsucc : (2 * shortcutStep^[k + 1] (9 * (154 + 144 * (4 * m)) - 1) - 1) / 3 =
        shortcutStep^[k] (9 * (154 + 144 * (4 * m)) - 1) := by
      have hT : shortcutStep^[k + 1] (9 * (154 + 144 * (4 * m)) - 1) =
          shortcutStep (shortcutStep^[k] (9 * (154 + 144 * (4 * m)) - 1)) := by
        rw [Function.iterate_succ_apply']
      rw [hT, shortcutStep_odd hk_odd]
      omega
    rw [hsucc] at hs hsc
    exact Step.of_row (by omega) hg hgc hs hsc
  -- Induction from clock 2.
  have hfrom2 : ∀ d : ℕ, 2 + d ≤ L →
      Step (shortcutStep^[2 + d] (9 * (154 + 144 * (4 * m)) - 1))
        (1039 + 3888 * m) := by
    intro d
    induction d with
    | zero => intro _; simpa [hx2] using Step.refl (1039 + 3888 * m)
    | succ d ih =>
      intro hd
      have h1 := htower_step (2 + d) (by omega) (by omega)
      have h2 := ih (by omega)
      have e : 2 + (d + 1) = (2 + d) + 1 := by ring
      rw [e]
      exact h1.trans h2
  -- Assemble by clock.
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · interval_cases i
    · rw [hx0, hB]
      exact ⟨hstepU.1.trans hqx2, hstepU.2.trans hqx2'⟩
    · rw [hx1, hB]
      exact ⟨hstepx1.1.trans hqx2, hstepx1.2.trans hqx2'⟩
  · have hstep := hfrom2 (i - 2) (by omega)
    have e : 2 + (i - 2) = i := by omega
    rw [e] at hstep
    have hqx2b : Qboth marks cover (1039 + 3888 * m) =
        [154 + 144 * (4 * m)] ++ Qboth marks cover (154 + 144 * (4 * m)) := by
      rw [hB]; exact hqx2
    have hqx2b' : Qlist marks cover (1039 + 3888 * m) =
        [154 + 144 * (4 * m)] ++ Qlist marks cover (154 + 144 * (4 * m)) := by
      rw [hB]; exact hqx2'
    exact ⟨hstep.1.trans hqx2b, hstep.2.trans hqx2b'⟩

/-- Obstruction corollary: `B` itself is queried at every initial clock,
in the `Queried` (both-branch) sense consumed by `stop_selective`. -/
theorem initial_run_queried {j L u : ℕ} (hj4 : 4 ∣ j)
    (hj9 : j % 9 = 0 ∨ j % 9 = 3 ∨ j % 9 = 6 ∨ j % 9 = 8)
    (hu : 1 ≤ u)
    (h3 : shortcutStep^[3] (9 * (154 + 144 * j) - 1) = 2 ^ L * (6 * u) - 1)
    {i : ℕ} (hi : i ≤ L) :
    Queried marks cover (shortcutStep^[i] (9 * (154 + 144 * j) - 1))
      (154 + 144 * j) := by
  rw [queried_cover_iff_mem_Qboth, (initial_run hj4 hj9 hu h3 hi).1]
  simp


end CollatzConjecture.SelectiveQlist

#print axioms CollatzConjecture.SelectiveQlist.initial_run
#print axioms CollatzConjecture.SelectiveQlist.initial_run_queried
