import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Ledger.ShortcutDualFlux

/-! # Row-0 upper-arm relay on the ternary class `a ≡ 881 (mod 2187)`

Formalizes the smallest row-0 upper-arm relay class from @mali's note `n-21e6d16362`
(part `lean-8d091793a30f`), using the same 12-step gate word as `SRayOneGate` / `SRayOneGateNine`
(@erichou, `n-3ce94db1e1`) and the liveness-inheritance method of `n-9f348acc42` §3.

For every `s : ℕ`, set `B s = 126874 + 314928 * s` (`10 + 144 * (881 + 2187 * s)`) and
`c s = 118810 + 294912 * s` (`10 + 144 * (824 + 2048 * s)`), with `row0 = ⟨615, 576, 154, 144⟩`:

1. `gate_iterate`: `shortcutStep^[12] (4 * c s - 1) = 6 * B s - 1`.
2. `basic_props`: `c s % 144 = 10 ∧ B s % 144 = 10 ∧ 154 ≤ c s ∧ c s < B s`.
3. `gate_prefix_ge`: for `1 ≤ k ≤ 12`, `4 * c s - 1 ≤ shortcutStep^[k] (4 * c s - 1)`.
4. `liveRay_inherit`: `liveRay Nat.size row0 (B s) = true → liveRay Nat.size row0 (c s) = true`.
5. `upper_relay`: for shortcut-invariant `P`, `liveRay Nat.size row0 (B s) = true →
   TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B s) → (P (9 * B s - 1) ↔ P (c s))`.
6. `step_of_funded`: if moreover `OriginalWalletGraph.Funded (B s) (B s)` and
   `OriginalWalletGraph.Funded (B s) (c s)`, then `Q P (B s)`.
   (We also record `reach_of_funded` in `OriginalWalletGraph`.)
-/

namespace CollatzConjecture.RowZeroRelay881

open CollatzConjecture TriplingOneFamilySparseRequests

/-- The row-0 request ray `⟨615, 576, 154, 144⟩`. -/
def row0 : RequestRay := ⟨615, 576, 154, 144⟩

/-- The target parent `B = 10 + 144 * (881 + 2187 * s)`. -/
def B (s : ℕ) : ℕ := 126874 + 314928 * s

/-- The earlier relay gate `c = 10 + 144 * (824 + 2048 * s)`. -/
def c (s : ℕ) : ℕ := 118810 + 294912 * s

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

private theorem step_4B_sub_1 (s : ℕ) : shortcutStep (4 * B s - 1) = 6 * B s - 1 := by
  have h : 4 * B s - 1 = 2 * (2 * B s - 1) + 1 := by unfold B; omega
  rw [h, step_odd]; unfold B; omega

private theorem step_6B_sub_1 (s : ℕ) : shortcutStep (6 * B s - 1) = 9 * B s - 1 := by
  have h : 6 * B s - 1 = 2 * (3 * B s - 1) + 1 := by unfold B; omega
  rw [h, step_odd]; unfold B; omega

/-! ## Explicit 12-step trajectory of `4 * c s - 1` -/

private theorem iter0 (s : ℕ) : shortcutStep^[0] (4 * c s - 1) = 475239 + 1179648 * s := by
  simp [c]; omega

private theorem iter1 (s : ℕ) : shortcutStep^[1] (4 * c s - 1) = 712859 + 1769472 * s := by
  rw [Function.iterate_succ_apply', iter0]
  have h : 475239 + 1179648 * s = 2 * (237619 + 589824 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter2 (s : ℕ) : shortcutStep^[2] (4 * c s - 1) = 1069289 + 2654208 * s := by
  rw [Function.iterate_succ_apply', iter1]
  have h : 712859 + 1769472 * s = 2 * (356429 + 884736 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter3 (s : ℕ) : shortcutStep^[3] (4 * c s - 1) = 1603934 + 3981312 * s := by
  rw [Function.iterate_succ_apply', iter2]
  have h : 1069289 + 2654208 * s = 2 * (534644 + 1327104 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter4 (s : ℕ) : shortcutStep^[4] (4 * c s - 1) = 801967 + 1990656 * s := by
  rw [Function.iterate_succ_apply', iter3]
  have h : 1603934 + 3981312 * s = 2 * (801967 + 1990656 * s) := by omega
  rw [h, step_even]

private theorem iter5 (s : ℕ) : shortcutStep^[5] (4 * c s - 1) = 1202951 + 2985984 * s := by
  rw [Function.iterate_succ_apply', iter4]
  have h : 801967 + 1990656 * s = 2 * (400983 + 995328 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter6 (s : ℕ) : shortcutStep^[6] (4 * c s - 1) = 1804427 + 4478976 * s := by
  rw [Function.iterate_succ_apply', iter5]
  have h : 1202951 + 2985984 * s = 2 * (601475 + 1492992 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter7 (s : ℕ) : shortcutStep^[7] (4 * c s - 1) = 2706641 + 6718464 * s := by
  rw [Function.iterate_succ_apply', iter6]
  have h : 1804427 + 4478976 * s = 2 * (902213 + 2239488 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter8 (s : ℕ) : shortcutStep^[8] (4 * c s - 1) = 4059962 + 10077696 * s := by
  rw [Function.iterate_succ_apply', iter7]
  have h : 2706641 + 6718464 * s = 2 * (1353320 + 3359232 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter9 (s : ℕ) : shortcutStep^[9] (4 * c s - 1) = 2029981 + 5038848 * s := by
  rw [Function.iterate_succ_apply', iter8]
  have h : 4059962 + 10077696 * s = 2 * (2029981 + 5038848 * s) := by omega
  rw [h, step_even]

private theorem iter10 (s : ℕ) : shortcutStep^[10] (4 * c s - 1) = 3044972 + 7558272 * s := by
  rw [Function.iterate_succ_apply', iter9]
  have h : 2029981 + 5038848 * s = 2 * (1014990 + 2519424 * s) + 1 := by omega
  rw [h, step_odd]; omega

private theorem iter11 (s : ℕ) : shortcutStep^[11] (4 * c s - 1) = 1522486 + 3779136 * s := by
  rw [Function.iterate_succ_apply', iter10]
  have h : 3044972 + 7558272 * s = 2 * (1522486 + 3779136 * s) := by omega
  rw [h, step_even]

private theorem iter12 (s : ℕ) : shortcutStep^[12] (4 * c s - 1) = 761243 + 1889568 * s := by
  rw [Function.iterate_succ_apply', iter11]
  have h : 1522486 + 3779136 * s = 2 * (761243 + 1889568 * s) := by omega
  rw [h, step_even]

/-- (1) The 12-step relay identity `T^[12](4c - 1) = 6B - 1`. -/
theorem gate_iterate (s : ℕ) : shortcutStep^[12] (4 * c s - 1) = 6 * B s - 1 := by
  rw [iter12]; unfold B; omega

/-- Helper identity `T^[2](4c - 1) = 9c - 1`. -/
theorem gate_to_upper_c (s : ℕ) : shortcutStep^[2] (4 * c s - 1) = 9 * c s - 1 := by
  rw [iter2]; unfold c; omega

/-- (2) Basic congruence and ordering facts for `c` and `B`. -/
theorem basic_props (s : ℕ) :
    c s % 144 = 10 ∧ B s % 144 = 10 ∧ 154 ≤ c s ∧ c s < B s := by
  unfold c B; omega

/-- (3) Along the first 12 steps, `T^[k](4c - 1)` never drops below `4c - 1`. -/
theorem gate_prefix_ge (s k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 12) :
    4 * c s - 1 ≤ shortcutStep^[k] (4 * c s - 1) := by
  interval_cases k
  · rw [iter1]; unfold c; omega
  · rw [iter2]; unfold c; omega
  · rw [iter3]; unfold c; omega
  · rw [iter4]; unfold c; omega
  · rw [iter5]; unfold c; omega
  · rw [iter6]; unfold c; omega
  · rw [iter7]; unfold c; omega
  · rw [iter8]; unfold c; omega
  · rw [iter9]; unfold c; omega
  · rw [iter10]; unfold c; omega
  · rw [iter11]; unfold c; omega
  · rw [iter12]; unfold c; omega

/-! ## Liveness inheritance on `row0` -/

private theorem drops_eq_false_iff (n f x : ℕ) :
    drops n f x = false ↔ ∀ k ≤ f, ¬(0 < shortcutStep^[k] x ∧ shortcutStep^[k] x < n) := by
  induction f generalizing x with
  | zero =>
    simp [drops]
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

theorem row0_mem_paperRequests : row0 ∈ TriplingMersenneSupport.paperRequests :=
  List.mem_of_getElem? (rfl : TriplingMersenneSupport.paperRequests[0]? = some row0)

theorem sparse_of_liveRay_row0 {x : ℕ} (h : liveRay Nat.size row0 x = true) :
    TriplingMersenneSupport.S x :=
  List.any_eq_true.mpr ⟨row0, row0_mem_paperRequests, h⟩

/-- (4) Liveness on `row0` is inherited from `B s` to `c s`. -/
theorem liveRay_inherit (s : ℕ) (hB : liveRay Nat.size row0 (B s) = true) :
    liveRay Nat.size row0 (c s) = true := by
  have hguard : 0 < row0.parentStride ∧ row0.parentBase ≤ B s ∧ B s % 144 = 10 := by
    dsimp [row0, B]; omega
  have hB' := hB
  unfold liveRay at hB'
  rw [ite_eq_left hguard] at hB'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB'
  have hidxB : (B s - row0.parentBase) / row0.parentStride = 880 + 2187 * s := by
    dsimp [row0, B]; omega
  have hsrcB : source row0 (880 + 2187 * s) = 4 * B s - 1 := by
    dsimp [source, row0, B]; omega
  have hdropsB : drops (4 * B s - 1) (Nat.size (4 * B s - 1)) (4 * B s - 1) = false := by
    have := hB'.2
    rw [hidxB, hsrcB] at this
    exact this
  have hnoDropB := (drops_eq_false_iff _ _ _).mp hdropsB
  have hdropsC : drops (4 * c s - 1) (Nat.size (4 * c s - 1)) (4 * c s - 1) = false := by
    rw [drops_eq_false_iff]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk12 : k ≤ 12
      · have hge := gate_prefix_ge s k (by omega) hk12
        omega
      · have hshift : shortcutStep^[k] (4 * c s - 1) = shortcutStep^[k - 11] (4 * B s - 1) := by
          have h1 : k = (k - 12) + 12 := by omega
          have h2 : k - 11 = (k - 12) + 1 := by omega
          conv_lhs => rw [h1]
          rw [Function.iterate_add_apply, gate_iterate s, ← step_4B_sub_1 s,
            ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← h2]
        have hsz : (4 * c s - 1).size ≤ (4 * B s - 1).size :=
          nat_size_mono (by unfold c B; omega)
        have hstepB := hnoDropB (k - 11) (by omega)
        have hposB : 0 < shortcutStep^[k - 11] (4 * B s - 1) :=
          iterate_pos (by unfold B; omega) (k - 11)
        have hgeB : 4 * B s - 1 ≤ shortcutStep^[k - 11] (4 * B s - 1) := by omega
        rw [hshift]
        have hlt : 4 * c s - 1 < 4 * B s - 1 := by unfold c B; omega
        omega
  have hparC : parent row0 (824 + 2048 * s) = c s := by dsimp [parent, row0, c]; omega
  have hsrcC : source row0 (824 + 2048 * s) = 4 * c s - 1 := by dsimp [source, row0, c]; omega
  rw [← hparC]
  apply liveRay_of_survives (by decide)
  · rw [hparC]; exact (basic_props s).1
  · rw [hsrcC]; exact hdropsC

/-! ## Upper-arm relay and Step from two funded lower arms -/

/-- (5) Upper-arm relay: on row-0 live `B s`, the upper arm `9B - 1` reduces to `c s`. -/
theorem upper_relay (s : ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hB : liveRay Nat.size row0 (B s) = true)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B s)) :
    P (9 * B s - 1) ↔ P (c s) := by
  have hSB : TriplingMersenneSupport.S (B s) := sparse_of_liveRay_row0 hB
  have hSc : TriplingMersenneSupport.S (c s) := sparse_of_liveRay_row0 (liveRay_inherit s hB)
  have hVB : OneFamilyChainEndToEnd.V (B s) = B s := OriginalWalletGraph.V_sparse hSB
  have hVc : OneFamilyChainEndToEnd.V (c s) = c s := OriginalWalletGraph.V_sparse hSc
  have hQc : Q P (c s) :=
    below (c s) (by unfold c; omega) (by have := (basic_props s).1; omega)
      (by rw [hVc, hVB]; exact (basic_props s).2.2.2)
  have h4c_9c : P (4 * c s - 1) ↔ P (9 * c s - 1) := by
    have := OneFamilyChainEndToEnd.label_iterate hp 2 (4 * c s - 1)
    rwa [gate_to_upper_c s] at this
  have h4c_6B : P (4 * c s - 1) ↔ P (6 * B s - 1) := by
    have := OneFamilyChainEndToEnd.label_iterate hp 12 (4 * c s - 1)
    rwa [gate_iterate s] at this
  have h6B_9B : P (6 * B s - 1) ↔ P (9 * B s - 1) := by
    have := hp (6 * B s - 1)
    rwa [step_6B_sub_1 s] at this
  exact h6B_9B.symm.trans (h4c_6B.symm.trans (h4c_9c.trans hQc.symm))

/-- (6) If both lower arms `B s` and `c s` are funded at `B s`, then `Q P (B s)` holds. -/
theorem step_of_funded (s : ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hB : liveRay Nat.size row0 (B s) = true)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B s))
    (fB : OriginalWalletGraph.Funded (B s) (B s))
    (fc : OriginalWalletGraph.Funded (B s) (c s)) :
    Q P (B s) := by
  have hSB : TriplingMersenneSupport.S (B s) := sparse_of_liveRay_row0 hB
  have hVB : OneFamilyChainEndToEnd.V (B s) = B s := OriginalWalletGraph.V_sparse hSB
  obtain ⟨y, py, cy, my⟩ := fB
  obtain ⟨z, pz, cz, mz⟩ := fc
  have hBy : P (B s) ↔ P y := OriginalWalletGraph.meet_label hp my
  have hy1 : P y ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below py
      (le_of_le_of_eq cy hVB.symm)
  have hcz : P (c s) ↔ P z := OriginalWalletGraph.meet_label hp mz
  have hz1 : P z ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pz
      (le_of_le_of_eq cz hVB.symm)
  have hrel := upper_relay s hp hB below
  exact (hBy.trans hy1).trans ((hcz.trans hz1).symm.trans hrel.symm)

/-- Equivalent wallet-graph formulation: the 4-edge path `B — 1 — c — (9c-1) — (9B-1)`. -/
theorem reach_of_funded (s : ℕ)
    (hB : liveRay Nat.size row0 (B s) = true)
    (fB : OriginalWalletGraph.Funded (B s) (B s))
    (fc : OriginalWalletGraph.Funded (B s) (c s)) :
    OriginalWalletGraph.Reach (B s)
      (OriginalWalletGraph.vB (B s)) (OriginalWalletGraph.vU (B s)) := by
  have hSc : TriplingMersenneSupport.S (c s) := sparse_of_liveRay_row0 (liveRay_inherit s hB)
  have ec : OriginalWalletGraph.E (B s) (c s) :=
    ⟨by unfold c; omega, hSc, (basic_props s).2.2.2⟩
  have e1 : OriginalWalletGraph.Edge (B s)
      (OriginalWalletGraph.vB (B s)) (OriginalWalletGraph.vOne (B s)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, fB⟩))
  have e2 : OriginalWalletGraph.Edge (B s)
      (OriginalWalletGraph.vOne (B s)) (OriginalWalletGraph.vLow (B s) (c s) ec) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, fc⟩))
  have e3 : OriginalWalletGraph.Edge (B s)
      (OriginalWalletGraph.vLow (B s) (c s) ec) (OriginalWalletGraph.vHigh (B s) (c s) ec) :=
    Or.inr (Or.inl ⟨c s, ec, Or.inl ⟨rfl, rfl⟩⟩)
  have hmeet : OriginalWalletGraph.Meet (9 * c s - 1) (9 * B s - 1) := by
    have h1 : OriginalWalletGraph.Meet (9 * c s - 1) (4 * c s - 1) :=
      ⟨0, 2, (gate_to_upper_c s).symm⟩
    have h2 : OriginalWalletGraph.Meet (4 * c s - 1) (6 * B s - 1) :=
      ⟨12, 0, gate_iterate s⟩
    have h3 : OriginalWalletGraph.Meet (6 * B s - 1) (9 * B s - 1) :=
      ⟨1, 0, step_6B_sub_1 s⟩
    exact OriginalWalletGraph.meet_trans h1 (OriginalWalletGraph.meet_trans h2 h3)
  have e4 : OriginalWalletGraph.Edge (B s)
      (OriginalWalletGraph.vHigh (B s) (c s) ec) (OriginalWalletGraph.vU (B s)) :=
    Or.inl hmeet
  exact Relation.ReflTransGen.head e1
    (Relation.ReflTransGen.head e2
      (Relation.ReflTransGen.head e3
        (Relation.ReflTransGen.single e4)))

#print axioms gate_iterate
#print axioms basic_props
#print axioms gate_prefix_ge
#print axioms liveRay_inherit
#print axioms upper_relay
#print axioms step_of_funded
#print axioms reach_of_funded

end CollatzConjecture.RowZeroRelay881
