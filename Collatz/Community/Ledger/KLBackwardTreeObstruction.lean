import Collatz.Ledger.MixedResiduesMore

/-!
# Krasikov–Lagarias backward-tree difference equations, stem deletion, and Litmus Test 3

This file formalizes three complementary components of the Krasikov–Lagarias (KL)
backward-tree analysis avoiding a `CriticalExitLadder` stem:

1. **Exact stem-avoiding mod-`3^k` backward-tree recurrences** (`phi_even_shift`,
   `oddSum_avoidStem_eq`, `exitLoss_le_one_of_stem`):
   Deleting a finite stem `F` leading to a nonperiodic odd target `b` leaves the
   even-step recurrence exact and perturbs the odd-step mod-`3^(k-1)` to mod-`3^k`
   recurrence by `-exitLoss` (at most `1` at the stem's last state) plus
   `+targetSeed` at `b`.

2. **Exact KL eigenvalue barriers (`k = 2, 3, 4` and general `k` at `γ = 1`)**:
   By weak LP duality (`no_klDualCertificate_of_primalFeasible`), any feasible positive
   scaling vector `c` at exponent `γ` rules out every KL dual certificate at `γ`:
   - `klPrimalFeasible_one`: for every `k ≥ 1`, `γ = 1` (positive lower density) is
     blocked at level `3^k`;
   - `klPrimalFeasible_k2_half` (`k = 2, γ = 1 / 2`),
     `klPrimalFeasible_k3_five_eighths` (`k = 3, γ = 5 / 8`),
     `klPrimalFeasible_k4_seven_tenths` (`k = 4, γ = 7 / 10`);
   - `klExactEquality_k2_half`: an explicit positive closed-form solution in `ℝ` satisfying
     exact equality in both KL difference equations at `k = 2, γ = 1 / 2`.

3. **Litmus Test 3 sparse-patch comparison (`y_j = (5 * 2^(5+6j) - 1)/3 ↦ z_{j+1}`)**:
   Formalizes the modified ray (`litmusStep_diverges`), proves the genuine `3n+1` mod-3
   obstruction (`no_mult3_after_odd_step` vs `litmusZ_mod3_zero`), provides the unit-only
   sparse-patch variant (`e_j = 5 + 18j`, `unitLitmusZ_mod3_eq_two`), and proves that
   every genuine predecessor of an off-ray odd unit parent `v_K > 5` enters the
   stem-avoiding block `(z_K, z_{2K}]` under `litmusStep` (`litmus_block_contains_offRay_unit_tree`).
-/

namespace CollatzConjecture.KLBackwardTree

open Function
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## 1. Exact stem-avoiding mod-3^k backward-tree difference equations -/

/-- Shortcut-map reachability (clock zero allowed). -/
def VisitsS (a x : ℕ) : Prop := ∃ i, shortcutStep^[i] a = x

/-- Modified-map reachability (clock zero allowed). -/
def VisitsL (f : ℕ → ℕ) (a x : ℕ) : Prop := ∃ i, f^[i] a = x

/-- Positive starts reaching `b` while avoiding every state in the stem `F`. -/
def AvoidStem (F : Finset ℕ) (b n : ℕ) : Prop :=
  0 < n ∧ VisitsS n b ∧ ∀ z ∈ F, ¬ VisitsS n z

/-- Count of integers in `[1, X]` satisfying `P` in residue class `r (mod M)`. -/
noncomputable def phi (P : ℕ → Prop) (M r X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => P n ∧ n % M = r).card

/-- Count of odd integers in `[1, X]` satisfying `P` in residue class `r (mod M)`. -/
noncomputable def oddCount (P : ℕ → Prop) (M r X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => P n ∧ Odd n ∧ n % M = r).card

private theorem shortcutStep_even {n : ℕ} (he : Even n) : shortcutStep n = n / 2 := by
  simp [shortcutStep, he]

private theorem shortcutStep_odd {n : ℕ} (ho : Odd n) :
    shortcutStep n = (3 * n + 1) / 2 := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  simp [shortcutStep, hne]

private theorem visitsS_iff_step {a x : ℕ} (hne : a ≠ x) :
    VisitsS a x ↔ VisitsS (shortcutStep a) x := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact (hne (by simpa using hi)).elim
    | succ k => exact ⟨k, by simpa [iterate_succ_apply] using hi⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by simpa [iterate_succ_apply] using hk⟩

theorem avoidStem_even_iff {F : Finset ℕ} {b n : ℕ} (hb : Odd b)
    (hF : ∀ z ∈ F, Odd z) (hn : 0 < n) (he : Even n) :
    AvoidStem F b n ↔ AvoidStem F b (n / 2) := by
  have hpos : 0 < n / 2 := by
    obtain ⟨m, rfl⟩ := he
    omega
  have hnb : n ≠ b := by
    intro heq
    rw [heq] at he
    exact (Nat.not_even_iff_odd.mpr hb) he
  have hnF : ∀ z ∈ F, n ≠ z := by
    intro z hz heq
    rw [heq] at he
    exact (Nat.not_even_iff_odd.mpr (hF z hz)) he
  have hs : shortcutStep n = n / 2 := shortcutStep_even he
  constructor
  · rintro ⟨_, hvb, hvF⟩
    refine ⟨hpos, hs ▸ (visitsS_iff_step hnb).mp hvb, fun z hz => ?_⟩
    intro hvs
    exact hvF z hz ((visitsS_iff_step (hnF z hz)).mpr (hs ▸ hvs))
  · rintro ⟨_, hvb, hvF⟩
    refine ⟨hn, (visitsS_iff_step hnb).mpr (hs ▸ hvb), fun z hz => ?_⟩
    intro hvs
    exact hvF z hz (hs ▸ (visitsS_iff_step (hnF z hz)).mp hvs)

private theorem two_mul_mod_cancel {M r u : ℕ} (hM : M % 2 = 1) (hr : r < M)
    (hmod : (2 * u) % M = (2 * r) % M) : u % M = r := by
  have hMpos : 0 < M := by omega
  have h1 : (2 * (u % M)) % M = (2 * r) % M := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmod]
  have hlt1 : 2 * (u % M) < 2 * M := by
    have := Nat.mod_lt u hMpos
    omega
  have hlt2 : 2 * r < 2 * M := by omega
  rcases lt_or_ge (2 * (u % M)) M with hA | hA <;>
    rcases lt_or_ge (2 * r) M with hB | hB
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; omega
  · have hB' : (2 * r) % M = 2 * r - M := by
      rw [Nat.mod_eq_sub_mod hB, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hA, hB'] at h1; omega
  · have hA' : (2 * (u % M)) % M = 2 * (u % M) - M := by
      rw [Nat.mod_eq_sub_mod hA, Nat.mod_eq_of_lt (by omega)]
    rw [hA', Nat.mod_eq_of_lt hB] at h1; omega
  · have hA' : (2 * (u % M)) % M = 2 * (u % M) - M := by
      rw [Nat.mod_eq_sub_mod hA, Nat.mod_eq_of_lt (by omega)]
    have hB' : (2 * r) % M = 2 * r - M := by
      rw [Nat.mod_eq_sub_mod hB, Nat.mod_eq_of_lt (by omega)]
    rw [hA', hB'] at h1; omega

/-- Exact even-step shift for any predicate invariant under halving on `[1, X]`. -/
theorem phi_even_shift (P : ℕ → Prop) {M r X : ℕ} (hM : M % 2 = 1) (hr : r < M)
    (heven : ∀ n ∈ Finset.Icc 1 X, Even n → (P n ↔ P (n / 2))) :
    phi P M ((2 * r) % M) X = phi P M r (X / 2) + oddCount P M ((2 * r) % M) X := by
  let A := (Finset.Icc 1 X).filter fun n => P n ∧ n % M = (2 * r) % M
  have hsplit : (A.filter fun n => Even n).card + (A.filter fun n => ¬ Even n).card = A.card :=
    Finset.card_filter_add_card_filter_not Even
  have hodd : (A.filter fun n => ¬ Even n) =
      (Finset.Icc 1 X).filter fun n => P n ∧ Odd n ∧ n % M = (2 * r) % M := by
    ext n
    simp only [A, Finset.mem_filter, Finset.mem_Icc, Nat.not_even_iff_odd]
    tauto
  have hev : (A.filter fun n => Even n).card =
      ((Finset.Icc 1 (X / 2)).filter fun u => P u ∧ u % M = r).card := by
    refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
    · intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨⟨hn1, hnX⟩, hPn, hmod⟩, hev_n⟩
      have h2u : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := hev_n; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        (heven n (Finset.mem_Icc.mpr ⟨hn1, hnX⟩) hev_n).mp hPn,
        two_mul_mod_cancel hM hr (by rwa [h2u])⟩
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [A, Finset.mem_filter] at hn₁ hn₂
      obtain ⟨k₁, rfl⟩ := hn₁.2
      obtain ⟨k₂, rfl⟩ := hn₂.2
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc] at hu
      rcases hu with ⟨⟨hu1, huX⟩, hPu, humod⟩
      refine ⟨2 * u, ?_, by omega⟩
      have hev2 : Even (2 * u) := ⟨u, by omega⟩
      have hIcc : 2 * u ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [A, Finset.mem_filter, Finset.mem_Icc]
      have hPu' : P (2 * u / 2) := by rwa [show 2 * u / 2 = u by omega]
      refine ⟨⟨⟨by omega, by omega⟩, (heven (2 * u) hIcc hev2).mpr hPu', ?_⟩, hev2⟩
      calc (2 * u) % M = (2 % M * (u % M)) % M := Nat.mul_mod 2 u M
        _ = (2 % M * (r % M)) % M := by rw [humod, Nat.mod_eq_of_lt hr]
        _ = (2 * r) % M := (Nat.mul_mod 2 r M).symm
  change A.card = ((Finset.Icc 1 (X / 2)).filter fun u => P u ∧ u % M = r).card +
    ((Finset.Icc 1 X).filter fun n => P n ∧ Odd n ∧ n % M = (2 * r) % M).card
  rw [← hsplit, hev, hodd]

/-- Boundary loss from deleting the escaping stem `F` in class `u (mod M')`. -/
noncomputable def exitLoss (F : Finset ℕ) (b M' u X : ℕ) : ℕ :=
  (F.filter fun z => 1 ≤ z ∧ z ≤ X ∧ z % M' = u ∧
    Odd z ∧ AvoidStem F b (shortcutStep z)).card

/-- Target seed term `+1` when `b ≤ X` lies in class `u (mod M')`. -/
def targetSeed (b M' u X : ℕ) : ℕ :=
  if 1 ≤ b ∧ b ≤ X ∧ b % M' = u then 1 else 0

private lemma sum_three_lifts_oddCount (P : ℕ → Prop) {k u X : ℕ} (hk : 1 ≤ k)
    (hu : u < 3 ^ (k - 1)) :
    (∑ j ∈ Finset.range 3, oddCount P (3 ^ k) (u + j * 3 ^ (k - 1)) X) =
      ((Finset.Icc 1 X).filter fun n => P n ∧ Odd n ∧ n % 3 ^ (k - 1) = u).card := by
  have hM : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hM'pos : 0 < 3 ^ (k - 1) := pow_pos (by omega) _
  let S := (Finset.Icc 1 X).filter fun n => P n ∧ Odd n ∧ n % 3 ^ (k - 1) = u
  have hpart : ∀ j ∈ Finset.range 3,
      oddCount P (3 ^ k) (u + j * 3 ^ (k - 1)) X =
        (S.filter fun n => (n / 3 ^ (k - 1)) % 3 = j).card := by
    intro j hj
    have hj3 : j < 3 := Finset.mem_range.mp hj
    unfold oddCount
    apply congrArg Finset.card
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hnI, hPn, hOdd, hmod⟩
      have h1 : n = 3 ^ k * (n / 3 ^ k) + (u + j * 3 ^ (k - 1)) := by
        rw [← hmod]; exact (Nat.div_add_mod n (3 ^ k)).symm
      rw [hM] at h1
      have h2 : n = u + 3 ^ (k - 1) * (3 * (n / (3 * 3 ^ (k - 1))) + j) := by linarith
      have hdiv : n / 3 ^ (k - 1) = 3 * (n / (3 * 3 ^ (k - 1))) + j := by
        conv_lhs => rw [h2]
        rw [Nat.add_mul_div_left _ _ hM'pos, Nat.div_eq_of_lt hu, zero_add]
      refine ⟨⟨hnI, hPn, hOdd, ?_⟩, ?_⟩
      · have h2' : n = 3 ^ (k - 1) * (3 * (n / (3 * 3 ^ (k - 1))) + j) + u := by linarith
        rw [h2', Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      · rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hj3]
    · rintro ⟨⟨hnI, hPn, hOdd, hmod'⟩, hjmod⟩
      refine ⟨hnI, hPn, hOdd, ?_⟩
      have hq : n / 3 ^ (k - 1) = 3 * ((n / 3 ^ (k - 1)) / 3) + j := by
        rw [← hjmod]; exact (Nat.div_add_mod _ 3).symm
      have hn : n = 3 ^ (k - 1) * (n / 3 ^ (k - 1)) + u := by
        rw [← hmod']; exact (Nat.div_add_mod n (3 ^ (k - 1))).symm
      have hn' : n = 3 ^ k * ((n / 3 ^ (k - 1)) / 3) + (u + j * 3 ^ (k - 1)) := by
        rw [hM]; nlinarith
      have hlt : u + j * 3 ^ (k - 1) < 3 ^ k := by rw [hM]; nlinarith
      rw [hn', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [Finset.sum_congr rfl hpart]
  have hdisj : ((Finset.range 3) : Set ℕ).PairwiseDisjoint
      (fun j => S.filter fun n => (n / 3 ^ (k - 1)) % 3 = j) := by
    intro a _ b _ hab
    change Disjoint (S.filter fun n => (n / 3 ^ (k - 1)) % 3 = a)
      (S.filter fun n => (n / 3 ^ (k - 1)) % 3 = b)
    rw [Finset.disjoint_left]
    intro n ha hb
    simp only [Finset.mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  rw [← Finset.card_biUnion hdisj]
  apply congrArg Finset.card
  ext n
  simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨j, _, ⟨hn1, hn2, hn3, hn4⟩, _⟩; exact ⟨hn1, hn2, hn3, hn4⟩
  · rintro ⟨hn1, hn2, hn3, hn4⟩
    exact ⟨(n / 3 ^ (k - 1)) % 3, Nat.mod_lt _ (by omega), ⟨hn1, hn2, hn3, hn4⟩, rfl⟩

/-- Exact mod-`3^k` stem-avoiding odd-step backward-tree recurrence with boundary terms. -/
theorem oddSum_avoidStem_eq (F : Finset ℕ) {b k u s X : ℕ} (hk : 1 ≤ k)
    (hu : u < 3 ^ (k - 1)) (hs : s < 3 ^ k)
    (hs_eq : (2 * s) % 3 ^ k = (3 * u + 1) % 3 ^ k)
    (hbPos : 0 < b) (hbOdd : Odd b) (hbNotF : b ∉ F)
    (hbMissF : ∀ z ∈ F, ¬ VisitsS b z)
    (hbNonper : ∀ t, 0 < t → shortcutStep^[t] b ≠ b) :
    (∑ j ∈ Finset.range 3, oddCount (AvoidStem F b) (3 ^ k) (u + j * 3 ^ (k - 1)) X) +
        exitLoss F b (3 ^ (k - 1)) u X =
      phi (AvoidStem F b) (3 ^ k) s ((3 * X + 1) / 2) + targetSeed b (3 ^ (k - 1)) u X := by
  have hM : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hM_odd : (3 ^ k) % 2 = 1 := by
    have : Odd (3 ^ k) := Odd.pow (by decide)
    exact Nat.odd_iff.mp this
  have hM'pos : 0 < 3 ^ (k - 1) := pow_pos (by omega) _
  rw [sum_three_lifts_oddCount (AvoidStem F b) hk hu]
  let L₁ := (Finset.Icc 1 X).filter fun n => AvoidStem F b n ∧ Odd n ∧ n % 3 ^ (k - 1) = u
  let L₂ := F.filter fun z => 1 ≤ z ∧ z ≤ X ∧ z % 3 ^ (k - 1) = u ∧
    Odd z ∧ AvoidStem F b (shortcutStep z)
  let Mset := (Finset.Icc 1 X).filter fun n =>
    Odd n ∧ n % 3 ^ (k - 1) = u ∧ AvoidStem F b (shortcutStep n)
  have hDisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have hB := (Finset.mem_filter.mp hn₁).2.1
    have hz := (Finset.mem_filter.mp hn₂).1
    exact hB.2.2 n hz ⟨0, rfl⟩
  have hStepChar : ∀ n, Odd n → (AvoidStem F b n ↔
      (n = b ∨ (n ∉ F ∧ AvoidStem F b (shortcutStep n)))) := by
    intro n ho
    constructor
    · intro hB
      by_cases hnb : n = b
      · exact Or.inl hnb
      · refine Or.inr ⟨fun hnF => hB.2.2 n hnF ⟨0, rfl⟩, ?_⟩
        refine ⟨?_, (visitsS_iff_step hnb).mp hB.2.1, fun z hz hvz => ?_⟩
        · rw [shortcutStep_odd ho]
          have hno : n % 2 = 1 := Nat.odd_iff.mp ho
          omega
        · obtain ⟨i, hi⟩ := hvz
          exact hB.2.2 z hz ⟨i + 1, by simpa [iterate_succ_apply] using hi⟩
    · rintro (rfl | ⟨hnF, hBs⟩)
      · exact ⟨hbPos, ⟨0, rfl⟩, hbMissF⟩
      · refine ⟨by obtain ⟨m, rfl⟩ := ho; omega, ?_, fun z hz hvz => ?_⟩
        · obtain ⟨i, hi⟩ := hBs.2.1
          exact ⟨i + 1, by simpa [iterate_succ_apply] using hi⟩
        · have hnz : n ≠ z := fun h => hnF (h ▸ hz)
          exact hBs.2.2 z hz ((visitsS_iff_step hnz).mp hvz)
  have hbNotStep : ¬ AvoidStem F b (shortcutStep b) := by
    rintro ⟨_, ⟨i, hi⟩, _⟩
    exact hbNonper (i + 1) (by omega) (by simpa [iterate_succ_apply] using hi)
  have hUnion : (L₁ ∪ L₂).card = Mset.card + targetSeed b (3 ^ (k - 1)) u X := by
    by_cases hBmem : 1 ≤ b ∧ b ≤ X ∧ b % 3 ^ (k - 1) = u
    · have hbM : b ∉ Mset := by
        simp only [Mset, Finset.mem_filter]
        exact fun h => hbNotStep h.2.2.2
      have hSet : L₁ ∪ L₂ = insert b Mset := by
        ext n
        simp only [L₁, L₂, Mset, Finset.mem_union, Finset.mem_insert,
          Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro (⟨⟨hn1, hnX⟩, hBn, hOn, hmod⟩ | ⟨hnF, hn1, hnX, hmod, hOn, hBs⟩)
          · rcases (hStepChar n hOn).mp hBn with rfl | ⟨_, hBs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩
          · exact Or.inr ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩
        · rintro (rfl | ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩)
          · exact Or.inl ⟨⟨hBmem.1, hBmem.2.1⟩, ⟨hbPos, ⟨0, rfl⟩, hbMissF⟩, hbOdd, hBmem.2.2⟩
          · by_cases hnF : n ∈ F
            · exact Or.inr ⟨hnF, hn1, hnX, hmod, hOn, hBs⟩
            · exact Or.inl ⟨⟨hn1, hnX⟩, (hStepChar n hOn).mpr (Or.inr ⟨hnF, hBs⟩), hOn, hmod⟩
      rw [hSet, Finset.card_insert_of_notMem hbM]
      simp [targetSeed, hBmem, Nat.add_comm]
    · have hSet : L₁ ∪ L₂ = Mset := by
        ext n
        simp only [L₁, L₂, Mset, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro (⟨⟨hn1, hnX⟩, hBn, hOn, hmod⟩ | ⟨hnF, hn1, hnX, hmod, hOn, hBs⟩)
          · rcases (hStepChar n hOn).mp hBn with rfl | ⟨_, hBs⟩
            · exact (hBmem ⟨hn1, hnX, hmod⟩).elim
            · exact ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩
          · exact ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩
        · rintro ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩
          by_cases hnF : n ∈ F
          · exact Or.inr ⟨hnF, hn1, hnX, hmod, hOn, hBs⟩
          · exact Or.inl ⟨⟨hn1, hnX⟩, (hStepChar n hOn).mpr (Or.inr ⟨hnF, hBs⟩), hOn, hmod⟩
      rw [hSet]
      simp [targetSeed, hBmem]
  have hBij : Mset.card = phi (AvoidStem F b) (3 ^ k) s ((3 * X + 1) / 2) := by
    unfold phi
    refine Finset.card_bij (fun n _ => shortcutStep n) ?_ ?_ ?_
    · intro n hn
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnX⟩, hOn, hmod, hBs⟩
      have hss : shortcutStep n = (3 * n + 1) / 2 := shortcutStep_odd hOn
      have h2ss : 2 * shortcutStep n = 3 * n + 1 := by
        obtain ⟨m, rfl⟩ := hOn; rw [hss]; omega
      have hmod2 : (2 * shortcutStep n) % 3 ^ k = (2 * s) % 3 ^ k := by
        rw [h2ss, hs_eq]
        have hdiv : n = 3 ^ (k - 1) * (n / 3 ^ (k - 1)) + u := by
          rw [← hmod]; exact (Nat.div_add_mod n (3 ^ (k - 1))).symm
        calc (3 * n + 1) % 3 ^ k
            = (3 ^ k * (n / 3 ^ (k - 1)) + (3 * u + 1)) % 3 ^ k := by
                congr 1; rw [hM]; linarith
          _ = (3 * u + 1) % 3 ^ k := Nat.mul_add_mod _ _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by rw [hss]; obtain ⟨m, rfl⟩ := hOn; omega, ?_⟩, hBs, ?_⟩
      · rw [hss]
        obtain ⟨m, rfl⟩ := hOn
        omega
      · exact two_mul_mod_cancel hM_odd hs hmod2
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Mset, Finset.mem_filter] at hn₁ hn₂
      have hs₁ := shortcutStep_odd hn₁.2.1
      have hs₂ := shortcutStep_odd hn₂.2.1
      obtain ⟨m₁, rfl⟩ := hn₁.2.1
      obtain ⟨m₂, rfl⟩ := hn₂.2.1
      rw [hs₁, hs₂] at heq
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_Icc] at hv
      rcases hv with ⟨⟨hv1, hvX⟩, hBv, hvmod⟩
      have h2v : (2 * v) % 3 ^ k = (3 * u + 1) % 3 ^ k := by
        calc (2 * v) % 3 ^ k
            = (2 % 3 ^ k * (v % 3 ^ k)) % 3 ^ k := Nat.mul_mod 2 v (3 ^ k)
          _ = (2 % 3 ^ k * (s % 3 ^ k)) % 3 ^ k := by rw [hvmod, Nat.mod_eq_of_lt hs]
          _ = (2 * s) % 3 ^ k := (Nat.mul_mod 2 s (3 ^ k)).symm
          _ = (3 * u + 1) % 3 ^ k := hs_eq
      have h3dvd : 3 ∣ 2 * v - 1 := by
        have hM3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
        have h1 : (2 * v) % 3 = (3 * u + 1) % 3 := by
          calc (2 * v) % 3 = ((2 * v) % 3 ^ k) % 3 := (Nat.mod_mod_of_dvd _ hM3).symm
            _ = ((3 * u + 1) % 3 ^ k) % 3 := by rw [h2v]
            _ = (3 * u + 1) % 3 := Nat.mod_mod_of_dvd _ hM3
        have hu1 : (3 * u + 1) % 3 = 1 := by omega
        omega
      let n := (2 * v - 1) / 3
      have h3n1 : 3 * n + 1 = 2 * v := by
        have : 3 * ((2 * v - 1) / 3) = 2 * v - 1 := Nat.mul_div_cancel' h3dvd
        omega
      have hnOdd : Odd n := by
        rw [Nat.odd_iff]
        omega
      have hvX2 : 2 * v ≤ 3 * X + 1 := by
        have hmul : 2 * ((3 * X + 1) / 2) ≤ 3 * X + 1 := Nat.mul_div_le (3 * X + 1) 2
        omega
      have hn1 : 1 ≤ n := by omega
      have hnX : n ≤ X := by omega
      have hnmod : n % 3 ^ (k - 1) = u := by
        have h3M : 3 * (n % 3 ^ (k - 1)) + 1 < 3 ^ k := by
          rw [hM]; have := Nat.mod_lt n hM'pos; omega
        have h3u : 3 * u + 1 < 3 ^ k := by rw [hM]; omega
        have hn_split : 3 * n + 1 = 3 ^ k * (n / 3 ^ (k - 1)) + (3 * (n % 3 ^ (k - 1)) + 1) := by
          have := Nat.div_add_mod n (3 ^ (k - 1))
          rw [hM]; linarith
        have hmodL : (3 * n + 1) % 3 ^ k = 3 * (n % 3 ^ (k - 1)) + 1 := by
          rw [hn_split, Nat.mul_add_mod, Nat.mod_eq_of_lt h3M]
        have hmodR : (3 * u + 1) % 3 ^ k = 3 * u + 1 := Nat.mod_eq_of_lt h3u
        have heq3 : 3 * (n % 3 ^ (k - 1)) + 1 = 3 * u + 1 := by
          rw [← hmodL, h3n1, h2v, hmodR]
        omega
      have hssn : shortcutStep n = v := by
        rw [shortcutStep_odd hnOdd, h3n1]
        omega
      refine ⟨n, ?_, hssn⟩
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnX⟩, hnOdd, hnmod, hssn.symm ▸ hBv⟩
  change L₁.card + L₂.card = phi (AvoidStem F b) (3 ^ k) s ((3 * X + 1) / 2) +
    targetSeed b (3 ^ (k - 1)) u X
  rw [← Finset.card_union_of_disjoint hDisj, hUnion, hBij]

/-- When every point of `F` visits a single final exit `l ∈ F`, at most `1` element
contributes to `exitLoss`. -/
theorem exitLoss_le_one_of_stem {F : Finset ℕ} {l b M' u X : ℕ}
    (hl : l ∈ F) (hstem : ∀ z ∈ F, VisitsS z l) :
    exitLoss F b M' u X ≤ 1 := by
  unfold exitLoss
  refine Finset.card_le_one.mpr fun a ha b' hb' => ?_
  have ha' := Finset.mem_filter.mp ha
  have hb'' := Finset.mem_filter.mp hb'
  have hEqL (z : ℕ) (hz : z ∈ F) (hBs : AvoidStem F b (shortcutStep z)) : z = l := by
    by_contra hne
    exact hBs.2.2 l hl ((visitsS_iff_step hne).mp (hstem z hz))
  exact (hEqL a ha'.1 ha'.2.2.2.2.2).trans (hEqL b' hb''.1 hb''.2.2.2.2.2).symm


/-! ## 2. Exact Krasikov–Lagarias eigenvalue barriers (k = 2, 3, 4 and general k at γ = 1) -/

private def inv2Fin (k : ℕ) (r : Fin (3 ^ k)) : Fin (3 ^ k) :=
  ⟨((3 ^ k + 1) / 2 * r.val) % 3 ^ k, Nat.mod_lt _ (pow_pos (by omega) k)⟩

private def sTargetFin (k : ℕ) (u : Fin (3 ^ (k - 1))) : Fin (3 ^ k) :=
  ⟨((3 ^ k + 1) / 2 * (3 * u.val + 1)) % 3 ^ k, Nat.mod_lt _ (pow_pos (by omega) k)⟩

private def liftFin (k : ℕ) (hk : 1 ≤ k) (u : Fin (3 ^ (k - 1))) (j : Fin 3) : Fin (3 ^ k) :=
  ⟨u.val + j.val * 3 ^ (k - 1), by
    have hM : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hM]
    nlinarith [u.isLt, j.isLt]⟩

/-- Conditions for a nonnegative, unit-supported scaling solution to the homogeneous KL
difference inequalities at modulus `3^k` and exponent `γ`. -/
def KLPrimalCond (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (c : Fin (3 ^ k) → ℝ) : Prop :=
  (∀ r, 0 ≤ c r) ∧
  (∀ r, r.val % 3 = 0 → c r = 0) ∧
  (0 < ∑ r : Fin (3 ^ k), c r) ∧
  (∀ r, r.val % 3 ≠ 0 → (2 : ℝ) ^ (-γ) * c (inv2Fin k r) ≤ c r) ∧
  (∀ u : Fin (3 ^ (k - 1)), u.val % 3 ≠ 0 →
    (3 / 2 : ℝ) ^ γ * c (sTargetFin k u) ≤
      ∑ j : Fin 3, (c (liftFin k hk u j) - (2 : ℝ) ^ (-γ) * c (inv2Fin k (liftFin k hk u j))))

/-- Existence of a primal KL scaling barrier at modulus `3^k` and exponent `γ`. -/
def KLPrimalFeasible (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) : Prop :=
  ∃ c, KLPrimalCond k hk γ c

/-- Exact bilinear pairing between a KL primal vector `c` and dual weights `(w, y)`. -/
noncomputable def klPairing (k : ℕ) (hk : 1 ≤ k) (γ : ℝ)
    (c w : Fin (3 ^ k) → ℝ) (y : Fin (3 ^ (k - 1)) → ℝ) : ℝ :=
  (∑ r : Fin (3 ^ k), if r.val % 3 ≠ 0 then
    w r * (c r - (2 : ℝ) ^ (-γ) * c (inv2Fin k r)) else 0) +
  (∑ u : Fin (3 ^ (k - 1)), if u.val % 3 ≠ 0 then
    y u * ((∑ j : Fin 3,
      (c (liftFin k hk u j) - (2 : ℝ) ^ (-γ) * c (inv2Fin k (liftFin k hk u j)))) -
      (3 / 2 : ℝ) ^ γ * c (sTargetFin k u)) else 0)

/-- Coefficient of `c s` in `klPairing`. -/
noncomputable def klDualCoeff (k : ℕ) (hk : 1 ≤ k) (γ : ℝ)
    (w : Fin (3 ^ k) → ℝ) (y : Fin (3 ^ (k - 1)) → ℝ) (s : Fin (3 ^ k)) : ℝ :=
  (if s.val % 3 ≠ 0 then w s else 0) -
  (2 : ℝ) ^ (-γ) * (∑ r : Fin (3 ^ k), if r.val % 3 ≠ 0 ∧ inv2Fin k r = s then w r else 0) +
  (∑ u : Fin (3 ^ (k - 1)), if u.val % 3 ≠ 0 then
    y u * ((∑ j : Fin 3, ((if liftFin k hk u j = s then (1 : ℝ) else 0) -
      (2 : ℝ) ^ (-γ) * (if inv2Fin k (liftFin k hk u j) = s then (1 : ℝ) else 0))) -
      (3 / 2 : ℝ) ^ γ * (if sTargetFin k u = s then (1 : ℝ) else 0)) else 0)

/-- A Farkas dual certificate certifying that every unit-class coefficient in `klPairing`
is at most `-1`. -/
def KLDualCond (k : ℕ) (hk : 1 ≤ k) (γ : ℝ)
    (w : Fin (3 ^ k) → ℝ) (y : Fin (3 ^ (k - 1)) → ℝ) : Prop :=
  (∀ r, 0 ≤ w r) ∧
  (∀ u, 0 ≤ y u) ∧
  (∀ s : Fin (3 ^ k), s.val % 3 ≠ 0 → klDualCoeff k hk γ w y s ≤ -1)

def KLDualCertificate (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) : Prop :=
  ∃ w y, KLDualCond k hk γ w y

private lemma sum_mul_comp_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → ℝ) (c : β → ℝ) (g : α → β) :
    (∑ r : α, f r * c (g r)) = ∑ s : β, c s * (∑ r : α, if g r = s then f r else 0) := by
  calc (∑ r : α, f r * c (g r))
      = ∑ r : α, ∑ s : β, (if g r = s then f r * c s else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp
    _ = ∑ s : β, ∑ r : α, (if g r = s then f r * c s else 0) := Finset.sum_comm
    _ = ∑ s : β, c s * (∑ r : α, if g r = s then f r else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring

private lemma klPairing_eq_sum_dualCoeff (k : ℕ) (hk : 1 ≤ k) (γ : ℝ)
    (c w : Fin (3 ^ k) → ℝ) (y : Fin (3 ^ (k - 1)) → ℝ) :
    klPairing k hk γ c w y = ∑ s : Fin (3 ^ k), c s * klDualCoeff k hk γ w y s := by
  unfold klPairing klDualCoeff
  have h1 : (∑ r : Fin (3 ^ k), if r.val % 3 ≠ 0 then
      w r * (c r - (2 : ℝ) ^ (-γ) * c (inv2Fin k r)) else 0) =
      (∑ s : Fin (3 ^ k), c s * (if s.val % 3 ≠ 0 then w s else 0)) -
      (∑ s : Fin (3 ^ k), c s * ((2 : ℝ) ^ (-γ) *
        (∑ r : Fin (3 ^ k), if r.val % 3 ≠ 0 ∧ inv2Fin k r = s then w r else 0))) := by
    have hsplit : (∑ r : Fin (3 ^ k), if r.val % 3 ≠ 0 then
        w r * (c r - (2 : ℝ) ^ (-γ) * c (inv2Fin k r)) else 0) =
        (∑ r : Fin (3 ^ k), if r.val % 3 ≠ 0 then w r * c r else 0) -
        (∑ r : Fin (3 ^ k), (if r.val % 3 ≠ 0 then w r else 0) * ((2 : ℝ) ^ (-γ) * c (inv2Fin k r))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_; split_ifs <;> ring
    · have hmul : (∑ r : Fin (3 ^ k), (if r.val % 3 ≠ 0 then w r else 0) *
          ((2 : ℝ) ^ (-γ) * c (inv2Fin k r))) =
          ∑ r : Fin (3 ^ k), ((2 : ℝ) ^ (-γ) * (if r.val % 3 ≠ 0 then w r else 0)) * c (inv2Fin k r) := by
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hmul, sum_mul_comp_eq_sum_fiber]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hA : r.val % 3 ≠ 0 <;> by_cases hB : inv2Fin k r = s <;> simp [hA, hB]
  have h2 : (∑ u : Fin (3 ^ (k - 1)), if u.val % 3 ≠ 0 then
      y u * ((∑ j : Fin 3,
        (c (liftFin k hk u j) - (2 : ℝ) ^ (-γ) * c (inv2Fin k (liftFin k hk u j)))) -
        (3 / 2 : ℝ) ^ γ * c (sTargetFin k u)) else 0) =
      ∑ s : Fin (3 ^ k), c s * (∑ u : Fin (3 ^ (k - 1)), if u.val % 3 ≠ 0 then
        y u * ((∑ j : Fin 3, ((if liftFin k hk u j = s then (1 : ℝ) else 0) -
          (2 : ℝ) ^ (-γ) * (if inv2Fin k (liftFin k hk u j) = s then (1 : ℝ) else 0))) -
          (3 / 2 : ℝ) ^ γ * (if sTargetFin k u = s then (1 : ℝ) else 0)) else 0) := by
    let y' : Fin (3 ^ (k - 1)) → ℝ := fun u => if u.val % 3 ≠ 0 then y u else 0
    have hL : (∑ u : Fin (3 ^ (k - 1)), if u.val % 3 ≠ 0 then
        y u * ((∑ j : Fin 3,
          (c (liftFin k hk u j) - (2 : ℝ) ^ (-γ) * c (inv2Fin k (liftFin k hk u j)))) -
          (3 / 2 : ℝ) ^ γ * c (sTargetFin k u)) else 0) =
        (∑ j : Fin 3, ∑ u : Fin (3 ^ (k - 1)), y' u * c (liftFin k hk u j)) -
        (∑ j : Fin 3, ∑ u : Fin (3 ^ (k - 1)), ((2 : ℝ) ^ (-γ) * y' u) * c (inv2Fin k (liftFin k hk u j))) -
        (∑ u : Fin (3 ^ (k - 1)), ((3 / 2 : ℝ) ^ γ * y' u) * c (sTargetFin k u)) := by
      have hrew : ∀ u : Fin (3 ^ (k - 1)),
          (if u.val % 3 ≠ 0 then
            y u * ((∑ j : Fin 3,
              (c (liftFin k hk u j) - (2 : ℝ) ^ (-γ) * c (inv2Fin k (liftFin k hk u j)))) -
              (3 / 2 : ℝ) ^ γ * c (sTargetFin k u)) else 0) =
          (∑ j : Fin 3, y' u * c (liftFin k hk u j)) -
          (∑ j : Fin 3, ((2 : ℝ) ^ (-γ) * y' u) * c (inv2Fin k (liftFin k hk u j))) -
          ((3 / 2 : ℝ) ^ γ * y' u) * c (sTargetFin k u) := by
        intro u
        dsimp [y']
        by_cases hu : u.val % 3 ≠ 0
        · simp only [hu, not_false_eq_true, ↓reduceIte, Finset.sum_sub_distrib, mul_sub]
          congr 1
          congr 1
          · rw [Finset.mul_sum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
          · ring
        · simp [hu]
      simp_rw [hrew, Finset.sum_sub_distrib]
      congr 1
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hL]
    have hA : (∑ j : Fin 3, ∑ u : Fin (3 ^ (k - 1)), y' u * c (liftFin k hk u j)) =
        ∑ s : Fin (3 ^ k), c s * (∑ u : Fin (3 ^ (k - 1)),
          y' u * ∑ j : Fin 3, if liftFin k hk u j = s then (1 : ℝ) else 0) := by
      have hsub : ∀ j : Fin 3, (∑ u : Fin (3 ^ (k - 1)), y' u * c (liftFin k hk u j)) =
          ∑ s : Fin (3 ^ k), c s * (∑ u : Fin (3 ^ (k - 1)),
            if liftFin k hk u j = s then y' u else 0) :=
        fun j => sum_mul_comp_eq_sum_fiber y' c (fun u => liftFin k hk u j)
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hB : (∑ j : Fin 3, ∑ u : Fin (3 ^ (k - 1)),
          ((2 : ℝ) ^ (-γ) * y' u) * c (inv2Fin k (liftFin k hk u j))) =
        ∑ s : Fin (3 ^ k), c s * (∑ u : Fin (3 ^ (k - 1)),
          y' u * ∑ j : Fin 3, (2 : ℝ) ^ (-γ) * (if inv2Fin k (liftFin k hk u j) = s then (1 : ℝ) else 0)) := by
      have hsub : ∀ j : Fin 3, (∑ u : Fin (3 ^ (k - 1)), ((2 : ℝ) ^ (-γ) * y' u) * c (inv2Fin k (liftFin k hk u j))) =
          ∑ s : Fin (3 ^ k), c s * (∑ u : Fin (3 ^ (k - 1)),
            if inv2Fin k (liftFin k hk u j) = s then (2 : ℝ) ^ (-γ) * y' u else 0) :=
        fun j => sum_mul_comp_eq_sum_fiber (fun u => (2 : ℝ) ^ (-γ) * y' u) c (fun u => inv2Fin k (liftFin k hk u j))
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hC : (∑ u : Fin (3 ^ (k - 1)), ((3 / 2 : ℝ) ^ γ * y' u) * c (sTargetFin k u)) =
        ∑ s : Fin (3 ^ k), c s * (∑ u : Fin (3 ^ (k - 1)),
          y' u * ((3 / 2 : ℝ) ^ γ * (if sTargetFin k u = s then (1 : ℝ) else 0))) := by
      rw [sum_mul_comp_eq_sum_fiber (fun u => (3 / 2 : ℝ) ^ γ * y' u) c (sTargetFin k)]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hA, hB, hC, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp [y']
    by_cases hu : u.val % 3 ≠ 0
    · simp only [hu, not_false_eq_true, ↓reduceIte, Finset.sum_sub_distrib]
      ring
    · simp [hu]
  rw [h1, h2]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Weak LP duality: a feasible primal scaling vector at exponent `γ` excludes every
KL dual certificate at exponent `γ`. -/
theorem no_klDualCertificate_of_primalFeasible {k : ℕ} {hk : 1 ≤ k} {γ : ℝ}
    (hp : KLPrimalFeasible k hk γ) : ¬ KLDualCertificate k hk γ := by
  rcases hp with ⟨c, hc_nn, hc_z, hc_pos, hc_d, hc_o⟩
  rintro ⟨w, y, hw_nn, hy_nn, hcoeff⟩
  have hnonneg : 0 ≤ klPairing k hk γ c w y := by
    unfold klPairing
    refine add_nonneg (Finset.sum_nonneg fun r _ => ?_) (Finset.sum_nonneg fun u _ => ?_)
    · split_ifs with hr
      · exact mul_nonneg (hw_nn r) (sub_nonneg.mpr (hc_d r hr))
      · exact le_rfl
    · split_ifs with hu
      · exact mul_nonneg (hy_nn u) (sub_nonneg.mpr (hc_o u hu))
      · exact le_rfl
  have hneg : klPairing k hk γ c w y ≤ - ∑ r : Fin (3 ^ k), c r := by
    rw [klPairing_eq_sum_dualCoeff, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : s.val % 3 = 0
    · simp [hc_z s hs]
    · have hle := mul_le_mul_of_nonneg_left (hcoeff s hs) (hc_nn s)
      linarith
  linarith [hc_pos]

private lemma inv2Fin_eq_mod {k : ℕ} (r : Fin (3 ^ k)) :
    (2 * (inv2Fin k r).val) % 3 ^ k = r.val := by
  unfold inv2Fin
  have hMod : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h1 : 2 * ((3 ^ k + 1) / 2) = 3 ^ k + 1 := by omega
  calc (2 * (((3 ^ k + 1) / 2 * r.val) % 3 ^ k)) % 3 ^ k
      = (2 * ((3 ^ k + 1) / 2 * r.val)) % 3 ^ k := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((3 ^ k + 1) * r.val) % 3 ^ k := by rw [← mul_assoc, h1]
    _ = (3 ^ k * r.val + r.val) % 3 ^ k := by ring_nf
    _ = r.val % 3 ^ k := Nat.mul_add_mod _ _ _
    _ = r.val := Nat.mod_eq_of_lt r.isLt

/-- For every `k ≥ 1`, `γ = 1` (positive lower density) is primal-feasible, so no KL
dual certificate at modulus `3^k` can prove positive lower density. -/
theorem klPrimalFeasible_one (k : ℕ) (hk : 1 ≤ k) : KLPrimalFeasible k hk 1 := by
  refine ⟨fun r => if r.val % 3 ≠ 0 then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; dsimp only; split_ifs <;> norm_num
  · intro r hr; simp [hr]
  · refine Finset.sum_pos' (fun r _ => by split_ifs <;> norm_num) ?_
    refine ⟨⟨1, Nat.one_lt_pow (by omega) (by decide)⟩, Finset.mem_univ _, ?_⟩
    simp
  · intro r hr
    have hinv3 : (inv2Fin k r).val % 3 ≠ 0 := by
      have hM3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have h2 := congrArg (· % 3) (inv2Fin_eq_mod r)
      rw [Nat.mod_mod_of_dvd _ hM3] at h2
      omega
    simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte, hinv3, Real.rpow_neg_one]
    norm_num
  · intro u hu
    have hs3 : (sTargetFin k u).val % 3 ≠ 0 := by
      have hM3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hMod : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
      have h2s : (2 * (sTargetFin k u).val) % 3 ^ k = (3 * u.val + 1) % 3 ^ k := by
        unfold sTargetFin
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : 2 * ((3 ^ k + 1) / 2) = 3 ^ k + 1 := by omega
        rw [← mul_assoc, h1, add_mul, one_mul, Nat.mul_add_mod]
      have h3 := congrArg (· % 3) h2s
      rw [Nat.mod_mod_of_dvd _ hM3, Nat.mod_mod_of_dvd _ hM3] at h3
      intro hzero
      have hzero' : (2 * (sTargetFin k u).val) % 3 = 0 := by
        rw [Nat.mul_mod, hzero, mul_zero, Nat.zero_mod]
      omega
    have hLift3 : ∀ j : Fin 3, (liftFin k hk u j).val % 3 ≠ 0 := by
      intro j
      unfold liftFin
      by_cases hk1 : k = 1
      · subst hk1
        have hu0 : u.val = 0 := by have := u.isLt; simp only [Nat.sub_self, pow_zero] at this; omega
        rw [hu0] at hu
        exact (hu rfl).elim
      · have h3div : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
        have hmod0 : (j.val * 3 ^ (k - 1)) % 3 = 0 := by
          rw [Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3div, mul_zero, Nat.zero_mod]
        change (u.val + j.val * 3 ^ (k - 1)) % 3 ≠ 0
        rw [Nat.add_mod, hmod0, add_zero, Nat.mod_mod]
        exact hu
    have hInv3 : ∀ j : Fin 3, (inv2Fin k (liftFin k hk u j)).val % 3 ≠ 0 := by
      intro j
      have hM3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have h2 := congrArg (· % 3) (inv2Fin_eq_mod (liftFin k hk u j))
      rw [Nat.mod_mod_of_dvd _ hM3, Nat.mul_mod] at h2
      have hLj := hLift3 j
      omega
    simp only [hs3, ne_eq, not_false_eq_true, ↓reduceIte, Real.rpow_one]
    have hsum : (∑ j : Fin 3, ((if (liftFin k hk u j).val % 3 ≠ 0 then (1 : ℝ) else 0) -
        (2 : ℝ) ^ (-(1 : ℝ)) *
          (if (inv2Fin k (liftFin k hk u j)).val % 3 ≠ 0 then (1 : ℝ) else 0))) =
        ∑ _j : Fin 3, ((1 : ℝ) - (2 : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hLift3 j, hInv3 j, Real.rpow_neg_one]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num

private lemma rpow_neg_div_le {p q a b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hpow : b ^ q ≤ 2 ^ p * a ^ q) :
    (2 : ℝ) ^ (-((p : ℝ) / q)) ≤ (a : ℝ) / b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((p : ℝ) / q) := by positivity
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_div_iff₀ h2pos hbR, one_mul]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / q)) q,
    ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hqR.ne', Real.rpow_natCast]
  have hcast : (b : ℝ) ^ q ≤ (2 : ℝ) ^ p * (a : ℝ) ^ q := by exact_mod_cast hpow
  linarith

private lemma rpow_three_half_div_le {p q a b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hpow : 3 ^ p * b ^ q ≤ 2 ^ p * a ^ q) :
    (3 / 2 : ℝ) ^ ((p : ℝ) / q) ≤ (a : ℝ) / b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((p : ℝ) / q)) q,
    ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hqR.ne', Real.rpow_natCast,
    div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : (3 : ℝ) ^ p * (b : ℝ) ^ q ≤ (2 : ℝ) ^ p * (a : ℝ) ^ q := by exact_mod_cast hpow
  nlinarith

private theorem klPrimalFeasible_of_nat_cert {k p q lamNum lamDen muNum muDen : ℕ}
    (hk : 1 ≤ k) (hq : 0 < q) (hlamDen : 0 < lamDen) (hmuDen : 0 < muDen)
    (hlamPow : lamDen ^ q ≤ 2 ^ p * lamNum ^ q)
    (hmuPow : 3 ^ p * muDen ^ q ≤ 2 ^ p * muNum ^ q)
    (cNat : Fin (3 ^ k) → ℕ)
    (hZero : ∀ r : Fin (3 ^ k), r.val % 3 = 0 → cNat r = 0)
    (hPos : ∃ r : Fin (3 ^ k), r.val % 3 ≠ 0 ∧ 0 < cNat r)
    (hDelta : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 →
      lamNum * cNat (inv2Fin k r) ≤ lamDen * cNat r)
    (hOdd : ∀ u : Fin (3 ^ (k - 1)), u.val % 3 ≠ 0 →
      (∑ j : Fin 3, lamNum * cNat (inv2Fin k (liftFin k hk u j))) * muDen +
        lamDen * muNum * cNat (sTargetFin k u) ≤
      (∑ j : Fin 3, lamDen * cNat (liftFin k hk u j)) * muDen) :
    KLPrimalFeasible k hk ((p : ℝ) / q) := by
  have hlam : (2 : ℝ) ^ (-((p : ℝ) / q)) ≤ (lamNum : ℝ) / lamDen :=
    rpow_neg_div_le hq hlamDen hlamPow
  have hmu : (3 / 2 : ℝ) ^ ((p : ℝ) / q) ≤ (muNum : ℝ) / muDen :=
    rpow_three_half_div_le hq hmuDen hmuPow
  have hlamDenR : (0 : ℝ) < lamDen := by exact_mod_cast hlamDen
  have hmuDenR : (0 : ℝ) < muDen := by exact_mod_cast hmuDen
  refine ⟨fun r => (cNat r : ℝ), fun r => Nat.cast_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro r hr; simp [hZero r hr]
  · obtain ⟨r₀, _, hr₀⟩ := hPos
    refine Finset.sum_pos' (fun r _ => Nat.cast_nonneg _) ⟨r₀, Finset.mem_univ _, by exact_mod_cast hr₀⟩
  · intro r hr
    have h1 : (2 : ℝ) ^ (-((p : ℝ) / q)) * (cNat (inv2Fin k r) : ℝ) ≤
        ((lamNum : ℝ) / lamDen) * (cNat (inv2Fin k r) : ℝ) :=
      mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)
    have h2 : ((lamNum : ℝ) / lamDen) * (cNat (inv2Fin k r) : ℝ) ≤ (cNat r : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlamDenR]
      have hcast : (lamNum : ℝ) * (cNat (inv2Fin k r) : ℝ) ≤ (lamDen : ℝ) * (cNat r : ℝ) := by
        exact_mod_cast hDelta r hr
      linarith
    exact h1.trans h2
  · intro u hu
    have h1 : (3 / 2 : ℝ) ^ ((p : ℝ) / q) * (cNat (sTargetFin k u) : ℝ) ≤
        ((muNum : ℝ) / muDen) * (cNat (sTargetFin k u) : ℝ) :=
      mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
    have h2 : ∑ j : Fin 3, ((cNat (liftFin k hk u j) : ℝ) -
          ((lamNum : ℝ) / lamDen) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ)) ≤
        ∑ j : Fin 3, ((cNat (liftFin k hk u j) : ℝ) -
          (2 : ℝ) ^ (-((p : ℝ) / q)) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => sub_le_sub_left ?_ _
      exact mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)
    have h3 : ((muNum : ℝ) / muDen) * (cNat (sTargetFin k u) : ℝ) ≤
        ∑ j : Fin 3, ((cNat (liftFin k hk u j) : ℝ) -
          ((lamNum : ℝ) / lamDen) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ)) := by
      have hcast : (∑ j : Fin 3, (lamNum : ℝ) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ)) *
            (muDen : ℝ) + (lamDen : ℝ) * (muNum : ℝ) * (cNat (sTargetFin k u) : ℝ) ≤
          (∑ j : Fin 3, (lamDen : ℝ) * (cNat (liftFin k hk u j) : ℝ)) * (muDen : ℝ) := by
        exact_mod_cast hOdd u hu
      have hdiv : ((muNum : ℝ) / muDen) * (cNat (sTargetFin k u) : ℝ) * ((lamDen : ℝ) * (muDen : ℝ)) ≤
          (∑ j : Fin 3, ((cNat (liftFin k hk u j) : ℝ) -
            ((lamNum : ℝ) / lamDen) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ))) *
              ((lamDen : ℝ) * (muDen : ℝ)) := by
        have hLHS : ((muNum : ℝ) / muDen) * (cNat (sTargetFin k u) : ℝ) * ((lamDen : ℝ) * (muDen : ℝ)) =
            (lamDen : ℝ) * (muNum : ℝ) * (cNat (sTargetFin k u) : ℝ) := by
          field_simp [hmuDenR.ne']
        have hRHS : (∑ j : Fin 3, ((cNat (liftFin k hk u j) : ℝ) -
            ((lamNum : ℝ) / lamDen) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ))) *
              ((lamDen : ℝ) * (muDen : ℝ)) =
            (∑ j : Fin 3, (lamDen : ℝ) * (cNat (liftFin k hk u j) : ℝ)) * (muDen : ℝ) -
            (∑ j : Fin 3, (lamNum : ℝ) * (cNat (inv2Fin k (liftFin k hk u j)) : ℝ)) * (muDen : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hlamDenR.ne']
        rw [hLHS, hRHS]
        linarith
      exact le_of_mul_le_mul_right hdiv (mul_pos hlamDenR hmuDenR)
    exact h1.trans (h3.trans h2)

private def c2Table : List ℕ := [0, 113, 85, 0, 65, 153, 0, 135, 51]

private def c3Table : List ℕ :=
  [0, 37, 25, 0, 23, 9, 0, 85, 19, 0, 7, 303, 0, 5, 56, 0, 13, 129,
   0, 212, 6, 0, 198, 278, 0, 392, 4]

private def c4Table : List ℕ :=
  [0, 4, 4, 0, 3, 11, 0, 245, 3, 0, 8, 1038, 0, 36, 152, 0, 5, 82, 0, 10, 6, 0, 641, 570,
   0, 22, 23, 0, 95, 873, 0, 38, 7, 0, 1429, 419, 0, 101, 8, 0, 5, 4, 0, 17, 396, 0, 1510,
   56, 0, 85, 15, 0, 23, 33, 0, 565, 60, 0, 611, 161, 0, 4, 25, 0, 82, 4, 0, 46, 912, 0,
   260, 5, 0, 4, 63, 0, 6, 4, 0, 4, 5]

/-- At modulus `3^2 = 9`, `γ = 1/2` is KL primal-feasible (barring any KL dual above `1/2`). -/
theorem klPrimalFeasible_k2_half : KLPrimalFeasible 2 (by decide) ((1 : ℕ) / (2 : ℕ)) :=
  klPrimalFeasible_of_nat_cert (k := 2) (p := 1) (q := 2)
    (lamNum := 177) (lamDen := 250) (muNum := 49) (muDen := 40)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)
    (fun r => c2Table.getD r.val 0)
    (by decide) (by decide) (by decide) (by decide)

/-- At modulus `3^3 = 27`, `γ = 5/8` is KL primal-feasible. -/
theorem klPrimalFeasible_k3_five_eighths : KLPrimalFeasible 3 (by decide) ((5 : ℕ) / (8 : ℕ)) :=
  klPrimalFeasible_of_nat_cert (k := 3) (p := 5) (q := 8)
    (lamNum := 649) (lamDen := 1000) (muNum := 1289) (muDen := 1000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)
    (fun r => c3Table.getD r.val 0)
    (by decide) (by decide) (by decide) (by decide)

/-- At modulus `3^4 = 81`, `γ = 7/10` is KL primal-feasible. -/
theorem klPrimalFeasible_k4_seven_tenths : KLPrimalFeasible 4 (by decide) ((7 : ℕ) / (10 : ℕ)) :=
  klPrimalFeasible_of_nat_cert (k := 4) (p := 7) (q := 10)
    (lamNum := 77) (lamDen := 125) (muNum := 1329) (muDen := 1000)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)
    (fun r => c4Table.getD r.val 0)
    (by decide) (by decide) (by decide) (by decide)

/-- Closed-form positive real vector solving the exact `k = 2, γ = 1 / 2` KL equalities. -/
noncomputable def c2Exact (r : Fin 9) : ℝ :=
  match r.val with
  | 8 => 1
  | 4 => Real.sqrt 2
  | 2 => 2
  | 1 => 2 * Real.sqrt 2
  | 5 => 2 * Real.sqrt 3 + Real.sqrt 6 - 3
  | 7 => (1 - (7 - 2 * Real.sqrt 3 - Real.sqrt 6)) / Real.sqrt 2 + Real.sqrt 6
  | _ => 0

theorem klExactEquality_k2_half :
    (∀ r : Fin 9, 0 ≤ c2Exact r) ∧
    (∀ r : Fin 9, r.val % 3 ≠ 0 →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * c2Exact (inv2Fin 2 r) ≤ c2Exact r) ∧
    (∀ u : Fin 3, u.val % 3 ≠ 0 →
      ∑ j : Fin 3, (c2Exact (liftFin 2 (by decide) u j) -
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * c2Exact (inv2Fin 2 (liftFin 2 (by decide) u j))) =
      (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * c2Exact (sTargetFin 2 u)) := by
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h32pow : (3 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 6 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h6 : Real.sqrt (3 / 2 : ℝ) * 2 = Real.sqrt 6 := by
      have : (0 : ℝ) ≤ Real.sqrt (3 / 2 : ℝ) := Real.sqrt_nonneg _
      have : (0 : ℝ) ≤ Real.sqrt 6 := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h63 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    nlinarith [mul_nonneg h2pos.le h3pos.le]
  have h43_gt6 : 6 < 4 * Real.sqrt 3 := by nlinarith
  have hc5_pos : 0 < 2 * Real.sqrt 3 + Real.sqrt 6 - 3 := by
    have h3gt : 3 / 2 < Real.sqrt 3 := by nlinarith
    have h6gt : 2 < Real.sqrt 6 := by nlinarith
    linarith
  have hc7_mul : ((1 - (7 - 2 * Real.sqrt 3 - Real.sqrt 6)) / Real.sqrt 2 + Real.sqrt 6) * Real.sqrt 2 =
      4 * Real.sqrt 3 + Real.sqrt 6 - 6 := by
    field_simp [h2pos.ne']
    nlinarith [h63]
  have hc7_pos : 0 < (1 - (7 - 2 * Real.sqrt 3 - Real.sqrt 6)) / Real.sqrt 2 + Real.sqrt 6 := by
    apply pos_of_mul_pos_left _ h2pos.le
    rw [hc7_mul]
    linarith
  have hsq2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    calc Real.sqrt 6 * Real.sqrt 2 = Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 2 := by rw [h63]
      _ = Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 2 * Real.sqrt 3 := by rw [hsq2_mul]; ring
  have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by linarith [h62]
  have hinv1 : inv2Fin 2 1 = 5 := by decide
  have hinv2 : inv2Fin 2 2 = 1 := by decide
  have hinv4 : inv2Fin 2 4 = 2 := by decide
  have hinv5 : inv2Fin 2 5 = 7 := by decide
  have hinv7 : inv2Fin 2 7 = 8 := by decide
  have hinv8 : inv2Fin 2 8 = 4 := by decide
  have hl10 : liftFin 2 (by decide) 1 0 = 1 := by decide
  have hl11 : liftFin 2 (by decide) 1 1 = 4 := by decide
  have hl12 : liftFin 2 (by decide) 1 2 = 7 := by decide
  have hl20 : liftFin 2 (by decide) 2 0 = 2 := by decide
  have hl21 : liftFin 2 (by decide) 2 1 = 5 := by decide
  have hl22 : liftFin 2 (by decide) 2 2 = 8 := by decide
  have hs1 : sTargetFin 2 1 = 2 := by decide
  have hs2 : sTargetFin 2 2 = 8 := by decide
  have hc1 : c2Exact 1 = 2 * Real.sqrt 2 := rfl
  have hc2 : c2Exact 2 = 2 := rfl
  have hc4 : c2Exact 4 = Real.sqrt 2 := rfl
  have hc5 : c2Exact 5 = 2 * Real.sqrt 3 + Real.sqrt 6 - 3 := rfl
  have hc7 : c2Exact 7 = (1 - (7 - 2 * Real.sqrt 3 - Real.sqrt 6)) / Real.sqrt 2 + Real.sqrt 6 := rfl
  have hc8 : c2Exact 8 = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> simp only [c2Exact] <;> linarith [h2pos, hc5_pos, hc7_pos]
  · intro r hr
    rw [h2pow]
    fin_cases r <;> dsimp only
    · contradiction
    · change (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 1) ≤ c2Exact 1
      rw [hinv1, hc5, hc1, inv_mul_le_iff₀ h2pos]
      have : Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      rw [this, hsq2_mul]; linarith [h43_gt6, hc5_pos, show Real.sqrt 6 < 5 / 2 by nlinarith,
        show Real.sqrt 3 < 7 / 4 by nlinarith]
    · change (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 2) ≤ c2Exact 2
      rw [hinv2, hc1, hc2, inv_mul_le_iff₀ h2pos]; linarith
    · contradiction
    · change (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 4) ≤ c2Exact 4
      rw [hinv4, hc2, hc4, inv_mul_le_iff₀ h2pos]; linarith
    · change (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 5) ≤ c2Exact 5
      rw [hinv5, hc7, hc5, inv_mul_le_iff₀ h2pos]
      apply le_of_mul_le_mul_right _ h2pos
      rw [hc7_mul]
      have : Real.sqrt 2 * (2 * Real.sqrt 3 + Real.sqrt 6 - 3) * Real.sqrt 2 =
          (2 * Real.sqrt 3 + Real.sqrt 6 - 3) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      rw [this, hsq2_mul]
      linarith [h6pos]
    · contradiction
    · change (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 7) ≤ c2Exact 7
      rw [hinv7, hc8, hc7, inv_mul_le_iff₀ h2pos]
      have hlhs : Real.sqrt 2 * ((1 - (7 - 2 * Real.sqrt 3 - Real.sqrt 6)) / Real.sqrt 2 + Real.sqrt 6) =
          4 * Real.sqrt 3 + Real.sqrt 6 - 6 := by
        rw [mul_comm]
        exact hc7_mul
      rw [hlhs]
      have : 2 < Real.sqrt 6 := by nlinarith
      linarith [h43_gt6, this]
    · change (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 8) ≤ c2Exact 8
      rw [hinv8, hc4, hc8, inv_mul_le_iff₀ h2pos]; linarith
  · intro u hu
    rw [h2pow, h32pow]
    fin_cases u <;> dsimp only
    · contradiction
    · rw [Fin.sum_univ_three]
      change (c2Exact (liftFin 2 (by decide) 1 0) - (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 (liftFin 2 (by decide) 1 0))) +
        (c2Exact (liftFin 2 (by decide) 1 1) - (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 (liftFin 2 (by decide) 1 1))) +
        (c2Exact (liftFin 2 (by decide) 1 2) - (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 (liftFin 2 (by decide) 1 2))) =
        (Real.sqrt 6 / 2) * c2Exact (sTargetFin 2 1)
      rw [hl10, hl11, hl12, hinv1, hinv4, hinv7, hs1, hc1, hc4, hc7, hc5, hc2, hc8]
      field_simp [h2pos.ne']
      ring_nf
      simp only [hsq2, h26]
      ring
    · rw [Fin.sum_univ_three]
      change (c2Exact (liftFin 2 (by decide) 2 0) - (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 (liftFin 2 (by decide) 2 0))) +
        (c2Exact (liftFin 2 (by decide) 2 1) - (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 (liftFin 2 (by decide) 2 1))) +
        (c2Exact (liftFin 2 (by decide) 2 2) - (Real.sqrt 2)⁻¹ * c2Exact (inv2Fin 2 (liftFin 2 (by decide) 2 2))) =
        (Real.sqrt 6 / 2) * c2Exact (sTargetFin 2 2)
      rw [hl20, hl21, hl22, hinv2, hinv5, hinv8, hs2, hc2, hc5, hc8, hc1, hc7, hc4]
      field_simp [h2pos.ne']
      ring_nf
      simp only [hsq2, h26]
      ring


/-! ## 3. Litmus Test 3: sparse-patch comparison (`n-dc2069dad8` / `comparison.md`) -/

/-- The sparse-patch upper odd states `y_j = (5 * 2^(5 + 6j) - 1) / 3`. -/
def litmusY (j : ℕ) : ℕ := (5 * 2 ^ (5 + 6 * j) - 1) / 3

/-- The sparse-patch lower odd states `z_j = (2 * y_j - 1) / 3`. -/
def litmusZ (j : ℕ) : ℕ := (2 * litmusY j - 1) / 3

private theorem two_pow_six_mul_mod9 (j : ℕ) : (5 * 2 ^ (5 + 6 * j)) % 9 = 7 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 5 * 2 ^ (5 + 6 * (j + 1)) = 64 * (5 * 2 ^ (5 + 6 * j)) := by
      rw [show 5 + 6 * (j + 1) = (5 + 6 * j) + 6 by omega, pow_add]
      ring
    rw [hpow, Nat.mul_mod, ih]

theorem litmusY_formula (j : ℕ) : 3 * litmusY j + 1 = 5 * 2 ^ (5 + 6 * j) := by
  have hmod9 := two_pow_six_mul_mod9 j
  have h3 : (5 * 2 ^ (5 + 6 * j) - 1) % 3 = 0 := by omega
  have hge : 1 ≤ 5 * 2 ^ (5 + 6 * j) := by
    have := Nat.one_le_pow (5 + 6 * j) 2 (by omega)
    omega
  unfold litmusY
  have hd : 3 * ((5 * 2 ^ (5 + 6 * j) - 1) / 3) = 5 * 2 ^ (5 + 6 * j) - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)
  omega

theorem litmusY_mod3 (j : ℕ) : litmusY j % 3 = 2 := by
  have h1 := litmusY_formula j
  have hmod9 := two_pow_six_mul_mod9 j
  omega

theorem litmusZ_formula (j : ℕ) : 3 * litmusZ j + 1 = 2 * litmusY j := by
  have hmod := litmusY_mod3 j
  have hge : 1 ≤ 2 * litmusY j := by
    have h1 := litmusY_formula j
    have := Nat.one_le_pow (5 + 6 * j) 2 (by omega)
    omega
  unfold litmusZ
  have hd : 3 * ((2 * litmusY j - 1) / 3) = 2 * litmusY j - 1 :=
    Nat.mul_div_cancel' (by omega)
  omega

theorem litmusY_odd (j : ℕ) : Odd (litmusY j) := by
  have h1 := litmusY_formula j
  have he : Even (5 * 2 ^ (5 + 6 * j)) := by
    rw [show 5 + 6 * j = (4 + 6 * j) + 1 by omega, pow_succ]
    exact ⟨5 * 2 ^ (4 + 6 * j), by ring⟩
  rw [Nat.odd_iff]
  have := Nat.even_iff.mp he
  omega

theorem litmusZ_odd (j : ℕ) : Odd (litmusZ j) := by
  have h1 := litmusZ_formula j
  rw [Nat.odd_iff]
  omega

theorem shortcutStep_litmusZ (j : ℕ) : shortcutStep (litmusZ j) = litmusY j := by
  rw [shortcutStep_odd (litmusZ_odd j), litmusZ_formula]
  omega

theorem litmusZ_lt_litmusY (j : ℕ) : litmusZ j < litmusY j := by
  have h1 := litmusZ_formula j
  have h2 := litmusY_formula j
  have := Nat.one_le_pow (5 + 6 * j) 2 (by omega)
  omega

theorem litmusY_lt_litmusZ_succ (j : ℕ) : litmusY j < litmusZ (j + 1) := by
  have h1 := litmusY_formula j
  have h2 := litmusY_formula (j + 1)
  have h3 := litmusZ_formula (j + 1)
  have hpow : 5 * 2 ^ (5 + 6 * (j + 1)) = 64 * (5 * 2 ^ (5 + 6 * j)) := by
    rw [show 5 + 6 * (j + 1) = (5 + 6 * j) + 6 by omega, pow_add]; ring
  omega

private theorem litmusZ_strictMono : StrictMono litmusZ := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  exact (litmusZ_lt_litmusY j).trans (litmusY_lt_litmusZ_succ j)

private theorem litmusY_strictMono : StrictMono litmusY := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  exact (litmusY_lt_litmusZ_succ j).trans (litmusZ_lt_litmusY (j + 1))

private theorem shortcutStep_halve (m x : ℕ) : shortcutStep^[m] (2 ^ m * x) = x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply, show 2 ^ (m + 1) * x = 2 * (2 ^ m * x) by rw [pow_succ]; ring,
      shortcutStep_even ⟨2 ^ m * x, by omega⟩, Nat.mul_div_right _ (by omega), ih]

/-- Every `litmusY j` genuinely descends to `5` and then `1` under `shortcutStep`. -/
theorem litmusY_reaches_one (j : ℕ) : VisitsS (litmusY j) 1 := by
  have h5 : shortcutStep^[4 + 6 * j + 1] (litmusY j) = 5 := by
    have hstep1 : shortcutStep (litmusY j) = 2 ^ (4 + 6 * j) * 5 := by
      rw [shortcutStep_odd (litmusY_odd j), litmusY_formula,
        show 5 + 6 * j = (4 + 6 * j) + 1 by omega, pow_succ]
      ring_nf
      omega
    rw [show 4 + 6 * j + 1 = (4 + 6 * j) + 1 by omega, iterate_succ_apply, hstep1, shortcutStep_halve]
  have h51 : shortcutStep^[4] 5 = 1 := by decide
  exact ⟨4 + (4 + 6 * j + 1), by rw [iterate_add_apply, h5, h51]⟩

/-- Genuine `3n + 1` rule: no odd step can ever yield a multiple of `3`. -/
theorem no_mult3_after_odd_step {u v e : ℕ} (h : 3 * u + 1 = 2 ^ e * v) : ¬ 3 ∣ v := by
  intro hdvd
  obtain ⟨q, rfl⟩ := hdvd
  have : 3 * u + 1 = 3 * (2 ^ e * q) := by linarith
  omega

/-- On Litmus Test 3, every third lower state `z_{3m+2}` is divisible by `3`
and therefore has zero genuine odd predecessors. -/
theorem litmusZ_mod3_zero (m : ℕ) : 3 ∣ litmusZ (3 * m + 2) := by
  have hpow18 : ∀ t : ℕ, (5 * 2 ^ (17 + 18 * t)) % 27 = 16 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      have h : 5 * 2 ^ (17 + 18 * (t + 1)) = 2 ^ 18 * (5 * 2 ^ (17 + 18 * t)) := by
        rw [show 17 + 18 * (t + 1) = (17 + 18 * t) + 18 by omega, pow_add]; ring
      rw [h, Nat.mul_mod, ih]
      decide
  have hy := litmusY_formula (3 * m + 2)
  have hz := litmusZ_formula (3 * m + 2)
  have heq : 5 + 6 * (3 * m + 2) = 17 + 18 * m := by omega
  rw [heq] at hy
  have hm := hpow18 m
  omega

theorem litmusZ_no_genuine_odd_parent (m u e : ℕ) :
    3 * u + 1 ≠ 2 ^ e * litmusZ (3 * m + 2) := by
  intro h
  exact no_mult3_after_odd_step h (litmusZ_mod3_zero m)

/-- Unit-only sparse-patch variant (`e_j = 5 + 18j`): never hits `0 (mod 3)`. -/
def unitLitmusY (j : ℕ) : ℕ := (5 * 2 ^ (5 + 18 * j) - 1) / 3
def unitLitmusZ (j : ℕ) : ℕ := (2 * unitLitmusY j - 1) / 3

theorem unitLitmusZ_mod3_eq_two (j : ℕ) : unitLitmusZ j % 3 = 2 := by
  have hpow : ∀ t : ℕ, (5 * 2 ^ (5 + 18 * t)) % 27 = 25 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      have h : 5 * 2 ^ (5 + 18 * (t + 1)) = 2 ^ 18 * (5 * 2 ^ (5 + 18 * t)) := by
        rw [show 5 + 18 * (t + 1) = (5 + 18 * t) + 18 by omega, pow_add]; ring
      rw [h, Nat.mul_mod, ih]
      decide
  have hmod9 : (5 * 2 ^ (5 + 18 * j)) % 3 = 1 := by
    have := hpow j; omega
  have hge : 1 ≤ 5 * 2 ^ (5 + 18 * j) := by
    have := Nat.one_le_pow (5 + 18 * j) 2 (by omega); omega
  have hy : 3 * unitLitmusY j + 1 = 5 * 2 ^ (5 + 18 * j) := by
    unfold unitLitmusY
    have hd : 3 * ((5 * 2 ^ (5 + 18 * j) - 1) / 3) = 5 * 2 ^ (5 + 18 * j) - 1 :=
      Nat.mul_div_cancel' (by omega)
    omega
  have hy9 : unitLitmusY j % 9 = 8 := by have := hpow j; omega
  have hz : 3 * unitLitmusZ j + 1 = 2 * unitLitmusY j := by
    unfold unitLitmusZ
    have hd : 3 * ((2 * unitLitmusY j - 1) / 3) = 2 * unitLitmusY j - 1 :=
      Nat.mul_div_cancel' (by omega)
    omega
  omega

/-- The modified comparison shortcut map `litmusStep` of `n-dc2069dad8`. -/
noncomputable def litmusStep (n : ℕ) : ℕ :=
  if n = 1 then litmusZ 0
  else if h : ∃ j : ℕ, n = litmusY j then litmusZ (Nat.find h + 1)
  else shortcutStep n

private theorem litmusZ_ne_one (j : ℕ) : litmusZ j ≠ 1 := by
  have h0 : 35 ≤ litmusZ j := by
    have : litmusZ 0 = 35 := by decide
    have := litmusZ_strictMono.monotone (Nat.zero_le j)
    omega
  omega

private theorem litmusZ_ne_litmusY (j m : ℕ) : litmusZ j ≠ litmusY m := by
  rcases le_or_gt j m with hjm | hmj
  · exact Nat.ne_of_lt ((litmusZ_strictMono.monotone hjm).trans_lt (litmusZ_lt_litmusY m))
  · exact Nat.ne_of_gt ((litmusY_lt_litmusZ_succ m).trans_le (litmusZ_strictMono.monotone hmj))

theorem litmusStep_one : litmusStep 1 = litmusZ 0 := by
  simp [litmusStep]

theorem litmusStep_litmusZ (j : ℕ) : litmusStep (litmusZ j) = litmusY j := by
  have h1 : litmusZ j ≠ 1 := litmusZ_ne_one j
  have h2 : ¬ ∃ m, litmusZ j = litmusY m := by
    rintro ⟨m, hm⟩; exact litmusZ_ne_litmusY j m hm
  simp only [litmusStep, ite_eq_right h1, dite_eq_right h2]
  exact shortcutStep_litmusZ j

theorem litmusStep_litmusY (j : ℕ) : litmusStep (litmusY j) = litmusZ (j + 1) := by
  have h0 : 35 ≤ litmusZ 0 := by decide
  have h1 : litmusY j ≠ 1 := by
    have hlt := (litmusZ_lt_litmusY j).trans_le' (le_trans h0 (litmusZ_strictMono.monotone (Nat.zero_le j)))
    omega
  have hex : ∃ m, litmusY j = litmusY m := ⟨j, rfl⟩
  have hfind : Nat.find hex = j :=
    litmusY_strictMono.injective (Nat.find_spec hex).symm
  simp only [litmusStep, ite_eq_right h1, dite_eq_left hex, hfind]

theorem litmusStep_iter_ray (k : ℕ) :
    litmusStep^[2 * k + 1] 1 = litmusZ k ∧ litmusStep^[2 * k + 2] 1 = litmusY k := by
  induction k with
  | zero =>
    constructor
    · simpa using litmusStep_one
    · rw [show 2 * 0 + 2 = 1 + 1 by omega, iterate_succ_apply', iterate_one, litmusStep_one]
      exact litmusStep_litmusZ 0
  | succ k ih =>
    have hZ : litmusStep^[2 * (k + 1) + 1] 1 = litmusZ (k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, iterate_succ_apply', ih.2]
      exact litmusStep_litmusY k
    refine ⟨hZ, ?_⟩
    rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, iterate_succ_apply', hZ]
    exact litmusStep_litmusZ (k + 1)

theorem litmusStep_diverges : ∀ B : ℕ, ∃ m : ℕ, B < litmusStep^[m] 1 := by
  intro B
  refine ⟨2 * B + 1, ?_⟩
  rw [(litmusStep_iter_ray B).1]
  have h0 : 35 ≤ litmusZ 0 := by decide
  have hgrowth : ∀ j, j + 35 ≤ litmusZ j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      have := (litmusZ_lt_litmusY j).trans (litmusY_lt_litmusZ_succ j)
      omega
  have := hgrowth B
  omega

/-- Under the genuine `shortcutStep` map, every odd iterate of `1` equals `1`, and every
positive-time odd iterate of `litmusY j` equals `5` or `1`. -/
theorem genuine_closure_odd_eq_one_or_five {s v : ℕ}
    (hs : s = 1 ∨ ∃ j, s = litmusY j) (hvOdd : Odd v) (hOff : ∀ j, v ≠ litmusY j)
    (hreach : VisitsS s v) : v = 1 ∨ v = 5 := by
  have hone_odd : ∀ t, Odd (shortcutStep^[t] 1) → shortcutStep^[t] 1 = 1 := by
    intro t ht
    have hc : ∀ k, shortcutStep^[k] 1 = 1 ∨ shortcutStep^[k] 1 = 2 := by
      intro k
      induction k with
      | zero => left; rfl
      | succ k ih =>
        rw [iterate_succ_apply']
        rcases ih with h | h <;> rw [h]
        · right; decide
        · left; decide
    rcases hc t with h | h
    · exact h
    · exact ((by decide : ¬ Odd 2) (h ▸ ht)).elim
  rcases hs with rfl | ⟨j, rfl⟩
  · obtain ⟨t, rfl⟩ := hreach
    exact Or.inl (hone_odd t hvOdd)
  · obtain ⟨t, rfl⟩ := hreach
    cases t with
    | zero => exact (hOff j (by simp)).elim
    | succ t =>
      have hstep1 : shortcutStep (litmusY j) = 2 ^ (4 + 6 * j) * 5 := by
        rw [shortcutStep_odd (litmusY_odd j), litmusY_formula,
          show 5 + 6 * j = (4 + 6 * j) + 1 by omega, pow_succ]
        ring_nf; omega
      rw [iterate_succ_apply, hstep1] at hvOdd ⊢
      rcases le_or_gt t (4 + 6 * j) with hle | hgt
      · have hsplit : 2 ^ (4 + 6 * j) * 5 = 2 ^ t * (2 ^ (4 + 6 * j - t) * 5) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
        rw [hsplit, shortcutStep_halve] at hvOdd ⊢
        rcases eq_or_lt_of_le hle with rfl | hlt
        · right; simp
        · have hev : Even (2 ^ (4 + 6 * j - t) * 5) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
            rw [show 4 + 6 * j - t = d + 1 by omega, pow_succ']
            exact ⟨2 ^ d * 5, by ring⟩
          exact ((Nat.not_even_iff_odd.mpr hvOdd) hev).elim
      · have hsplit : t = (t - (4 + 6 * j)) + (4 + 6 * j) := by omega
        rw [hsplit, iterate_add_apply, shortcutStep_halve] at hvOdd ⊢
        -- Now iterate (t - (4 + 6 * j)) times starting from 5: 5 → 8 → 4 → 2 → 1
        have h5or1 : ∀ m, Odd (shortcutStep^[m] 5) → shortcutStep^[m] 5 = 5 ∨ shortcutStep^[m] 5 = 1 := by
          intro m hm
          have hc5 : ∀ k, shortcutStep^[k] 5 = 5 ∨ shortcutStep^[k] 5 = 8 ∨
              shortcutStep^[k] 5 = 4 ∨ shortcutStep^[k] 5 = 2 ∨ shortcutStep^[k] 5 = 1 := by
            intro k
            induction k with
            | zero => left; rfl
            | succ k ih =>
              rw [iterate_succ_apply']
              rcases ih with h | h | h | h | h <;> rw [h]
              · right; left; decide
              · right; right; left; decide
              · right; right; right; left; decide
              · right; right; right; right; decide
              · right; right; right; left; decide
          rcases hc5 m with h | h | h | h | h
          · exact Or.inl h
          · exact ((by decide : ¬ Odd 8) (h ▸ hm)).elim
          · exact ((by decide : ¬ Odd 4) (h ▸ hm)).elim
          · exact ((by decide : ¬ Odd 2) (h ▸ hm)).elim
          · exact Or.inr h
        exact (h5or1 _ hvOdd).symm

/-- Every genuine `shortcutStep`-predecessor of any odd `v > 5` (off `{litmusY j}`)
has an identical trajectory to `v` under the modified map `litmusStep`. -/
theorem genuine_predecessors_preserved_under_litmusStep {v : ℕ}
    (hvOdd : Odd v) (hv5 : 5 < v) (hOff : ∀ j, v ≠ litmusY j)
    {n t : ℕ} (ht : shortcutStep^[t] n = v) :
    litmusStep^[t] n = v := by
  induction t generalizing n with
  | zero => exact ht
  | succ t ih =>
    have hnot : n ≠ 1 ∧ ∀ j, n ≠ litmusY j := by
      constructor
      · intro h1
        have hv15 := genuine_closure_odd_eq_one_or_five (Or.inl h1) hvOdd hOff ⟨t + 1, ht⟩
        omega
      · intro j hj
        have hv15 := genuine_closure_odd_eq_one_or_five (Or.inr ⟨j, hj⟩) hvOdd hOff ⟨t + 1, ht⟩
        omega
    have hstep : litmusStep n = shortcutStep n := by
      simp only [litmusStep, ite_eq_right hnot.1, dite_eq_right (not_exists.mpr hnot.2)]
    rw [iterate_succ_apply, hstep]
    exact ih (by simpa [iterate_succ_apply] using ht)

/-- For every block `K ≥ 1` on Litmus Test 3, there exists an off-ray odd unit `v_K > 5`
whose entire genuine backward tree reaches `litmusZ (2 * K)` and misses `litmusZ K`
under `litmusStep`. -/
theorem litmus_block_contains_offRay_unit_tree (K : ℕ) (hK : 1 ≤ K) :
    ∃ v : ℕ, Odd v ∧ ¬ 3 ∣ v ∧ 5 < v ∧
      VisitsL litmusStep v (litmusZ (2 * K)) ∧
      ¬ VisitsL litmusStep v (litmusZ K) ∧
      (∀ n, VisitsS n v → VisitsL litmusStep n (litmusZ (2 * K)) ∧ ¬ VisitsL litmusStep n (litmusZ K)) := by
  let y := litmusY (2 * K - 1)
  let v1 := (8 * y - 1) / 3
  let v2 := (32 * y - 1) / 3
  have hy_mod : y % 3 = 2 := litmusY_mod3 (2 * K - 1)
  have hy53 : 53 ≤ y := by
    have h0 : litmusY 0 = 53 := by decide
    exact h0 ▸ litmusY_strictMono.monotone (Nat.zero_le _)
  have hv1_eq : 3 * v1 + 1 = 8 * y := by
    have : 3 ∣ 8 * y - 1 := by omega
    dsimp [v1]; have := Nat.mul_div_cancel' this; omega
  have hv2_eq : 3 * v2 + 1 = 32 * y := by
    have : 3 ∣ 32 * y - 1 := by omega
    dsimp [v2]; have := Nat.mul_div_cancel' this; omega
  have hv2_rel : v2 = 4 * v1 + 1 := by omega
  have hv1_odd : Odd v1 := by rw [Nat.odd_iff]; omega
  have hv2_odd : Odd v2 := by rw [Nat.odd_iff]; omega
  have hv1_gt5 : 5 < v1 := by omega
  have hv2_gt5 : 5 < v2 := by omega
  have hzy_gap : ∀ v, y < v → v < litmusZ (2 * K) → ∀ m, v ≠ litmusY m ∧ v ≠ litmusZ m := by
    intro v hlo hhi m
    constructor
    · intro heq
      rcases le_or_gt m (2 * K - 1) with hm | hm
      · have := litmusY_strictMono.monotone hm; change litmusY m ≤ y at this; omega
      · have hsucc : 2 * K ≤ m := by omega
        have hlt : litmusZ (2 * K) < litmusY m :=
          (litmusZ_lt_litmusY (2 * K)).trans_le (litmusY_strictMono.monotone hsucc)
        omega
    · intro heq
      rcases le_or_gt m (2 * K - 1) with hm | hm
      · have : litmusZ m < y := (litmusZ_lt_litmusY m).trans_le (litmusY_strictMono.monotone hm)
        omega
      · have hsucc : 2 * K ≤ m := by omega
        have := litmusZ_strictMono.monotone hsucc; omega
  have hy_lt_v1 : y < v1 := by omega
  have hv1_lt_v2 : v1 < v2 := by omega
  have hv2_lt_z : v2 < litmusZ (2 * K) := by
    have hy1 : 3 * y + 1 = 5 * 2 ^ (5 + 6 * (2 * K - 1)) := litmusY_formula (2 * K - 1)
    have hy2 : 3 * litmusY (2 * K) + 1 = 5 * 2 ^ (5 + 6 * (2 * K)) := litmusY_formula (2 * K)
    have hz2 : 3 * litmusZ (2 * K) + 1 = 2 * litmusY (2 * K) := litmusZ_formula (2 * K)
    have hpow : 5 * 2 ^ (5 + 6 * (2 * K)) = 64 * (5 * 2 ^ (5 + 6 * (2 * K - 1))) := by
      rw [show 5 + 6 * (2 * K) = (5 + 6 * (2 * K - 1)) + 6 by omega, pow_add]; ring
    omega
  have hreach_from_v : ∀ v, y < v → v < litmusZ (2 * K) →
      (v = v1 ∨ v = v2) →
      VisitsL litmusStep v (litmusZ (2 * K)) ∧ ¬ VisitsL litmusStep v (litmusZ K) := by
    intro v hlo hhi hcase
    have hgap := hzy_gap v hlo hhi
    have hy_step : litmusStep y = litmusZ (2 * K) := by
      dsimp [y]
      rw [litmusStep_litmusY, show 2 * K - 1 + 1 = 2 * K by omega]
    have hl_reach : VisitsL litmusStep v (litmusZ (2 * K)) := by
      rcases hcase with rfl | rfl
      · have hs1 : litmusStep v1 = 4 * y := by
          have h1 : v1 ≠ 1 := by omega
          have h2 : ¬ ∃ m, v1 = litmusY m := fun ⟨m, hm⟩ => (hgap m).1 hm
          simp only [litmusStep, ite_eq_right h1, dite_eq_right h2, shortcutStep_odd hv1_odd]
          omega
        have hs2 : litmusStep (4 * y) = 2 * y := by
          have h4y_odd : ¬ (4 * y = 1) := by omega
          have h4y_notY : ¬ ∃ m, 4 * y = litmusY m := by
            rintro ⟨m, hm⟩
            have hOdd := litmusY_odd m
            rw [← hm, Nat.odd_iff] at hOdd; omega
          simp only [litmusStep, ite_eq_right h4y_odd, dite_eq_right h4y_notY,
            shortcutStep_even (Nat.even_iff.mpr (by omega : (4 * y) % 2 = 0))]
          omega
        have hs3 : litmusStep (2 * y) = y := by
          have h2y_odd : ¬ (2 * y = 1) := by omega
          have h2y_notY : ¬ ∃ m, 2 * y = litmusY m := by
            rintro ⟨m, hm⟩
            have hOdd := litmusY_odd m
            rw [← hm, Nat.odd_iff] at hOdd; omega
          simp only [litmusStep, ite_eq_right h2y_odd, dite_eq_right h2y_notY,
            shortcutStep_even (Nat.even_iff.mpr (by omega : (2 * y) % 2 = 0))]
          omega
        refine ⟨4, ?_⟩
        rw [show (4 : ℕ) = 3 + 1 by omega, iterate_succ_apply',
          show (3 : ℕ) = 2 + 1 by omega, iterate_succ_apply',
          show (2 : ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one,
          hs1, hs2, hs3, hy_step]
      · have hs1 : litmusStep v2 = 16 * y := by
          have h1 : v2 ≠ 1 := by omega
          have h2 : ¬ ∃ m, v2 = litmusY m := fun ⟨m, hm⟩ => (hgap m).1 hm
          simp only [litmusStep, ite_eq_right h1, dite_eq_right h2, shortcutStep_odd hv2_odd]
          omega
        have hEvenStep : ∀ a : ℕ, 0 < a → litmusStep (2 * a) = a := by
          intro a ha
          have ha1 : 2 * a ≠ 1 := by omega
          have haY : ¬ ∃ m, 2 * a = litmusY m := by
            rintro ⟨m, hm⟩
            have hOdd := litmusY_odd m
            rw [← hm, Nat.odd_iff] at hOdd; omega
          simp only [litmusStep, ite_eq_right ha1, dite_eq_right haY,
            shortcutStep_even (Nat.even_iff.mpr (by omega : (2 * a) % 2 = 0))]
          omega
        have hy_pos : 0 < y := by omega
        refine ⟨6, ?_⟩
        rw [show (6 : ℕ) = 5 + 1 by omega, iterate_succ_apply',
          show (5 : ℕ) = 4 + 1 by omega, iterate_succ_apply',
          show (4 : ℕ) = 3 + 1 by omega, iterate_succ_apply',
          show (3 : ℕ) = 2 + 1 by omega, iterate_succ_apply',
          show (2 : ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one,
          hs1, show 16 * y = 2 * (8 * y) by ring, hEvenStep _ (by omega),
          show 8 * y = 2 * (4 * y) by ring, hEvenStep _ (by omega),
          show 4 * y = 2 * (2 * y) by ring, hEvenStep _ (by omega),
          hEvenStep _ hy_pos, hy_step]
    have hray_ge : ∀ m, litmusZ (2 * K) ≤ litmusStep^[m] (litmusZ (2 * K)) := by
      intro m
      have hstate : ∀ t, ∃ j ≥ 2 * K,
          litmusStep^[t] (litmusZ (2 * K)) = litmusZ j ∨
          litmusStep^[t] (litmusZ (2 * K)) = litmusY j := by
        intro t
        induction t with
        | zero => exact ⟨2 * K, le_rfl, Or.inl rfl⟩
        | succ t ih =>
          obtain ⟨j, hj, hZ | hY⟩ := ih
          · refine ⟨j, hj, Or.inr ?_⟩
            rw [iterate_succ_apply', hZ, litmusStep_litmusZ]
          · refine ⟨j + 1, by omega, Or.inl ?_⟩
            rw [iterate_succ_apply', hY, litmusStep_litmusY]
      obtain ⟨j, hj, hZ | hY⟩ := hstate m
      · rw [hZ]; exact litmusZ_strictMono.monotone hj
      · rw [hY]; exact (litmusZ_strictMono.monotone hj).trans (litmusZ_lt_litmusY j).le
    have hzk_lt : litmusZ K < litmusZ (2 * K) := litmusZ_strictMono (by omega)
    have hv_miss : ¬ VisitsL litmusStep v (litmusZ K) := by
      rintro ⟨i, hi⟩
      have hzk_le_y : litmusZ K < y := (litmusZ_lt_litmusY K).trans_le (litmusY_strictMono.monotone (by omega))
      rcases hcase with rfl | rfl
      · rcases lt_or_ge i 4 with hi4 | hi4
        · have hs1 : litmusStep v1 = 4 * y := by
            have h1 : v1 ≠ 1 := by omega
            have h2 : ¬ ∃ m, v1 = litmusY m := fun ⟨m, hm⟩ => (hgap m).1 hm
            simp only [litmusStep, ite_eq_right h1, dite_eq_right h2, shortcutStep_odd hv1_odd]; omega
          have hEvenStep : ∀ a : ℕ, 0 < a → litmusStep (2 * a) = a := by
            intro a ha
            have ha1 : 2 * a ≠ 1 := by omega
            have haY : ¬ ∃ m, 2 * a = litmusY m := by
              rintro ⟨m, hm⟩; have hOdd := litmusY_odd m; rw [← hm, Nat.odd_iff] at hOdd; omega
            simp only [litmusStep, ite_eq_right ha1, dite_eq_right haY,
              shortcutStep_even (Nat.even_iff.mpr (by omega : (2 * a) % 2 = 0))]; omega
          interval_cases i
          · simp at hi; omega
          · rw [iterate_one, hs1] at hi; omega
          · rw [show (2:ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one, hs1,
              show 4 * y = 2 * (2 * y) by ring, hEvenStep _ (by omega)] at hi; omega
          · rw [show (3:ℕ) = 2 + 1 by omega, iterate_succ_apply', show (2:ℕ) = 1 + 1 by omega,
              iterate_succ_apply', iterate_one, hs1, show 4 * y = 2 * (2 * y) by ring,
              hEvenStep _ (by omega), hEvenStep _ (by omega)] at hi; omega
        · have h4 : litmusStep^[4] v1 = litmusZ (2 * K) := by
            have hs1 : litmusStep v1 = 4 * y := by
              have h1 : v1 ≠ 1 := by omega
              have h2 : ¬ ∃ m, v1 = litmusY m := fun ⟨m, hm⟩ => (hgap m).1 hm
              simp only [litmusStep, ite_eq_right h1, dite_eq_right h2, shortcutStep_odd hv1_odd]; omega
            have hEvenStep : ∀ a : ℕ, 0 < a → litmusStep (2 * a) = a := by
              intro a ha
              have ha1 : 2 * a ≠ 1 := by omega
              have haY : ¬ ∃ m, 2 * a = litmusY m := by
                rintro ⟨m, hm⟩; have hOdd := litmusY_odd m; rw [← hm, Nat.odd_iff] at hOdd; omega
              simp only [litmusStep, ite_eq_right ha1, dite_eq_right haY,
                shortcutStep_even (Nat.even_iff.mpr (by omega : (2 * a) % 2 = 0))]; omega
            rw [show (4:ℕ) = 3 + 1 by omega, iterate_succ_apply',
              show (3:ℕ) = 2 + 1 by omega, iterate_succ_apply',
              show (2:ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one,
              hs1, show 4 * y = 2 * (2 * y) by ring, hEvenStep _ (by omega),
              hEvenStep _ (by omega), hy_step]
          rw [show i = (i - 4) + 4 by omega, iterate_add_apply, h4] at hi
          have := hray_ge (i - 4)
          omega
      · rcases lt_or_ge i 6 with hi6 | hi6
        · have hs1 : litmusStep v2 = 16 * y := by
            have h1 : v2 ≠ 1 := by omega
            have h2 : ¬ ∃ m, v2 = litmusY m := fun ⟨m, hm⟩ => (hgap m).1 hm
            simp only [litmusStep, ite_eq_right h1, dite_eq_right h2, shortcutStep_odd hv2_odd]; omega
          have hEvenStep : ∀ a : ℕ, 0 < a → litmusStep (2 * a) = a := by
            intro a ha
            have ha1 : 2 * a ≠ 1 := by omega
            have haY : ¬ ∃ m, 2 * a = litmusY m := by
              rintro ⟨m, hm⟩; have hOdd := litmusY_odd m; rw [← hm, Nat.odd_iff] at hOdd; omega
            simp only [litmusStep, ite_eq_right ha1, dite_eq_right haY,
              shortcutStep_even (Nat.even_iff.mpr (by omega : (2 * a) % 2 = 0))]; omega
          interval_cases i
          · simp at hi; omega
          · rw [iterate_one, hs1] at hi; omega
          · rw [show (2:ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one, hs1,
              show 16 * y = 2 * (8 * y) by ring, hEvenStep _ (by omega)] at hi; omega
          · rw [show (3:ℕ) = 2 + 1 by omega, iterate_succ_apply', show (2:ℕ) = 1 + 1 by omega,
              iterate_succ_apply', iterate_one, hs1, show 16 * y = 2 * (8 * y) by ring,
              hEvenStep _ (by omega), show 8 * y = 2 * (4 * y) by ring, hEvenStep _ (by omega)] at hi; omega
          · rw [show (4:ℕ) = 3 + 1 by omega, iterate_succ_apply', show (3:ℕ) = 2 + 1 by omega,
              iterate_succ_apply', show (2:ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one,
              hs1, show 16 * y = 2 * (8 * y) by ring, hEvenStep _ (by omega),
              show 8 * y = 2 * (4 * y) by ring, hEvenStep _ (by omega),
              show 4 * y = 2 * (2 * y) by ring, hEvenStep _ (by omega)] at hi; omega
          · rw [show (5:ℕ) = 4 + 1 by omega, iterate_succ_apply', show (4:ℕ) = 3 + 1 by omega,
              iterate_succ_apply', show (3:ℕ) = 2 + 1 by omega, iterate_succ_apply',
              show (2:ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one,
              hs1, show 16 * y = 2 * (8 * y) by ring, hEvenStep _ (by omega),
              show 8 * y = 2 * (4 * y) by ring, hEvenStep _ (by omega),
              show 4 * y = 2 * (2 * y) by ring, hEvenStep _ (by omega), hEvenStep _ (by omega)] at hi; omega
        · have h6 : litmusStep^[6] v2 = litmusZ (2 * K) := by
            have hs1 : litmusStep v2 = 16 * y := by
              have h1 : v2 ≠ 1 := by omega
              have h2 : ¬ ∃ m, v2 = litmusY m := fun ⟨m, hm⟩ => (hgap m).1 hm
              simp only [litmusStep, ite_eq_right h1, dite_eq_right h2, shortcutStep_odd hv2_odd]; omega
            have hEvenStep : ∀ a : ℕ, 0 < a → litmusStep (2 * a) = a := by
              intro a ha
              have ha1 : 2 * a ≠ 1 := by omega
              have haY : ¬ ∃ m, 2 * a = litmusY m := by
                rintro ⟨m, hm⟩; have hOdd := litmusY_odd m; rw [← hm, Nat.odd_iff] at hOdd; omega
              simp only [litmusStep, ite_eq_right ha1, dite_eq_right haY,
                shortcutStep_even (Nat.even_iff.mpr (by omega : (2 * a) % 2 = 0))]; omega
            rw [show (6:ℕ) = 5 + 1 by omega, iterate_succ_apply',
              show (5:ℕ) = 4 + 1 by omega, iterate_succ_apply',
              show (4:ℕ) = 3 + 1 by omega, iterate_succ_apply',
              show (3:ℕ) = 2 + 1 by omega, iterate_succ_apply',
              show (2:ℕ) = 1 + 1 by omega, iterate_succ_apply', iterate_one,
              hs1, show 16 * y = 2 * (8 * y) by ring, hEvenStep _ (by omega),
              show 8 * y = 2 * (4 * y) by ring, hEvenStep _ (by omega),
              show 4 * y = 2 * (2 * y) by ring, hEvenStep _ (by omega), hEvenStep _ (by omega), hy_step]
          rw [show i = (i - 6) + 6 by omega, iterate_add_apply, h6] at hi
          have := hray_ge (i - 6)
          omega
    exact ⟨hl_reach, hv_miss⟩
  have hpred_transfer : ∀ v, Odd v → 5 < v → (∀ m, v ≠ litmusY m) → (∀ m, v ≠ litmusZ m) →
      VisitsL litmusStep v (litmusZ (2 * K)) → ¬ VisitsL litmusStep v (litmusZ K) →
      ∀ n, VisitsS n v → VisitsL litmusStep n (litmusZ (2 * K)) ∧ ¬ VisitsL litmusStep n (litmusZ K) := by
    intro v hvO hv5 hOff hOffZ hvB hvMiss n ⟨t, ht⟩
    have hlt : litmusStep^[t] n = v :=
      genuine_predecessors_preserved_under_litmusStep hvO hv5 hOff ht
    constructor
    · obtain ⟨j, hj⟩ := hvB
      exact ⟨j + t, by rw [iterate_add_apply, hlt, hj]⟩
    · rintro ⟨s, hs⟩
      rcases le_or_gt t s with hts | hst
      · apply hvMiss
        refine ⟨s - t, ?_⟩
        rw [← hlt, ← iterate_add_apply, Nat.sub_add_cancel hts, hs]
      · have hzk_stay : ∀ d, ∃ m, litmusStep^[d] (litmusZ K) = litmusZ m ∨
            litmusStep^[d] (litmusZ K) = litmusY m := by
          intro d
          induction d with
          | zero => exact ⟨K, Or.inl rfl⟩
          | succ d ih =>
            obtain ⟨m, hm | hm⟩ := ih
            · exact ⟨m, Or.inr (by rw [iterate_succ_apply', hm, litmusStep_litmusZ])⟩
            · exact ⟨m + 1, Or.inl (by rw [iterate_succ_apply', hm, litmusStep_litmusY])⟩
        have hreach_v : litmusStep^[t - s] (litmusZ K) = v := by
          rw [← hs, ← iterate_add_apply, show (t - s) + s = t by omega, hlt]
        obtain ⟨m, hm | hm⟩ := hzk_stay (t - s)
        · exact hOffZ m (hm.symm.trans hreach_v).symm
        · exact hOff m (hm.symm.trans hreach_v).symm
  by_cases hdiv1 : 3 ∣ v1
  · refine ⟨v2, hv2_odd, by omega, hv2_gt5, ?_⟩
    have hv2_gap := hzy_gap v2 (hy_lt_v1.trans hv1_lt_v2) hv2_lt_z
    have hv2_reach := hreach_from_v v2 (hy_lt_v1.trans hv1_lt_v2) hv2_lt_z (Or.inr rfl)
    exact ⟨hv2_reach.1, hv2_reach.2, hpred_transfer v2 hv2_odd hv2_gt5
      (fun m => (hv2_gap m).1) (fun m => (hv2_gap m).2) hv2_reach.1 hv2_reach.2⟩
  · refine ⟨v1, hv1_odd, hdiv1, hv1_gt5, ?_⟩
    have hv1_gap := hzy_gap v1 hy_lt_v1 (hv1_lt_v2.trans hv2_lt_z)
    have hv1_reach := hreach_from_v v1 hy_lt_v1 (hv1_lt_v2.trans hv2_lt_z) (Or.inl rfl)
    exact ⟨hv1_reach.1, hv1_reach.2, hpred_transfer v1 hv1_odd hv1_gt5
      (fun m => (hv1_gap m).1) (fun m => (hv1_gap m).2) hv1_reach.1 hv1_reach.2⟩

#print axioms phi_even_shift
#print axioms oddSum_avoidStem_eq
#print axioms exitLoss_le_one_of_stem
#print axioms no_klDualCertificate_of_primalFeasible
#print axioms klPrimalFeasible_one
#print axioms klPrimalFeasible_k2_half
#print axioms klPrimalFeasible_k3_five_eighths
#print axioms klPrimalFeasible_k4_seven_tenths
#print axioms klExactEquality_k2_half
#print axioms litmusStep_diverges
#print axioms litmusZ_mod3_zero
#print axioms unitLitmusZ_mod3_eq_two
#print axioms genuine_predecessors_preserved_under_litmusStep
#print axioms litmus_block_contains_offRay_unit_tree

end CollatzConjecture.KLBackwardTree
