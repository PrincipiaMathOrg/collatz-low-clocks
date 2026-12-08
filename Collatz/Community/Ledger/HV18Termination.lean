import Collatz.Community.Ledger.HV18Survival
import Collatz.Ledger.SuffixMinimaDynamics

/-!
# From actual HV18 joint shells to restricted-trajectory termination

Prepared shell-to-iteration argument: Robertboy18, Principia findings n-1009e611f5.
This module imports the separate author's accepted HV18Survival unchanged.
The missing iteration bridge is completed here; no arithmetic shell emptiness
or SurvivalBound is assumed to have been proved.

The strengthened threshold exponent 13 uses the exact integer inequality
3^41 < 2^65. The finite-prefix form supplies the explicit clock bound 7*K+6;
each six restricted steps expand the source by at least a factor of two.
-/

namespace CollatzConjecture.HV18Termination

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds RestrictedMinimaPotential
open HV18Survival

private theorem ternaryCost_le_binaryCost (W : List Letter) : ternaryCost W ≤ binaryCost W := by
  induction W with
  | nil => simp [ternaryCost, binaryCost]
  | cons l W ih => cases l <;> simp only [ternaryCost, binaryCost, tcost, bcost] <;> omega

private theorem stepOK_of_suffixMinStep {u v : ℕ} (h : suffixMinStep u = some v) :
    ∃ l, StepOK l u v := by
  rcases (suffixMinStep_eq_some_iff u v).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨A, by simp only [StepOK]; omega⟩
  · exact ⟨B, by simp only [StepOK]; omega⟩

private theorem iterate_succ_last (k u : ℕ) :
    suffixMinIterate (k+1) u = (suffixMinIterate k u).bind suffixMinStep := by
  rw [suffixMinIterate_add]
  cases h : suffixMinIterate k u with
  | none => rfl
  | some v =>
    simp only [Option.bind, suffixMinIterate]
    cases suffixMinStep v <;> rfl

private theorem step_lt {l : Letter} {u v : ℕ} (hu : 0 < u) (h : StepOK l u v) :
    u < v ∧ 2 * v ≤ 3 * u := by
  cases l <;> simp only [StepOK] at h <;> omega

private theorem path_of_iterate {k : ℕ} : ∀ {u v : ℕ}, suffixMinIterate k u = some v →
    ∃ W, Path W u v ∧ k ≤ binaryCost W := by
  induction k with
  | zero =>
    intro u v h
    simp only [suffixMinIterate, Option.some.injEq] at h
    subst h
    exact ⟨[], .nil u, Nat.zero_le _⟩
  | succ k ih =>
    intro u v h
    simp only [suffixMinIterate] at h
    cases hs : suffixMinStep u with
    | none => rw [hs] at h; simp at h
    | some x =>
      rw [hs] at h
      have h' : suffixMinIterate k x = some v := by simpa using h
      obtain ⟨l, hl⟩ := stepOK_of_suffixMinStep hs
      obtain ⟨W, hW, hk⟩ := ih h'
      refine ⟨l :: W, .cons hl hW, ?_⟩
      have hb : 1 ≤ bcost l := by cases l <;> simp [bcost]
      simp only [binaryCost]
      omega

private theorem iterate_ge {k : ℕ} : ∀ {u v : ℕ}, 0 < u → suffixMinIterate k u = some v →
    u + k ≤ v := by
  induction k with
  | zero =>
    intro u v _ h
    simp only [suffixMinIterate, Option.some.injEq] at h
    omega
  | succ k ih =>
    intro u v hu h
    simp only [suffixMinIterate] at h
    cases hs : suffixMinStep u with
    | none => rw [hs] at h; simp at h
    | some x =>
      rw [hs] at h
      have h' : suffixMinIterate k x = some v := by simpa using h
      obtain ⟨l, hl⟩ := stepOK_of_suffixMinStep hs
      have h1 := (step_lt hu hl).1
      have h2 := ih (by omega : 0 < x) h'
      omega

private theorem iterate_scaled_growth {k : ℕ} : ∀ {u v : ℕ},
    suffixMinIterate k u = some v → 9 ^ k * u ≤ 8 ^ k * v := by
  induction k with
  | zero =>
    intro u v h
    simp only [suffixMinIterate, Option.some.injEq] at h
    simp [h]
  | succ k ih =>
    intro u v h
    simp only [suffixMinIterate] at h
    cases hs : suffixMinStep u with
    | none => rw [hs] at h; simp at h
    | some x =>
      rw [hs] at h
      have h' : suffixMinIterate k x = some v := by simpa using h
      obtain ⟨l, hl⟩ := stepOK_of_suffixMinStep hs
      have hstep : 9 * u ≤ 8 * x := by
        cases l <;> simp only [StepOK] at hl <;> omega
      have hg := ih h'
      calc 9 ^ (k + 1) * u = 9 ^ k * (9 * u) := by ring
           _ ≤ 9 ^ k * (8 * x) := Nat.mul_le_mul_left _ hstep
           _ = 8 * (9 ^ k * x) := by ring
           _ ≤ 8 * (8 ^ k * v) := Nat.mul_le_mul_left _ hg
           _ = 8 ^ (k + 1) * v := by ring

private theorem iterate_prefix_of_some {N k u v : ℕ}
    (h : suffixMinIterate N u = some v) (hk : k ≤ N) :
    ∃ x, suffixMinIterate k u = some x := by
  have heq : k + (N - k) = N := by omega
  have hadd := suffixMinIterate_add k (N - k) u
  rw [heq, h] at hadd
  cases he : suffixMinIterate k u with
  | none => simp [he] at hadd
  | some x => exact ⟨x, rfl⟩

/-- A finite surviving prefix already supplies an actual joint-shell witness. -/
theorem jointShell_of_long_iterate {u0 K v0 : ℕ} (hu : 0 < u0)
    (hprefix : suffixMinIterate (7 * K + 6) u0 = some v0)
    (hK : (u0 + 1) ^ 13 ≤ 2 ^ K) : ∃ u, JointShell K u := by
  classical
  have h (k : ℕ) (hk : k ≤ 7 * K + 6) :
      ∃ v, suffixMinIterate k u0 = some v := iterate_prefix_of_some hprefix hk
  have hu0K : u0 + 1 ≤ 2 ^ K := le_trans (Nat.le_self_pow (by norm_num) _) hK
  have hp : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  have hex : ∃ k, k ≤ 6 * (K + 1) ∧
      ∀ v, suffixMinIterate k u0 = some v → 2 ^ (K + 1) ≤ v := by
    refine ⟨6 * (K + 1), le_rfl, fun v hv => ?_⟩
    have hg := iterate_scaled_growth hv
    have hd : 2 ^ (K + 1) * 8 ^ (6 * (K + 1)) ≤ 9 ^ (6 * (K + 1)) := by
      calc _ = (2 * 8 ^ 6) ^ (K + 1) := by rw [pow_mul, mul_pow]
           _ ≤ (9 ^ 6) ^ (K + 1) := Nat.pow_le_pow_left (by norm_num) _
           _ = _ := by rw [← pow_mul]
    have hm : 8 ^ (6 * (K + 1)) * 2 ^ (K + 1) ≤ 8 ^ (6 * (K + 1)) * v := by
      calc _ = 2 ^ (K + 1) * 8 ^ (6 * (K + 1)) := by ring
           _ ≤ 9 ^ (6 * (K + 1)) := hd
           _ ≤ 9 ^ (6 * (K + 1)) * u0 := Nat.le_mul_of_pos_right _ hu
           _ ≤ _ := hg
    exact Nat.le_of_mul_le_mul_left hm (by positivity)
  let k1 := Nat.find hex
  have hk1le : k1 ≤ 6 * (K + 1) := (Nat.find_spec hex).1
  have hk1 : ∀ v, suffixMinIterate k1 u0 = some v → 2 ^ (K + 1) ≤ v :=
    (Nat.find_spec hex).2
  have hmin : ∀ m < k1,
      ¬ ∀ v, suffixMinIterate m u0 = some v → 2 ^ (K + 1) ≤ v := by
    intro m hm hall
    exact Nat.find_min hex hm ⟨by omega, hall⟩
  have hk1pos : k1 ≠ 0 := by
    intro h0
    have h00 : suffixMinIterate k1 u0 = some u0 := by rw [h0]; rfl
    have := hk1 u0 h00
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk1pos
  obtain ⟨vn, hvn⟩ := h n (by omega)
  obtain ⟨v1, hv1⟩ := h (n + 1) (by omega)
  have hnot := hmin n (by omega)
  have hvn_lt : vn < 2 ^ (K + 1) := by
    by_contra hc
    apply hnot
    intro v hv
    rw [hvn] at hv
    cases hv
    omega
  have hstep : suffixMinStep vn = some v1 := by
    have := iterate_succ_last n u0
    rw [hvn, hv1] at this
    simpa using this.symm
  obtain ⟨l, hl⟩ := stepOK_of_suffixMinStep hstep
  have hvnpos : 0 < vn := by have := iterate_ge hu hvn; omega
  have h23 := (step_lt hvnpos hl).2
  have hv1_ge : 2 ^ (K + 1) ≤ v1 := hk1 v1 (by rw [hn]; exact hv1)
  have hvn_ge : 2 ^ K ≤ vn := by omega
  obtain ⟨x, hx⟩ := h (n + K) (by omega)
  have hfw : suffixMinIterate K vn = some x := by
    have := suffixMinIterate_add n K u0
    rw [hx, hvn] at this
    simpa using this.symm
  obtain ⟨F, hF, hFK⟩ := path_of_iterate hfw
  obtain ⟨V, hV, _⟩ := path_of_iterate hvn
  refine ⟨vn, hvn_ge, hvn_lt, ⟨F, x, hF, hFK⟩, V, u0, hu, hV, ?_⟩
  have h1 := path_succ_pow_le hV
  have h2 : 2 ^ ternaryCost V ≤ 2 ^ binaryCost V :=
    Nat.pow_le_pow_right (by norm_num) (ternaryCost_le_binaryCost V)
  have h3 : 2 ^ ternaryCost V * 2 ^ K < 3 ^ ternaryCost V * (u0 + 1) := by
    calc 2 ^ ternaryCost V * 2 ^ K < 2 ^ ternaryCost V * (vn + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ 2 ^ binaryCost V * (vn + 1) := Nat.mul_le_mul_right _ h2
      _ ≤ 3 ^ ternaryCost V * (u0 + 1) := h1
  have h4 : (2 ^ ternaryCost V * 2 ^ K) ^ 26 < (3 ^ ternaryCost V * (u0 + 1)) ^ 26 :=
    Nat.pow_lt_pow_left h3 (by norm_num)
  have e1 : (2 ^ ternaryCost V * 2 ^ K) ^ 26 =
      2 ^ (26 * ternaryCost V + 24 * K) * (2 ^ K) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    ring
  have e2 : (3 ^ ternaryCost V * (u0 + 1)) ^ 26 =
      3 ^ (26 * ternaryCost V) * ((u0 + 1) ^ 13) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (ternaryCost V) 26]
  have h5 : 2 ^ (26 * ternaryCost V + 24 * K) * (2 ^ K) ^ 2 <
      3 ^ (26 * ternaryCost V) * (2 ^ K) ^ 2 := by
    calc _ = (2 ^ ternaryCost V * 2 ^ K) ^ 26 := e1.symm
         _ < (3 ^ ternaryCost V * (u0 + 1)) ^ 26 := h4
         _ = 3 ^ (26 * ternaryCost V) * ((u0 + 1) ^ 13) ^ 2 := e2
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 2)
  have h6 : 2 ^ (26 * ternaryCost V + 24 * K) < 3 ^ (26 * ternaryCost V) :=
    Nat.lt_of_mul_lt_mul_right h5
  by_contra hc
  rw [not_le] at hc
  have h8 : 3 ^ (26 * ternaryCost V) < 2 ^ (65 * K) := by
    have hh := Nat.pow_lt_pow_left hc (by norm_num : (13 : ℕ) ≠ 0)
    convert hh using 1 <;> rw [← pow_mul] <;> congr 1 <;> ring
  have h10 : 26 * ternaryCost V < 41 * K := by
    have hh := h6.trans h8
    have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh
    omega
  have hr : (3 ^ (26 * ternaryCost V)) ^ 41 ≤ 2 ^ (65 * (26 * ternaryCost V)) := by
    calc _ = ((3 : ℕ)^41)^(26 * ternaryCost V) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
         _ ≤ ((2 : ℕ)^65)^(26 * ternaryCost V) :=
            Nat.pow_le_pow_left (by norm_num : (3 : ℕ)^41 ≤ 2^65) _
         _ = _ := by rw [← pow_mul]
  have hh := (Nat.pow_lt_pow_left h6 (by norm_num : (41 : ℕ) ≠ 0)).trans_le hr
  rw [← pow_mul] at hh
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh
  omega

/-- One empty actual joint shell gives an explicit finite termination clock. -/
theorem suffixMin_terminates_at_of_empty_jointShell {u0 K : ℕ} (hu : 0 < u0)
    (hK : (u0 + 1) ^ 13 ≤ 2 ^ K) (hempty : ∀ u, ¬JointShell K u) :
    suffixMinIterate (7 * K + 6) u0 = none := by
  cases h : suffixMinIterate (7 * K + 6) u0 with
  | none => rfl
  | some v =>
    obtain ⟨u, hJ⟩ := jointShell_of_long_iterate hu h hK
    exact (hempty u hJ).elim

/-- An indefinite positive trajectory meets every sufficiently high actual joint shell. -/
theorem jointShell_of_all_iterates {u0 K : ℕ} (hu : 0 < u0)
    (h : ∀ k, ∃ v, suffixMinIterate k u0 = some v)
    (hK : (u0 + 1) ^ 13 ≤ 2 ^ K) : ∃ u, JointShell K u := by
  obtain ⟨v, hv⟩ := h (7 * K + 6)
  exact jointShell_of_long_iterate hu hv hK

/-- Cofinally many empty joint shells rule out every indefinitely defined positive
trajectory of the restricted map. -/
theorem suffixMin_terminates_of_cofinal_empty_jointShells
    (hempty : ∀ K0, ∃ K ≥ K0, ∀ u, ¬JointShell K u) :
    ∀ u > 0, ∃ k, suffixMinIterate k u = none := by
  intro u0 hu
  by_contra! hf
  have h : ∀ k, ∃ v, suffixMinIterate k u0 = some v := by
    intro k
    cases hk : suffixMinIterate k u0 with
    | none => exact (hf k hk).elim
    | some v => exact ⟨v, rfl⟩
  obtain ⟨K, hK, hE⟩ := hempty ((u0 + 1) ^ 13)
  have hpow : (u0 + 1) ^ 13 ≤ 2 ^ K := le_trans hK Nat.lt_two_pow_self.le
  obtain ⟨u, hJ⟩ := jointShell_of_all_iterates hu h hpow
  exact hE u hJ

theorem suffixMin_terminates_of_eventuallyEmpty (hempty : EventuallyEmpty) :
    ∀ u > 0, ∃ k, suffixMinIterate k u = none := by
  obtain ⟨K0, hK0⟩ := hempty
  exact suffixMin_terminates_of_cofinal_empty_jointShells
    (fun K1 => ⟨max K0 K1, le_max_right _ _, hK0 _ (le_max_left _ _)⟩)

theorem suffixMin_terminates_of_survivalBound {C : ℕ} (h : SurvivalBound C) :
    ∀ u > 0, ∃ k, suffixMinIterate k u = none :=
  suffixMin_terminates_of_eventuallyEmpty (eventuallyEmpty_of_survivalBound h)


#print axioms jointShell_of_long_iterate

#print axioms suffixMin_terminates_at_of_empty_jointShell

#print axioms jointShell_of_all_iterates

#print axioms suffixMin_terminates_of_cofinal_empty_jointShells

#print axioms suffixMin_terminates_of_eventuallyEmpty

#print axioms suffixMin_terminates_of_survivalBound

end CollatzConjecture.HV18Termination
