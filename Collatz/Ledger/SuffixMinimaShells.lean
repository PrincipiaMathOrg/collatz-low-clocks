import Collatz.Ledger.SuffixMinimaDynamics

/-! # Finite shell tests for the restricted suffix-minimum dynamics -/

namespace CollatzConjecture

/-- One inverse transition with its ternary exponent. -/
def suffixMinInverse (v : ℕ) : Option (ℕ × ℕ) :=
  if v % 3 = 0 then some (2*v/3, 1)
  else if v % 9 = 8 then some ((8*v-1)/9, 2)
  else none

/-- Follow the unique inverse for `k` steps, recording both its endpoint
and the total ternary exponent. -/
def suffixMinPast : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, v => some (v, 0)
  | k+1, v => (suffixMinInverse v).bind fun (w, e) =>
      (suffixMinPast k w).map fun (a, f) => (a, e+f)

private theorem suffixMinInverse_of_step {u v : ℕ} (hu : 0 < u)
    (h : suffixMinStep u = some v) :
    ∃ e ≥ 1, suffixMinInverse v = some (u, e) ∧
      2^e * (v+1) ≤ 3^e * (u+1) ∧ u < v ∧ v ≤ 2*u := by
  rcases (suffixMinStep_eq_some_iff u v).mp h with ⟨h3, he⟩ | ⟨h9, he⟩
  · refine ⟨1, le_rfl, ?_, ?_, ?_, ?_⟩
    · simp [suffixMinInverse, h3, he]
    all_goals (norm_num; omega)
  · have h3 : v % 3 ≠ 0 := by omega
    refine ⟨2, by decide, ?_, ?_, ?_, ?_⟩
    · simp [suffixMinInverse, h3, h9, he]
    all_goals (norm_num; omega)

private theorem suffixMinIterate_succ_last (k u : ℕ) :
    suffixMinIterate (k+1) u = (suffixMinIterate k u).bind suffixMinStep := by
  rw [suffixMinIterate_add]
  cases h : suffixMinIterate k u with
  | none => rfl
  | some v =>
    simp only [Option.bind, suffixMinIterate]
    cases suffixMinStep v <;> rfl

/-- A positive forward trace reverses with ternary cost at least its clock.
The shifted height grows by at most a factor `3/2` per unit of that cost. -/
theorem suffixMinPast_of_iterate {u v k : ℕ} (hu : 0 < u)
    (h : suffixMinIterate k u = some v) :
    ∃ e ≥ k, suffixMinPast k v = some (u, e) ∧
      2^e*(v+1) ≤ 3^e*(u+1) ∧ u+k ≤ v := by
  induction k generalizing v with
  | zero =>
    have huv : u = v := Option.some.inj h
    subst v
    exact ⟨0, le_rfl, by simp [suffixMinPast]⟩
  | succ k ih =>
    rw [suffixMinIterate_succ_last] at h
    cases hw : suffixMinIterate k u with
    | none => simp [hw] at h
    | some w =>
      have hstep : suffixMinStep w = some v := by simpa [hw] using h
      obtain ⟨f, hf, hp, hprod, hwheight⟩ := ih hw
      obtain ⟨e, he, hpre, hlocal, hstrict, _⟩ :=
        suffixMinInverse_of_step (show 0 < w by omega) hstep
      refine ⟨e+f, by omega, ?_, ?_, by omega⟩
      · simp [suffixMinPast, hpre, hp]
      · calc
          2^(e+f)*(v+1) = 2^f*(2^e*(v+1)) := by rw [pow_add]; ring
          _ ≤ 2^f*(3^e*(w+1)) := Nat.mul_le_mul_left _ hlocal
          _ = 3^e*(2^f*(w+1)) := by ring
          _ ≤ 3^e*(3^f*(u+1)) := Nat.mul_le_mul_left _ hprod
          _ = 3^(e+f)*(u+1) := by rw [pow_add]; ring

private theorem suffixMinIterate_forever_after {u v k : ℕ}
    (h : ∀ j, ∃ w, suffixMinIterate j u = some w)
    (hv : suffixMinIterate k u = some v) (j : ℕ) :
    ∃ w, suffixMinIterate j v = some w := by
  obtain ⟨w, hw⟩ := h (k+j)
  rw [suffixMinIterate_add, hv] at hw
  exact ⟨w, hw⟩

private theorem hit_suffixMinShell {w X : ℕ} (hw : 0 < w) (hwX : w < X)
    (h : ∀ j, ∃ v, suffixMinIterate j w = some v) :
    ∃ k v, suffixMinIterate k w = some v ∧ X ≤ v ∧ v < 2*X := by
  classical
  have hex : ∃ k, ∃ v, suffixMinIterate k w = some v ∧ X ≤ v := by
    obtain ⟨v, hv⟩ := h X
    obtain ⟨_, _, _, _, hgrow⟩ := suffixMinPast_of_iterate hw hv
    exact ⟨X, v, hv, by omega⟩
  let k := Nat.find hex
  obtain ⟨v, hv, hXv⟩ := Nat.find_spec hex
  have hv' := hv
  have hk : 0 < k := by
    by_contra! hzero
    have hz : k = 0 := by omega
    change suffixMinIterate k w = some v at hv
    rw [hz, suffixMinIterate, Option.some.injEq] at hv
    omega
  obtain ⟨v0, hv0⟩ := h (k-1)
  have hlt : v0 < X := by
    by_contra! hh
    have hmin : k ≤ k-1 := Nat.find_min' hex ⟨v0, hv0, hh⟩
    omega
  change suffixMinIterate k w = some v at hv
  rw [show k = (k-1)+1 by omega, suffixMinIterate_succ_last, hv0] at hv
  have hs : suffixMinStep v0 = some v := hv
  obtain ⟨_, _, _, _, hgrow⟩ := suffixMinPast_of_iterate hw hv0
  obtain ⟨_, _, _, _, _, hstep⟩ := suffixMinInverse_of_step (by omega) hs
  exact ⟨k, v, hv', hXv, by omega⟩

private theorem square_le_three_pow_of_history {u v e : ℕ}
    (h : 2^e*(v+1) ≤ 3^e*(u+1)) (he : 3*(u+1)^2 ≤ e) : (v+1)^2 ≤ 3^e := by
  have hlin (j : ℕ) : (1 : ℝ)+(j : ℝ)/3 ≤ (4/3 : ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [show (0 : ℝ) ≤ j by positivity]
  have heR : (3 : ℝ)*((u : ℝ)+1)^2 ≤ e := by exact_mod_cast he
  have hbound : ((u : ℝ)+1)^2 ≤ (4/3 : ℝ)^e := by linarith [hlin e]
  have hR : (2 : ℝ)^e*((v : ℝ)+1) ≤ (3 : ℝ)^e*((u : ℝ)+1) := by exact_mod_cast h
  have hheight : (v : ℝ)+1 ≤ (3/2 : ℝ)^e*((u : ℝ)+1) := by
    calc
      _ ≤ ((3 : ℝ)^e*((u : ℝ)+1))/(2 : ℝ)^e := by
        apply (le_div_iff₀ (by positivity)).2
        rw [mul_comm ((v : ℝ)+1)]
        exact hR
      _ = _ := by rw [div_pow]; ring
  have hsq : ((v : ℝ)+1)^2 ≤ (3 : ℝ)^e := by
    calc
      _ ≤ ((3/2 : ℝ)^e*((u : ℝ)+1))^2 := by gcongr
      _ = (9/4 : ℝ)^e*((u : ℝ)+1)^2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm e 2, pow_mul]
        norm_num
      _ ≤ (9/4 : ℝ)^e*(4/3 : ℝ)^e := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  exact_mod_cast hsq

/-- Every sufficiently high dyadic shell met by an indefinite path has a state
with a finite certified history of ternary modulus at least the square of the height. -/
theorem exists_suffixMinShell_of_all_iterates {u : ℕ} (hu : 0 < u)
    (h : ∀ j, ∃ v, suffixMinIterate j u = some v) :
    ∃ X₀, ∀ X ≥ X₀, ∃ v, X ≤ v ∧ v < 2*X ∧
      (∀ j, ∃ w, suffixMinIterate j v = some w) ∧
      ∃ k < 2*X, ∃ e, suffixMinPast k v = some (u, e) ∧ X^2 ≤ 3^e := by
  let K := 3*(u+1)^2
  obtain ⟨w, hw⟩ := h K
  obtain ⟨_, _, _, _, hgw⟩ := suffixMinPast_of_iterate hu hw
  refine ⟨w+1, fun X hX => ?_⟩
  obtain ⟨j, v, hj, hXv, hvX⟩ := hit_suffixMinShell (w := w) (X := X) (by omega)
    (by omega) (suffixMinIterate_forever_after h hw)
  have hv : suffixMinIterate (K+j) u = some v := by
    rw [suffixMinIterate_add, hw]
    exact hj
  obtain ⟨e, he, hp, hprod, hgrow⟩ := suffixMinPast_of_iterate hu hv
  have hs : (v+1)^2 ≤ 3^e := square_le_three_pow_of_history hprod (by omega)
  exact ⟨v, hXv, hvX, suffixMinIterate_forever_after h hv,
    K+j, by omega, e, hp, (Nat.pow_le_pow_left (by omega) 2).trans hs⟩

/-- Cofinal finite empty-shell certificates rule out every indefinite positive
restricted trajectory. A certificate may test only histories reaching a
bounded ancestor, provided those bounds become arbitrarily large. -/
theorem suffixMin_terminates_of_cofinal_empty_shells (future ancestorCeiling : ℕ → ℕ)
    (hempty : ∀ X₀ A, ∃ X ≥ X₀, A ≤ ancestorCeiling X ∧
      ∀ v, X ≤ v → v < 2*X →
        (∃ w, suffixMinIterate (future X) v = some w) →
          ∀ k < 2*X, ∀ a e, a ≤ ancestorCeiling X →
            suffixMinPast k v = some (a,e) → 3^e < X^2) :
    ∀ u > 0, ∃ k, suffixMinIterate k u = none := by
  intro u hu
  by_contra! hf
  have h : ∀ j, ∃ v, suffixMinIterate j u = some v := by
    intro j
    cases hj : suffixMinIterate j u with
    | none => exact (hf j hj).elim
    | some v => exact ⟨v, rfl⟩
  obtain ⟨X₀, hlarge⟩ := exists_suffixMinShell_of_all_iterates hu h
  obtain ⟨X, hX, hA, hxempty⟩ := hempty X₀ u
  obtain ⟨v, hv1, hv2, hfuture, k, hk, e, hp, he⟩ := hlarge X hX
  exact (not_lt_of_ge he) (hxempty v hv1 hv2 (hfuture (future X)) k hk u e hA hp)

end CollatzConjecture
