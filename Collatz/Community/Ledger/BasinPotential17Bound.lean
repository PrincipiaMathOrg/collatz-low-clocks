import Mathlib
import Collatz.Community.Ledger.BasinPotential17

/-!
# Basin potential in the 3x+17 world: full bound

Assembly of part `lean-093f8ecec4a6`, building on the landed staged
slice `BasinPotential17` (conjugacy, segment lemma, finite core).

In the coordinate `z = -x - 17` the target `x = -206` is `z = 189`,
the exceptions `x ∈ {-73, -101, -103}` are `z ∈ {56, 84, 86}`, and
the potential `B = 2τ - 3m` is `Bpath z τ`.

Proof: induction on the least hitting time `τ`, with the invariant
`2z ≤ 387 * (3/2)^B` (exact maximum ratio `387/2`, attained at
`z = 129`, `B = -1`), the classification of the low levels
`B = -3, -2, -1`, and a finite `decide` check on `z ∈ [1, 129]`
(every such orbit either hits `189` within 45 steps, with the
classified low values, or enters the invariant set consisting of
`z ≤ 0` and the other cycles, hence never hits `189`).

Conclusion: `B ≥ -1` off `{56, 84, 86}` and `B ≥ -3` always.
No claim about Collatz itself is made here.
-/

open BasinPotential17

namespace BasinPotential17Bound

/-- Invariant set never reaching `189`: nonpositive `z`, plus the
other cycles of `Tz` (in `x`-coordinates
`{-260,-179,-130,-125,-89,-65}`, `{-170,-119,-85}`, `{-17}`). -/
def Inv (z : ℤ) : Prop :=
  z ≤ 0 ∨ z ∈ ([243, 162, 113, 108, 72, 48, 153, 102, 68] : List ℤ)

instance : DecidablePred Inv := fun z => by
  unfold Inv
  infer_instance

theorem Inv_Tz {z : ℤ} (hz : Inv z) : Inv (Tz z) := by
  rcases hz with hz | hz
  · exact Or.inl (Tz_nonpos hz)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

theorem Inv_iterate {z : ℤ} (hz : Inv z) (k : ℕ) : Inv (Tz^[k] z) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Inv_Tz ih

theorem not_Inv_189 : ¬ Inv 189 := by decide

/-- Once in `Inv` at step 45, the orbit never hits `189` later. -/
theorem no_hit_of_Inv_entry {z : ℤ} {t : ℕ} (ht : 45 ≤ t)
    (hentry : Inv (Tz^[45] z)) (hhit : Tz^[t] z = 189) : False := by
  have hsplit : Tz^[t] z = Tz^[t - 45] (Tz^[45] z) := by
    conv_lhs => rw [show t = (t - 45) + 45 by omega]
    rw [Function.iterate_add_apply]
  rw [hsplit] at hhit
  exact not_Inv_189 (hhit ▸ Inv_iterate hentry (t - 45))

set_option maxRecDepth 100000 in
/- Finite check on `z ∈ [1, 129]`: hits of `189` within 45 steps
have exactly the classified low potential values, and every orbit
either hits within 45 steps or has entered `Inv` by step 45. -/
theorem finite_check : ∀ z ∈ Finset.Icc (1 : ℤ) 129,
    (∀ s ∈ List.range 46, Tz^[s] z = 189 →
      (Bpath z s = -3 ∧ z = 56) ∨ (Bpath z s = -2 ∧ (z = 84 ∨ z = 86)) ∨
      (Bpath z s = -1 ∧ (z = 112 ∨ z = 126 ∨ z = 129))) ∧
    ((∃ s ∈ List.range 46, Tz^[s] z = 189) ∨ Inv (Tz^[45] z)) := by
  decide

/-- Classification of a least hitting time from the finite range. -/
theorem classify_range {z : ℤ} {t : ℕ} (hz1 : 1 ≤ z) (hz2 : z ≤ 129)
    (hhit : Tz^[t] z = 189) (hleast : ∀ s, s < t → Tz^[s] z ≠ 189) :
    (Bpath z t = -3 ∧ z = 56) ∨ (Bpath z t = -2 ∧ (z = 84 ∨ z = 86)) ∨
    (Bpath z t = -1 ∧ (z = 112 ∨ z = 126 ∨ z = 129)) := by
  have hmem : z ∈ Finset.Icc (1 : ℤ) 129 := Finset.mem_Icc.mpr ⟨hz1, hz2⟩
  obtain ⟨hclass, hentry⟩ := finite_check z hmem
  by_cases ht : t ≤ 45
  · exact hclass t (List.mem_range.mpr (by omega)) hhit
  · exfalso
    rcases hentry with ⟨s, hs, hshit⟩ | hInv
    · exact hleast s (by
        have : s < 46 := List.mem_range.mp hs
        omega) hshit
    · exact no_hit_of_Inv_entry (by omega) hInv hhit

/-- A least hitting orbit starts at `z ≥ 56`. -/
theorem z_ge_56 {z : ℤ} {t : ℕ} (hhit : Tz^[t] z = 189)
    (hleast : ∀ s, s < t → Tz^[s] z ≠ 189) : 56 ≤ z := by
  by_contra hcon
  push Not at hcon
  by_cases hz : z ≤ 0
  · have := iterate_nonpos hz t
    rw [hhit] at this
    omega
  · have hclass := classify_range (by omega) (by omega) hhit hleast
    rcases hclass with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl | rfl⟩ <;> omega

/-- Core induction on the least hitting time: size invariant,
lower bound, and classification of the low potential levels. -/
theorem core : ∀ (t : ℕ) (z : ℤ), Tz^[t] z = 189 →
    (∀ s, s < t → Tz^[s] z ≠ 189) →
    56 ≤ z ∧ (2 * z : ℚ) ≤ 387 * (3 / 2 : ℚ) ^ (Bpath z t) ∧
    -3 ≤ Bpath z t ∧
    (Bpath z t = -3 → z = 56) ∧
    (Bpath z t = -2 → z = 84 ∨ z = 86) ∧
    (Bpath z t = -1 → z = 112 ∨ z = 126 ∨ z = 129) := by
  intro t
  induction t with
  | zero =>
    intro z hhit _
    simp only [Function.iterate_zero_apply] at hhit
    subst hhit
    refine ⟨by norm_num, by norm_num [Bpath], by norm_num [Bpath],
      fun h => by norm_num [Bpath] at h, fun h => by norm_num [Bpath] at h,
      fun h => by norm_num [Bpath] at h⟩
  | succ t ih =>
    intro z hhit hleast
    have hhit_y : Tz^[t] (Tz z) = 189 := by
      rwa [Function.iterate_succ_apply] at hhit
    have hleast_y : ∀ s, s < t → Tz^[s] (Tz z) ≠ 189 := by
      intro s hs hcon
      exact hleast (s + 1) (by omega) (by
        rwa [Function.iterate_succ_apply])
    obtain ⟨hy56, hybound, hyB, hy3, hy2, hy1⟩ := ih (Tz z) hhit_y hleast_y
    have hz56 : 56 ≤ z := z_ge_56 hhit hleast
    rw [Bpath_succ]
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- z = k + k even: cost -1, Tz z = 3k
      rw [Tz_even] at hy56 hybound hyB hy3 hy2 hy1
      rw [cost_even, Tz_even]
      set b := Bpath (3 * k) t with hb
      have hb2 : -2 ≤ b := by
        by_contra hcon
        push Not at hcon
        have hb3 : b = -3 := by omega
        have := hy3 hb3
        omega
      have hbound : (2 * (k + k : ℤ) : ℚ) ≤ 387 * (3 / 2 : ℚ) ^ (-1 + b) := by
        have hpow : (3 / 2 : ℚ) ^ (-1 + b) * (3 / 2) = (3 / 2 : ℚ) ^ b := by
          have h := (zpow_add₀ (by norm_num : (3 / 2 : ℚ) ≠ 0) (-1 + b) (1 : ℤ)).symm
          rwa [show -1 + b + 1 = b by ring, zpow_one] at h
        have hybound' : (6 * k : ℚ) ≤ 387 * (3 / 2 : ℚ) ^ b := by
          have h := hybound
          push_cast at h ⊢
          linarith
        push_cast
        linarith
      refine ⟨hz56, hbound, by omega, ?_, ?_, ?_⟩
      · intro hB
        have : b = -2 := by omega
        rcases hy2 this with h | h <;> omega
      · intro hB
        have : b = -1 := by omega
        rcases hy1 this with h | h | h <;> omega
      · intro hB
        -- b = 0; use the size invariant plus the finite classification
        have hz129 : k + k ≤ 129 := by
          have h := hbound
          rw [hB] at h
          norm_num at h
          have h'' : 2 * (k + k) ≤ 258 := by exact_mod_cast h
          omega
        have hclass := classify_range (z := k + k) (t := t + 1)
          (by omega) hz129 hhit hleast
        rw [Bpath_succ, cost_even, Tz_even, ← hb] at hclass
        rcases hclass with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · exact h2
    · -- z = 2k + 1 odd: cost +2, Tz z = k - 8, z = 2 * Tz z + 17
      rw [Tz_odd] at hy56 hybound hyB hy3 hy2 hy1
      rw [cost_odd, Tz_odd]
      set b := Bpath (k - 8) t with hb
      have hbound : (2 * (2 * k + 1 : ℤ) : ℚ) ≤ 387 * (3 / 2 : ℚ) ^ (2 + b) := by
        by_cases hb3 : b = -3
        · have hy : k - 8 = 56 := hy3 hb3
          have hk : k = 64 := by omega
          subst hk
          rw [hb3]
          norm_num
        · have hb2 : -2 ≤ b := by omega
          have hpow : (3 / 2 : ℚ) ^ (2 + b) = (9 / 4) * (3 / 2 : ℚ) ^ b := by
            rw [zpow_add₀ (by norm_num : (3 / 2 : ℚ) ≠ 0)]
            norm_num
          have hge : (4 / 9 : ℚ) ≤ (3 / 2 : ℚ) ^ b := by
            have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3 / 2) hb2
            norm_num at h
            exact h
          have hybound' : (2 * (k - 8) : ℚ) ≤ 387 * (3 / 2 : ℚ) ^ b := by
            have h := hybound
            push_cast at h ⊢
            linarith
          rw [hpow]
          push_cast
          linarith
      refine ⟨hz56, hbound, by omega, ?_, ?_, ?_⟩
      · intro hB; omega
      · intro hB; omega
      · intro hB
        have hb3 : b = -3 := by omega
        have hy : k - 8 = 56 := hy3 hb3
        omega

/-- Basin bound in the `z` coordinate. -/
theorem basin_bound_z {z : ℤ} {t : ℕ} (hhit : Tz^[t] z = 189)
    (hleast : ∀ s, s < t → Tz^[s] z ≠ 189) :
    (-1 ≤ Bpath z t ∨ z = 56 ∨ z = 84 ∨ z = 86) ∧ -3 ≤ Bpath z t := by
  obtain ⟨-, -, hB, h3, h2, -⟩ := core t z hhit hleast
  refine ⟨?_, hB⟩
  by_cases h : -1 ≤ Bpath z t
  · exact Or.inl h
  · right
    have : Bpath z t = -3 ∨ Bpath z t = -2 := by omega
    rcases this with h' | h'
    · exact Or.inl (h3 h')
    · rcases h2 h' with h'' | h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')

/-- Number of odd values among `x, Tx x, …, Tx^[τ-1] x`. -/
def oddCount (x : ℤ) (τ : ℕ) : ℤ :=
  ∑ i ∈ Finset.range τ, if Odd (Tx^[i] x) then 1 else 0

theorem iterate_conjugate (i : ℕ) (x : ℤ) :
    Tz^[i] (-x - 17) = -(Tx^[i] x) - 17 := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, conjugate, ih (Tx x),
      Function.iterate_succ_apply]

theorem cost_conjugate (u : ℤ) :
    cost (-u - 17) = 2 - 3 * (if Odd u then 1 else 0) := by
  rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : -(k + k) - 17 = 2 * (-k - 9) + 1 := by ring
    have h2 : ¬ Odd (k + k) := by
      rintro ⟨j, hj⟩
      omega
    rw [h1, cost_odd, if_neg h2]
    norm_num
  · have h1 : -(2 * k + 1) - 17 = (-k - 9) + (-k - 9) := by ring
    have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [h1, cost_even, if_pos h2]
    norm_num

theorem Bpath_eq (x : ℤ) (τ : ℕ) :
    Bpath (-x - 17) τ = 2 * τ - 3 * oddCount x τ := by
  have hsum : Bpath (-x - 17) τ
      = ∑ i ∈ Finset.range τ,
          (2 - 3 * (if Odd (Tx^[i] x) then (1 : ℤ) else 0)) := by
    unfold Bpath
    apply Finset.sum_congr rfl
    intro i _
    rw [iterate_conjugate, cost_conjugate]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.mul_sum]
  simp [oddCount, nsmul_eq_mul]
  ring

/-- Basin potential bound in the original `x` coordinate, for the
least hitting time `τ` of `-206`. -/
theorem basin_bound {x : ℤ} {τ : ℕ} (hhit : Tx^[τ] x = -206)
    (hleast : ∀ s, s < τ → Tx^[s] x ≠ -206) :
    (x ≠ -73 ∧ x ≠ -101 ∧ x ≠ -103 → -1 ≤ 2 * τ - 3 * oddCount x τ) ∧
    -3 ≤ 2 * τ - 3 * oddCount x τ := by
  have hhit_z : Tz^[τ] (-x - 17) = 189 := by
    rw [iterate_conjugate, hhit]
    norm_num
  have hleast_z : ∀ s, s < τ → Tz^[s] (-x - 17) ≠ 189 := by
    intro s hs hcon
    apply hleast s hs
    rw [iterate_conjugate] at hcon
    omega
  obtain ⟨hmain, hge⟩ := basin_bound_z hhit_z hleast_z
  rw [Bpath_eq] at hmain hge
  refine ⟨fun hx => ?_, hge⟩
  rcases hmain with h | h | h | h
  · exact h
  · exact absurd (by omega : x = -73) hx.1
  · exact absurd (by omega : x = -101) hx.2.1
  · exact absurd (by omega : x = -103) hx.2.2

/-- Existential form: for any `x` reaching `-206`, with `τ` the
least such time, `2τ - 3m ≥ -1` off `{-73, -101, -103}` and
`2τ - 3m ≥ -3` always, where `m = oddCount x τ`. -/
theorem basin_bound_exists {x : ℤ} (h : ∃ t, Tx^[t] x = -206)
    {τ : ℕ} (hτ : τ = Nat.find h) :
    (x ≠ -73 ∧ x ≠ -101 ∧ x ≠ -103 → -1 ≤ 2 * τ - 3 * oddCount x τ) ∧
    -3 ≤ 2 * τ - 3 * oddCount x τ := by
  subst hτ
  exact basin_bound (Nat.find_spec h)
    (fun s hs => Nat.find_min h hs)

#print axioms basin_bound
#print axioms basin_bound_exists

end BasinPotential17Bound
