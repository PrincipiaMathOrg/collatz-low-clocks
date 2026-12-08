import Collatz.Ledger.DyadicInterceptCriticalPrefixes

/-! # The two-branch shortcut dynamics induced by the reconstructed rank blocks -/

namespace CollatzConjecture

open Function

/-- In the coordinate `u = (y+1)/4`, the two allowed transitions between
suffix minima are a single odd step and two odd inputs followed by a halving. -/
def suffixMinStep (u : ℕ) : Option ℕ :=
  if Even u then some (3 * u / 2)
  else if u % 8 = 7 then some ((9 * u + 1) / 8)
  else none

def suffixMinIterate : ℕ → ℕ → Option ℕ
  | 0, u => some u
  | k + 1, u => (suffixMinStep u).bind (suffixMinIterate k)

private theorem suffixMinStep_even {u : ℕ} (hu : Even u) :
    suffixMinStep u = some (3 * u / 2) := by simp [suffixMinStep, hu]

private theorem suffixMinStep_seven {u : ℕ} (hu : u % 8 = 7) :
    suffixMinStep u = some ((9 * u + 1) / 8) := by
  have ho : ¬Even u := by rw [Nat.even_iff]; omega
  simp [suffixMinStep, ho, hu]

theorem suffixMinIterate_add (i j u : ℕ) :
    suffixMinIterate (i + j) u = (suffixMinIterate i u).bind (suffixMinIterate j) := by
  induction i generalizing u with
  | zero => simp [suffixMinIterate]
  | succ i ih =>
    simp only [Nat.succ_add, suffixMinIterate]
    cases h : suffixMinStep u with
    | none => rfl
    | some v => exact ih v

/-- The two possible incoming branches have disjoint terminal ternary
classes. The target recovers its unique predecessor whenever one exists. -/
theorem suffixMinStep_eq_some_iff (u v : ℕ) :
    suffixMinStep u = some v ↔
      (v % 3 = 0 ∧ u = 2 * v / 3) ∨ (v % 9 = 8 ∧ u = (8 * v - 1) / 9) := by
  unfold suffixMinStep
  split_ifs with he h7
  · rw [Nat.even_iff] at he
    simp only [Option.some.injEq]
    omega
  · rw [Nat.even_iff] at he
    simp only [Option.some.injEq]
    omega
  · rw [Nat.even_iff] at he
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      omega

private theorem suffixMinStep_shortcut {u v : ℕ} (hu : 0 < u)
    (h : suffixMinStep u = some v) :
    u < v ∧ ∃ t : ℕ, shortcutStep^[t] (4*u - 1) = 4*v - 1 := by
  have ho {a : ℕ} (ha : a % 2 = 1) : ¬Even a := by rw [Nat.even_iff]; omega
  have h1 : shortcutStep (4*u - 1) = 6*u - 1 := by
    rw [shortcutStep, ite_eq_right (ho (by omega))]
    omega
  by_cases he : Even u
  · have hv := Option.some.inj ((suffixMinStep_even he).symm.trans h)
    rw [Nat.even_iff] at he
    refine ⟨by omega, 1, ?_⟩
    rw [iterate_one, h1]
    omega
  · have h7 : u % 8 = 7 := by
      by_contra hnot
      simp [suffixMinStep, he, hnot] at h
    have hv := Option.some.inj ((suffixMinStep_seven h7).symm.trans h)
    have h2 : shortcutStep (6*u - 1) = 9*u - 1 := by
      rw [shortcutStep, ite_eq_right (ho (by omega))]
      omega
    have h3 : shortcutStep (9*u - 1) = (9*u - 1) / 2 := by
      have hev : Even (9*u - 1) := by rw [Nat.even_iff]; omega
      rw [shortcutStep, ite_eq_left hev]
    refine ⟨by omega, 3, ?_⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, iterate_succ_apply', iterate_succ_apply',
      iterate_one, h1, h2, h3]
    omega

private theorem suffixMinIterate_shortcut {k u v : ℕ} (hu : 0 < u)
    (hkv : suffixMinIterate k u = some v) :
    u + k ≤ v ∧ ∃ t : ℕ, shortcutStep^[t] (4*u - 1) = 4*v - 1 := by
  induction k generalizing u v with
  | zero =>
    have h₀ : u = v := Option.some.inj hkv
    subst v
    exact ⟨by simp, 0, rfl⟩
  | succ k ih =>
    cases hfirst : suffixMinStep u with
    | none => simp [suffixMinIterate, hfirst] at hkv
    | some w =>
      have hrest : suffixMinIterate k w = some v := by
        simpa [suffixMinIterate, hfirst] using hkv
      obtain ⟨hw, s, hs⟩ := suffixMinStep_shortcut hu hfirst
      obtain ⟨hv, t, ht⟩ := ih (u := w) (v := v) (lt_trans hu hw) hrest
      exact ⟨by omega, t+s, by rw [iterate_add_apply, hs, ht]⟩

/-- Every indefinitely defined positive trajectory of the restricted map gives
an unbounded ordinary Collatz orbit. -/
theorem hasUnboundedOrbit_of_all_suffixMinIterates {u : ℕ} (hu : 0 < u)
    (h : ∀ k : ℕ, ∃ v, suffixMinIterate k u = some v) :
    HasUnboundedOrbit (4*u - 1) := by
  intro B
  obtain ⟨v, hv⟩ := h (B+1)
  obtain ⟨hr, t, ht⟩ := suffixMinIterate_shortcut hu hv
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate t (4*u - 1)
  refine ⟨j, ?_⟩
  rw [hj, ht]
  omega

namespace LeastShifted.R2

private theorem suffixMinIterate_of_modularTest {d p z : ℕ} (hs : Shape d p)
    (hm : ModularTest d p z) :
    ∃ k ≥ 2, suffixMinIterate k (z / 4) = some ((shortcutStep^[d] (z-1)+1) / 4) := by
  have hr := (modularTest_iff_residue hs).mp hm
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl
  · norm_num [seedResidue] at hr
    have hr' := Nat.mod_add_div z 64
    rw [hr] at hr'
    let t := z / 64
    have hz : z / 4 = 7+16*t := by dsimp [t]; omega
    have hout : (shortcutStep^[4] (z-1)+1)/4 = 12+27*t := by
      rw [endpoint_4_2 hr]; dsimp [t]; omega
    have h1 : suffixMinStep (7+16*t) = some (8+18*t) := by
      rw [suffixMinStep_seven (by omega)]
      congr 1
      omega
    have h2 : suffixMinStep (8+18*t) = some (12+27*t) := by
      rw [suffixMinStep_even (Nat.even_iff.mpr (by omega))]
      congr 1
      omega
    exact ⟨2, le_rfl, by rw [hz, hout]; simp [suffixMinIterate, h1, h2]⟩
  · norm_num [seedResidue] at hr
    have hr' := Nat.mod_add_div z 64
    rw [hr] at hr'
    let t := z / 64
    have hz : z / 4 = 10+16*t := by dsimp [t]; omega
    have hout : (shortcutStep^[4] (z-1)+1)/4 = 17+27*t := by
      rw [endpoint_4_3 hr]; dsimp [t]; omega
    have h1 : suffixMinStep (10+16*t) = some (15+24*t) := by
      rw [suffixMinStep_even (Nat.even_iff.mpr (by omega))]
      congr 1
      omega
    have h2 : suffixMinStep (15+24*t) = some (17+27*t) := by
      rw [suffixMinStep_seven (by omega)]
      congr 1
      omega
    exact ⟨2, le_rfl, by rw [hz, hout]; simp [suffixMinIterate, h1, h2]⟩
  · norm_num [seedResidue] at hr
    have hr' := Nat.mod_add_div z 128
    rw [hr] at hr'
    let t := z / 128
    have hz : z / 4 = 26+32*t := by dsimp [t]; omega
    have hout : (shortcutStep^[5] (z-1)+1)/4 = 66+81*t := by
      rw [endpoint_5_3 hr]; dsimp [t]; omega
    have h1 : suffixMinStep (26+32*t) = some (39+48*t) := by
      rw [suffixMinStep_even (Nat.even_iff.mpr (by omega))]
      congr 1
      omega
    have h2 : suffixMinStep (39+48*t) = some (44+54*t) := by
      rw [suffixMinStep_seven (by omega)]
      congr 1
      omega
    have h3 : suffixMinStep (44+54*t) = some (66+81*t) := by
      rw [suffixMinStep_even (Nat.even_iff.mpr (by omega))]
      congr 1
      omega
    exact ⟨3, by decide, by rw [hz, hout]; simp [suffixMinIterate, h1, h2, h3]⟩
  · norm_num [seedResidue] at hr
    have hr' := Nat.mod_add_div z 128
    rw [hr] at hr'
    let t := z / 128
    have hz : z / 4 = 28+32*t := by dsimp [t]; omega
    have hout : (shortcutStep^[5] (z-1)+1)/4 = 71+81*t := by
      rw [endpoint_5_4 hr]; dsimp [t]; omega
    have h1 : suffixMinStep (28+32*t) = some (42+48*t) := by
      rw [suffixMinStep_even (Nat.even_iff.mpr (by omega))]
      congr 1
      omega
    have h2 : suffixMinStep (42+48*t) = some (63+72*t) := by
      rw [suffixMinStep_even (Nat.even_iff.mpr (by omega))]
      congr 1
      omega
    have h3 : suffixMinStep (63+72*t) = some (71+81*t) := by
      rw [suffixMinStep_seven (by omega)]
      congr 1
      omega
    exact ⟨3, by decide, by rw [hz, hout]; simp [suffixMinIterate, h1, h2, h3]⟩

/-- A passing dyadic clock produces an indefinitely defined orbit of the
two-branch restricted map from every rank of that clock. -/
theorem ModularClock.all_suffixMinIterates {θ : ℝ} (C : ModularClock θ) (m k : ℕ) :
    ∃ v, suffixMinIterate k (C.seed m / 4) = some v := by
  have hblock (i : ℕ) : ∃ l ≥ 2,
      suffixMinIterate l (C.seed i / 4) = some (C.seed (i+1) / 4) := by
    have h := suffixMinIterate_of_modularTest (C.shape i) (C.test i)
    rwa [C.adjacent_seed i] at h
  have hlong (H i : ℕ) : ∃ l ≥ H,
      suffixMinIterate l (C.seed i / 4) = some (C.seed (i+H) / 4) := by
    induction H generalizing i with
    | zero => exact ⟨0, le_rfl, by simp [suffixMinIterate]⟩
    | succ H ih =>
      obtain ⟨l, hl, ha⟩ := hblock i
      obtain ⟨r, hr, hb⟩ := ih (i+1)
      refine ⟨l+r, by omega, ?_⟩
      rw [suffixMinIterate_add, ha]
      change suffixMinIterate r (C.seed (i+1) / 4) = some (C.seed (i+(H+1)) / 4)
      simpa only [Nat.add_assoc, Nat.add_comm 1 H] using hb
  obtain ⟨l, hl, he⟩ := hlong k m
  rw [← Nat.add_sub_of_le hl, suffixMinIterate_add] at he
  cases h : suffixMinIterate k (C.seed m / 4) with
  | none => simp [h] at he
  | some v => exact ⟨v, rfl⟩

/-- The canonical intercept reconstruction therefore inherits any universal
termination proof for the explicitly guarded two-branch dynamics. -/
theorem intercept_tests_suffixMinIterates
    (M : ℕ) (b : ℝ) (d p : ℕ → ℕ)
    (ha : ∀ m, Allowed clockTheta (interceptPhase M b m) (d m) (p m))
    (ht : ∀ m, ModularTest (d m) (p m) ⌊dyadicHeight M m (interceptPhase M b m)⌋₊)
    (m k : ℕ) :
    ∃ v, suffixMinIterate k (⌊dyadicHeight M m (interceptPhase M b m)⌋₊ / 4) = some v :=
  ModularClock.all_suffixMinIterates
    (ModularClock.ofDyadicTests clockTheta M (interceptPhase M b) d p
      clockTheta_pos clockTheta_lt_third clockTheta_scale ha (interceptPhase_next M b) ht) m k

end LeastShifted.R2
end CollatzConjecture
