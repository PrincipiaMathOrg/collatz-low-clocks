import Collatz.Ledger.OddMergerObstruction

/-!
# Eligible minima in an eventually all-odd modular tail

Finite deterministic-state and cost arguments need no injectivity. The residue
model agrees with actual shortcut iteration through each finite all-odd prefix.
No infinite natural all-odd orbit or parity-tail/CRT realization is assumed.
-/

/-!
# Finite-state eligible minima
The residue transition need not be injective. Costs and eligibility before K
are arbitrary; only the stated geometric tail is used.
-/

namespace CollatzConjecture.EligibleMinimum

open Function

/-- Every visited state has an occurrence before the cardinality of the state space. -/
theorem exists_early_same_iterate {X : Type*} [Fintype X]
    (f : X → X) (x : X) (j : ℕ) :
    ∃ i : ℕ, i ≤ j ∧ i < Fintype.card X ∧ f^[i] x = f^[j] x := by
  classical
  have hex : ∃ i : ℕ, f^[i] x = f^[j] x := ⟨j, rfl⟩
  let a := Nat.find hex
  have ha : f^[a] x = f^[j] x := Nat.find_spec hex
  have haj : a ≤ j := Nat.find_min' hex rfl
  have hno (u v : ℕ) (huv : u < v) (hv : v ≤ a)
      (heq : f^[u] x = f^[v] x) : False := by
    have hshift := congrArg (fun y : X => f^[a - v] y) heq
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hv] at hshift
    have hearly : a - v + u < a := by omega
    exact Nat.find_min hex hearly (hshift.trans ha)
  have hinj : Function.Injective (fun t : Fin (a + 1) => f^[t.val] x) := by
    intro u v heq
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact hno u.val v.val huv (by omega) heq
    · exact hno v.val u.val hvu (by omega) heq.symm
  have hcard : a + 1 ≤ Fintype.card X := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun t : Fin (a + 1) => f^[t.val] x) hinj
  exact ⟨a, haj, by omega, ha⟩

/-- Eligibility anywhere on a finite orbit already occurs in its first card X clocks. -/
theorem exists_early_eligible_iterate {X : Type*} [Fintype X]
    (f : X → X) (x : X) (Q : X → Prop)
    (hex : ∃ j : ℕ, Q (f^[j] x)) :
    ∃ i : ℕ, i < Fintype.card X ∧ Q (f^[i] x) := by
  obtain ⟨j, hj⟩ := hex
  obtain ⟨i, _, hi, heq⟩ := exists_early_same_iterate f x j
  exact ⟨i, hi, heq ▸ hj⟩

/-- A geometric tail cannot place the global eligible minimum past K + card X. -/
theorem exists_bounded_eligible_minimum {X : Type*} [Fintype X]
    (f : X → X) (x : X) (Q : X → Prop) (K : ℕ)
    (Eligible : ℕ → Prop) (A : ℕ → ℝ) (c r : ℝ)
    (hc : 0 < c) (hr : 1 < r)
    (htailEligible : ∀ j : ℕ, Eligible (K + j) ↔ Q (f^[j] x))
    (htailCost : ∀ j : ℕ, A (K + j) = c * r ^ j)
    (hex : ∃ t : ℕ, Eligible t) :
    ∃ t : ℕ, t < K + Fintype.card X ∧ Eligible t ∧
      ∀ s : ℕ, Eligible s → A t ≤ A s := by
  classical
  have hdom (s : ℕ) (hs : Eligible s) :
      ∃ t : ℕ, t < K + Fintype.card X ∧ Eligible t ∧ A t ≤ A s := by
    by_cases hsK : s < K
    · exact ⟨s, by omega, hs, le_rfl⟩
    · have hsrep : K + (s - K) = s := by omega
      obtain ⟨i, his, hicard, heq⟩ := exists_early_same_iterate f x (s - K)
      have hqs : Q (f^[s - K] x) :=
        (htailEligible (s - K)).mp (by simpa only [hsrep] using hs)
      have hqi : Q (f^[i] x) := by rwa [heq]
      refine ⟨K + i, Nat.add_lt_add_left hicard K,
        (htailEligible i).mpr hqi, ?_⟩
      calc
        A (K + i) = c * r ^ i := htailCost i
        _ ≤ c * r ^ (s - K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le his) hc.le
        _ = A s := by rw [← htailCost (s - K), hsrep]
  let W : Finset ℕ := (Finset.range (K + Fintype.card X)).filter Eligible
  have hW : W.Nonempty := by
    obtain ⟨s, hs⟩ := hex
    obtain ⟨t, ht, het, _⟩ := hdom s hs
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, het⟩⟩
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image W A hW
  obtain ⟨htbound, het⟩ := Finset.mem_filter.mp ht
  refine ⟨t, Finset.mem_range.mp htbound, het, ?_⟩
  intro s hs
  obtain ⟨v, hv, hev, hcost⟩ := hdom s hs
  exact (htmin v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hev⟩)).trans hcost

end CollatzConjecture.EligibleMinimum

/-!
# The finite all-odd shortcut model modulo an odd modulus
No primality or invertibility of three is assumed.
The map is a finite model, not an assertion of an infinite natural all-odd orbit.
-/

namespace CollatzConjecture.EligibleMinimum

open Function

/-- One formal all-odd shortcut step modulo an odd modulus. -/
def oddTailStep (m : ℕ) (u : ZMod m) : ZMod m :=
  (3 * u + 1) * (((m + 1) / 2 : ℕ) : ZMod m)

/-- The explicit inverse of two works for every odd modulus, including one. -/
theorem oddTailStep_half_inverse (m : ℕ) (hmOdd : ¬Even m) :
    (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
  have hnat : 2 * ((m + 1) / 2) = m + 1 := by
    rw [Nat.even_iff] at hmOdd
    omega
  have hcast := congrArg (fun a : ℕ => (a : ZMod m)) hnat
  simpa using hcast

/-- The modular model agrees with a genuine odd input's shortcut step. -/
theorem oddTailStep_natCast (m : ℕ) (hmOdd : ¬Even m) (n : ℕ) (hnOdd : ¬Even n) :
    oddTailStep m (n : ZMod m) = (shortcutStep n : ZMod m) := by
  have hnat : 2 * shortcutStep n = 3 * n + 1 := by
    rw [shortcutStep, ite_eq_right hnOdd]
    rw [Nat.even_iff] at hnOdd
    omega
  have hcast : (2 : ZMod m) * (shortcutStep n : ZMod m) = 3 * (n : ZMod m) + 1 := by
    simpa using congrArg (fun a : ℕ => (a : ZMod m)) hnat
  unfold oddTailStep
  calc
    (3 * (n : ZMod m) + 1) * (((m + 1) / 2 : ℕ) : ZMod m) =
        ((2 : ZMod m) * (shortcutStep n : ZMod m)) *
          (((m + 1) / 2 : ℕ) : ZMod m) := by rw [hcast]
    _ = (shortcutStep n : ZMod m) *
        ((2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m)) := by ring
    _ = (shortcutStep n : ZMod m) := by rw [oddTailStep_half_inverse m hmOdd, mul_one]

/-- Exact correspondence through a finite all-odd prefix. -/
theorem oddTailStep_iterate_natCast_of_allOdd (m : ℕ) (hmOdd : ¬Even m)
    {F n : ℕ} (hOdd : AllOddShortcutPrefix F n) :
    (oddTailStep m)^[F] (n : ZMod m) = (shortcutStep^[F] n : ZMod m) := by
  induction F with
  | zero => simp
  | succ F ih =>
    have hinit : AllOddShortcutPrefix F n := fun j hj => hOdd j (by omega)
    have hlast : ¬Even (shortcutStep^[F] n) := hOdd F (by omega)
    rw [iterate_succ_apply', ih hinit, oddTailStep_natCast m hmOdd _ hlast,
      iterate_succ_apply']

/-- Every clock up to the stated finite all-odd horizon has the same residue. -/
theorem oddTailStep_iterate_natCast (m : ℕ) (hmOdd : ¬Even m)
    {F n j : ℕ} (hOdd : AllOddShortcutPrefix F n) (hj : j ≤ F) :
    (oddTailStep m)^[j] (n : ZMod m) = (shortcutStep^[j] n : ZMod m) :=
  oddTailStep_iterate_natCast_of_allOdd m hmOdd (fun i hi => hOdd i (by omega))

end CollatzConjecture.EligibleMinimum

namespace CollatzConjecture.EligibleMinimum

open Function

/-- Prefix membership is arbitrary; tail membership fixes the binary residue to -1. -/
def modularEligible {m : ℕ} (K : ℕ)
    (E : ZMod (2 ^ K) → ZMod m → Prop) (initialEligibility : Fin K → Prop)
    (x : ZMod m) (t : ℕ) : Prop :=
  if h : t < K then initialEligibility ⟨t, h⟩
  else E (-1) ((oddTailStep m)^[t - K] x)

theorem modularEligible_tail {m : ℕ} (K : ℕ)
    (E : ZMod (2 ^ K) → ZMod m → Prop) (initialEligibility : Fin K → Prop)
    (x : ZMod m) (j : ℕ) :
    modularEligible K E initialEligibility x (K + j) ↔ E (-1) ((oddTailStep m)^[j] x) := by
  simp [modularEligible, show ¬K + j < K by omega]

/-- The periodic-set eligible minimum occurs before K+m.
Oddness of m is needed for the Collatz interpretation of oddTailStep, but not
for this finite-state cost minimization itself. -/
theorem exists_modular_eligible_minimum (m K : ℕ) (hm : 0 < m)
    (E : ZMod (2 ^ K) → ZMod m → Prop) (initialEligibility : Fin K → Prop)
    (x : ZMod m) (A : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (htailCost : ∀ j : ℕ, A (K + j) = c * (3 / 2 : ℝ) ^ j)
    (hex : ∃ t : ℕ, modularEligible K E initialEligibility x t) :
    ∃ t : ℕ, t < K + m ∧ modularEligible K E initialEligibility x t ∧
      ∀ s : ℕ, modularEligible K E initialEligibility x s → A t ≤ A s := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  have hmin := exists_bounded_eligible_minimum
    (oddTailStep m) x (fun u => E (-1) u) K (modularEligible K E initialEligibility x)
    A c (3 / 2 : ℝ) hc (by norm_num)
    (modularEligible_tail K E initialEligibility x) htailCost hex
  simpa only [ZMod.card] using hmin

end CollatzConjecture.EligibleMinimum
