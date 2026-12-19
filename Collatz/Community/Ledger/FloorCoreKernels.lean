import Collatz.Community.Ledger.NegativeFloorKernelCriterion
import Collatz.Community.Ledger.FloorCorePeriod
import Collatz.Community.Ledger.KernelPredecessorShift

namespace CollatzConjecture.FloorCoreKernels

open KernelSectionTransport NegativeFloorBinarySection FloorCorePeriod
open private clock_exists from Collatz.Community.Ledger.NegativeFloorKernelCriterion
open private halves minus_run from Collatz.Community.Ledger.TriplingBareNegativeOne48

/-- The kernel of a sequence under base-three sections. -/
def ternarySections {α : Type*} (f : ℕ → α) : Set (ℕ → α) :=
  {g | ∃ e r : ℕ, r < 3 ^ e ∧ g = fun n => f (3 ^ e * n + r)}

def TerFinite {α : Type*} (f : ℕ → α) : Prop := (ternarySections f).Finite

private theorem unit_clock (e r : ℕ) (hu : ¬ 3 ∣ r) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 ^ e ∣ 2 ^ k * r + 1 := by
  have hmod : r % 3 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  by_cases htwo : r % 3 = 2
  · obtain ⟨k, hk, hd⟩ := clock_exists e 1 (r / 3)
    refine ⟨k, hk, ?_⟩
    rwa [show 3 * (r / 3) + 2 = r by omega] at hd
  · have h : 3 * (2 * r / 3) + 2 = 2 * r := by omega
    obtain ⟨k, hk, hd⟩ := clock_exists e 1 (2 * r / 3)
    rw [h, ← mul_assoc, ← pow_succ] at hd
    exact ⟨k + 1, by omega, hd⟩

private theorem deep_section {P H : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (unit : ∀ n, 0 < n → ¬ 3 ∣ n → (H n ↔ P n))
    {e r : ℕ} (hr : r < 3 ^ e) (hu : ¬ 3 ∣ r)
    (floor : ∀ n, 0 < n → (P (3 ^ e * n - 1) ↔ H n)) :
    (fun n => H (3 ^ e * n + r)) ∈ binarySections H := by
  obtain ⟨k, hk, ⟨c, hc⟩⟩ := unit_clock e r hu
  have hpow : 1 < (2 : ℕ) ^ k :=
    (show 1 < (2 : ℕ) ^ 1 by decide).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hpos : 0 < c := by
    by_contra! h
    simp [show c = 0 by omega] at hc
  have hbound : c < 2 ^ k := by
    have h₁ := Nat.mul_le_mul_left (2 ^ k) (show r + 1 ≤ 3 ^ e by omega)
    have h₂ : 0 < 3 ^ e := by positivity
    by_contra! h
    have h₃ := Nat.mul_le_mul_left (3 ^ e) h
    nlinarith
  have hrpos : 0 < r := Nat.pos_of_ne_zero (fun h => hu (by simp [h]))
  have he : 1 ≤ e := by
    by_contra! h
    simp [show e = 0 by omega] at hr
    omega
  refine ⟨k, c, hbound, funext fun n => propext ?_⟩
  have hx : 0 < 3 ^ e * n + r := by omega
  have hy : 0 < 2 ^ k * n + c := by omega
  have hd : 3 ∣ 3 ^ e * n := dvd_mul_of_dvd_left (by
    simpa only [pow_one] using Nat.pow_dvd_pow 3 he) _
  have hxu : ¬ 3 ∣ 3 ^ e * n + r := fun h => hu ((Nat.dvd_add_iff_right hd).mpr h)
  have scale : 2 ^ k * (3 ^ e * n + r) = 3 ^ e * (2 ^ k * n + c) - 1 := by
    have h : 2 ^ k * (3 ^ e * n + r) + 1 = 3 ^ e * (2 ^ k * n + c) := by
      calc
        _ = 3 ^ e * (2 ^ k * n) + (2 ^ k * r + 1) := by ring
        _ = _ := by rw [hc, Nat.mul_add]
    omega
  have hlabel := floor _ hy
  rw [← scale] at hlabel
  exact (unit _ hx hxu).trans ((halves hp k _).symm.trans hlabel)

/-- Under ternary scale invariance, primitive deep ternary sections suffice. -/
theorem terFinite_of_deep_sections {α : Type*} {H : ℕ → α} (hb : BinFinite H)
    (scale : ∀ n, H (3 * n) = H n) (G : ℕ)
    (deep : ∀ e r : ℕ, G ≤ e → r < 3 ^ e → ¬ 3 ∣ r →
      (fun n => H (3 ^ e * n + r)) ∈ binarySections H) : TerFinite H := by
  classical
  let small (p : Σ e : Fin G, Fin (3 ^ e.val)) (n : ℕ) := H (3 ^ p.1.val * n + p.2.val)
  refine ((Set.finite_range small).union hb).subset ?_
  rintro _ ⟨e, r, hr, rfl⟩
  induction e generalizing r with
  | zero =>
    have h : r = 0 := by simpa using hr
    subst r
    exact Or.inr ⟨0, 0, by decide, by simp⟩
  | succ e ih =>
    by_cases hsmall : e + 1 < G
    · exact Or.inl ⟨⟨⟨e + 1, hsmall⟩, ⟨r, hr⟩⟩, rfl⟩
    by_cases hd : 3 ∣ r
    · obtain ⟨s, rfl⟩ := hd
      have hs : s < 3 ^ e := by rw [pow_succ] at hr; omega
      have eqn : (fun n => H (3 ^ (e + 1) * n + 3 * s)) = fun n => H (3 ^ e * n + s) := by
        funext n
        rw [show 3 ^ (e + 1) * n + 3 * s = 3 * (3 ^ e * n + s) by rw [pow_succ]; ring, scale]
      rw [eqn]
      exact ih s hs
    exact Or.inr (deep _ _ (by omega) hr hd)

/-- A binary-finite shortcut label has a binary-finite normalized core under the floor. -/
theorem binFinite_coreLabel {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ}
    (floor : Floor P G) (hb : BinFinite P) : BinFinite (coreLabel P G) := by
  apply KernelPredecessorShift.binFinite_of_succ
  have hc := (NegativeFloorKernelCriterion.binFinite_iff_column hp floor 0).mp hb
  have hp_all (n : ℕ) : P n ↔ P (shortcutStep n) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, shortcutStep]
    · exact hp n h
  have hfun : (fun n => coreLabel P G (n + 1)) = column P G 0 := by
    funext n
    apply propext
    have heq : 2 ^ G * (n + 1) - 1 = 2 ^ G * n + (2 ^ G - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have : 0 < (2 : ℕ) ^ G := by positivity
      omega
    simpa only [coreLabel, column, Nat.zero_lt_succ, true_and, Nat.add_zero, heq] using
      (minus_run hp_all G (n + 1) (Nat.zero_lt_succ n)).symm
  rwa [hfun]

/-- Every deep primitive ternary section of the normalized core is a binary section. -/
theorem terFinite_coreLabel {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ}
    (floor : Floor P G) (hb : BinFinite (coreLabel P G)) : TerFinite (coreLabel P G) := by
  apply terFinite_of_deep_sections hb (fun n => propext (coreLabel_mul_three floor n)) G
  intro e r he hr hu
  have hp_all (n : ℕ) : P n ↔ P (shortcutStep n) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, shortcutStep]
    · exact hp n h
  apply deep_section hp_all (fun _ hn hunit => coreLabel_of_unit floor hn hunit) hr hu
  intro n hn
  simpa only [Nat.add_sub_of_le he] using coreLabel_plateau floor (e - G) n hn

end CollatzConjecture.FloorCoreKernels
