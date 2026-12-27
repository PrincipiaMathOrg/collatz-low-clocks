-- LiftResidue.lean
-- Finite core for lean-b308ce6cf97b (Sigma+ census lift state, note n-c0327dbc32).
-- Shortcut step T(x) = x/2 if x even, (3x+1)/2 if x odd. Lift state
-- (xa, xh, da, dh) with odd da, dh; census child for c in {0,1} is
-- (xa + c*da, xh + c*dh), updated steps da' = da * (3 if child odd else 1).
--
-- (a) One-step sufficiency: residues mod 2^L of (xa, xh, da, dh) determine
-- child parities, next states mod 2^(L-1), and updated steps mod 2^(L-1);
-- by induction they determine all child parities for L census steps, with
-- the state after t steps determined mod 2^(L-t).
-- (b) da/dh residues are essential: xa = 0 with da = 1 vs da' = 5 agree
-- mod 16 in xa, but T(1) = 2 and T(5) = 8 are not congruent mod 8, so the
-- mod-2^(L-1) conclusion fails without the da congruence. (Immediate child
-- parities in this example agree, both odd; it is the next-state residue
-- mod 2^(L-1) that differs.)
--
-- Scope: this finite congruence core only. The analytic U-ratio /
-- supermartingale part is out of scope. Both row-314 callbacks and
-- ChartAsk remain open; nothing here proves or closes the conjecture.
import Mathlib

set_option maxHeartbeats 1600000

namespace CollatzConjecture.LiftResidue

/-- Shortcut step: halve if even, otherwise (3x+1)/2. -/
def Tstep (x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + 1) / 2

/-- Step multiplier for an odd-step counter: 1 if the child is even, else 3. -/
def stepMul (x : ℕ) : ℕ := if Even x then 1 else 3

lemma stepMul_odd (x : ℕ) : Odd (stepMul x) := by
  unfold stepMul
  split_ifs with h
  · exact odd_one
  · exact ⟨1, rfl⟩

lemma pow_two_sub_one (hL : 1 ≤ L) : (2 : ℕ) ^ L = 2 ^ (L - 1) * 2 := by
  conv_lhs => rw [← Nat.sub_add_cancel hL]
  rw [pow_succ]

/-- Congruence mod 2^L implies congruence mod 2^(L-1). -/
lemma modEq_pow_mono {L a b : ℕ} (hL : 1 ≤ L) (h : a ≡ b [MOD 2 ^ L]) :
    a ≡ b [MOD 2 ^ (L - 1)] := by
  have hdvd : (2 : ℕ) ^ (L - 1) ∣ 2 ^ L :=
    ⟨2, by rw [pow_two_sub_one hL]⟩
  rcases le_total a b with hab | hab
  · exact (Nat.modEq_iff_dvd' hab).mpr
      (dvd_trans hdvd ((Nat.modEq_iff_dvd' hab).mp h))
  · exact ((Nat.modEq_iff_dvd' hab).mpr
      (dvd_trans hdvd ((Nat.modEq_iff_dvd' hab).mp h.symm))).symm

/-- One-step core in the increasing case: x ≤ x', x ≡ x' mod 2^L. -/
lemma Tstep_modEq_of_le {L x x' : ℕ} (hL : 1 ≤ L) (hle : x ≤ x')
    (h : x ≡ x' [MOD 2 ^ L]) :
    (Even x ↔ Even x') ∧ Tstep x ≡ Tstep x' [MOD 2 ^ (L - 1)] := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hdvd : (2 : ℕ) ^ L ∣ k := by
    have hd := (Nat.modEq_iff_dvd' hle).mp h
    rwa [hk, Nat.add_sub_cancel_left] at hd
  obtain ⟨t, ht⟩ := hdvd
  have hx' : x' = x + 2 * (2 ^ (L - 1) * t) := by
    rw [hk, ht, pow_two_sub_one hL]; ring
  have hpar : Even x ↔ Even x' := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r + 2 ^ (L - 1) * t, by rw [hx', hr]; ring⟩
    · rintro ⟨r, hr⟩
      exact ⟨r - 2 ^ (L - 1) * t, by omega⟩
  refine ⟨hpar, ?_⟩
  by_cases hxE : Even x
  · have hx'E : Even x' := hpar.mp hxE
    have e1 : Tstep x = x / 2 := by unfold Tstep; rw [if_pos hxE]
    have e2 : Tstep x' = x' / 2 := by unfold Tstep; rw [if_pos hx'E]
    obtain ⟨a, ha⟩ := hxE
    have hx2 : x = 2 * a := by rw [ha]; ring
    have key : x' = 2 * (a + 2 ^ (L - 1) * t) := by
      rw [hx', hx2]; ring
    have hdiv : x' / 2 = x / 2 + 2 ^ (L - 1) * t := by
      rw [key, hx2, Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2),
        Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2)]
    rw [e1, e2, hdiv]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      ⟨t, by rw [Nat.add_sub_cancel_left]⟩
  · have hx'O : Odd x := Nat.not_even_iff_odd.mp hxE
    have hx'E : ¬ Even x' := fun he => hxE (hpar.mpr he)
    have e1 : Tstep x = (3 * x + 1) / 2 := by unfold Tstep; rw [if_neg hxE]
    have e2 : Tstep x' = (3 * x' + 1) / 2 := by unfold Tstep; rw [if_neg hx'E]
    obtain ⟨a, _ha⟩ := hx'O
    have key : 3 * x' + 1 = (3 * x + 1) + 2 * (3 * (2 ^ (L - 1) * t)) := by
      rw [hx']; ring
    have hdiv : (3 * x' + 1) / 2 = (3 * x + 1) / 2 + 3 * (2 ^ (L - 1) * t) := by
      rw [key, Nat.add_mul_div_left _ _ (by norm_num : (0 : ℕ) < 2)]
    rw [e1, e2, hdiv]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      ⟨3 * t, by rw [Nat.add_sub_cancel_left]; ring⟩

/-- One-step core: x ≡ x' mod 2^L (L ≥ 1) gives agreeing parity and
Tstep values congruent mod 2^(L-1). -/
lemma Tstep_modEq {L x x' : ℕ} (hL : 1 ≤ L) (h : x ≡ x' [MOD 2 ^ L]) :
    (Even x ↔ Even x') ∧ Tstep x ≡ Tstep x' [MOD 2 ^ (L - 1)] := by
  rcases le_total x x' with hle | hle
  · exact Tstep_modEq_of_le hL hle h
  · exact ⟨(Tstep_modEq_of_le hL hle h.symm).1.symm,
      (Tstep_modEq_of_le hL hle h.symm).2.symm⟩

/-- One lift step: congruence transfer at level L to level L-1. -/
theorem liftStep_one {L : ℕ} (hL : 1 ≤ L) {xa xh da dh xa' xh' da' dh' : ℕ}
    (hxa : xa ≡ xa' [MOD 2 ^ L]) (hxh : xh ≡ xh' [MOD 2 ^ L])
    (hda : da ≡ da' [MOD 2 ^ L]) (hdh : dh ≡ dh' [MOD 2 ^ L])
    (hdaOdd : Odd da) (hdhOdd : Odd dh) (hda'Odd : Odd da') (hdh'Odd : Odd dh')
    (c : ℕ) :
    (Even (xa + c * da) ↔ Even (xa' + c * da')) ∧
    (Even (xh + c * dh) ↔ Even (xh' + c * dh')) ∧
    Tstep (xa + c * da) ≡ Tstep (xa' + c * da') [MOD 2 ^ (L - 1)] ∧
    Tstep (xh + c * dh) ≡ Tstep (xh' + c * dh') [MOD 2 ^ (L - 1)] ∧
    da * stepMul (xa + c * da) ≡ da' * stepMul (xa' + c * da') [MOD 2 ^ (L - 1)] ∧
    dh * stepMul (xh + c * dh) ≡ dh' * stepMul (xh' + c * dh') [MOD 2 ^ (L - 1)] ∧
    Odd (da * stepMul (xa + c * da)) ∧ Odd (dh * stepMul (xh + c * dh)) ∧
    Odd (da' * stepMul (xa' + c * da')) ∧ Odd (dh' * stepMul (xh' + c * dh')) := by
  have hca : xa + c * da ≡ xa' + c * da' [MOD 2 ^ L] :=
    hxa.add ((Nat.ModEq.refl c).mul hda)
  have hch : xh + c * dh ≡ xh' + c * dh' [MOD 2 ^ L] :=
    hxh.add ((Nat.ModEq.refl c).mul hdh)
  obtain ⟨hparA, hmodA⟩ := Tstep_modEq hL hca
  obtain ⟨hparB, hmodB⟩ := Tstep_modEq hL hch
  have hsmA : stepMul (xa + c * da) = stepMul (xa' + c * da') := by
    unfold stepMul
    by_cases he : Even (xa + c * da)
    · rw [if_pos he, if_pos (hparA.mp he)]
    · rw [if_neg he, if_neg (fun hb => he (hparA.mpr hb))]
  have hsmB : stepMul (xh + c * dh) = stepMul (xh' + c * dh') := by
    unfold stepMul
    by_cases he : Even (xh + c * dh)
    · rw [if_pos he, if_pos (hparB.mp he)]
    · rw [if_neg he, if_neg (fun hb => he (hparB.mpr hb))]
  refine ⟨hparA, hparB, hmodA, hmodB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsmA]; exact (modEq_pow_mono hL hda).mul (Nat.ModEq.refl _)
  · rw [hsmB]; exact (modEq_pow_mono hL hdh).mul (Nat.ModEq.refl _)
  · exact hdaOdd.mul (stepMul_odd _)
  · exact hdhOdd.mul (stepMul_odd _)
  · exact hda'Odd.mul (stepMul_odd _)
  · exact hdh'Odd.mul (stepMul_odd _)

/-- Lift state (xa, xh, da, dh). -/
def State := ℕ × ℕ × ℕ × ℕ

/-- Even/odd child values. -/
def childA (s : State) (c : ℕ) : ℕ := s.1 + c * s.2.2.1

def childB (s : State) (c : ℕ) : ℕ := s.2.1 + c * s.2.2.2

/-- One simultaneous lift step for the pair (xa, xh) with counters (da, dh). -/
def liftStep (s : State) (c : ℕ) : State :=
  (Tstep (childA s c), Tstep (childB s c),
   s.2.2.1 * stepMul (childA s c), s.2.2.2 * stepMul (childB s c))

/-- Componentwise congruence of lift states modulo m. -/
def StateCongr (m : ℕ) (s s' : State) : Prop :=
  s.1 ≡ s'.1 [MOD m] ∧ s.2.1 ≡ s'.2.1 [MOD m] ∧
  s.2.2.1 ≡ s'.2.2.1 [MOD m] ∧ s.2.2.2 ≡ s'.2.2.2 [MOD m]

/-- Iterate lift steps with a choice sequence cs (each cs i in {0,1} in use). -/
def liftIter : ℕ → (ℕ → ℕ) → State → State
  | 0, _, s => s
  | t + 1, cs, s => liftIter t (fun i => cs (i + 1)) (liftStep s (cs 0))

/-- L-step sufficiency: states congruent mod 2^L (odd counters) agree on
every child parity for L census steps, and after t ≤ L steps their states
are congruent mod 2^(L-t). -/
theorem liftIter_spec : ∀ (t : ℕ) (cs : ℕ → ℕ) (s s' : State) (L : ℕ), t ≤ L →
    StateCongr (2 ^ L) s s' → Odd s.2.2.1 → Odd s.2.2.2 →
    Odd s'.2.2.1 → Odd s'.2.2.2 →
    (∀ i < t, (Even (childA (liftIter i cs s) (cs i)) ↔
      Even (childA (liftIter i cs s') (cs i))) ∧
      (Even (childB (liftIter i cs s) (cs i)) ↔
      Even (childB (liftIter i cs s') (cs i)))) ∧
    StateCongr (2 ^ (L - t)) (liftIter t cs s) (liftIter t cs s') ∧
    Odd (liftIter t cs s).2.2.1 ∧ Odd (liftIter t cs s).2.2.2 ∧
    Odd (liftIter t cs s').2.2.1 ∧ Odd (liftIter t cs s').2.2.2 := by
  intro t
  induction t with
  | zero =>
    intro cs s s' L _ hcong h1 h2 h3 h4
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i),
      by simpa [liftIter] using hcong, h1, h2, h3, h4⟩
  | succ t ih =>
    intro cs s s' L ht hcong h1 h2 h3 h4
    obtain ⟨xa, xh, da, dh⟩ := s
    obtain ⟨xa', xh', da', dh'⟩ := s'
    obtain ⟨hxa, hxh, hda, hdh⟩ := hcong
    have hL : 1 ≤ L := by omega
    obtain ⟨hpA, hpB, hmA, hmB, hmdA, hmdB, ho1, ho2, ho3, ho4⟩ :=
      liftStep_one hL hxa hxh hda hdh h1 h2 h3 h4 (cs 0)
    have hcong1 : StateCongr (2 ^ (L - 1)) (liftStep (xa, xh, da, dh) (cs 0))
        (liftStep (xa', xh', da', dh') (cs 0)) :=
      ⟨hmA, hmB, hmdA, hmdB⟩
    obtain ⟨hpar, hcongT, ho1T, ho2T, ho3T, ho4T⟩ :=
      ih (fun i => cs (i + 1)) (liftStep (xa, xh, da, dh) (cs 0))
        (liftStep (xa', xh', da', dh') (cs 0)) (L - 1) (by omega) hcong1
        ho1 ho2 ho3 ho4
    simp only [liftIter]
    refine ⟨?_, ?_, ho1T, ho2T, ho3T, ho4T⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hpA, hpB⟩
      | succ j => exact hpar j (by omega)
    · rw [show L - (t + 1) = L - 1 - t by omega]
      exact hcongT

/-- Essentiality of the da/dh residues (part b), L = 4: with xa = xa' = 0
(congruent mod 16), odd da = 1 and da' = 5 are not congruent mod 16; the
children 1 and 5 are both odd, but Tstep 1 = 2 and Tstep 5 = 8 are not
congruent mod 2^(4-1) = 8. Hence the mod-2^(L-1) conclusion of (a) fails
if the da congruence hypothesis is dropped. -/
theorem da_essential :
    (0 : ℕ) ≡ 0 [MOD 2 ^ 4] ∧ Odd (1 : ℕ) ∧ Odd (5 : ℕ) ∧
    ¬ ((1 : ℕ) ≡ 5 [MOD 2 ^ 4]) ∧
    Odd (0 + 1 * 1) ∧ Odd (0 + 1 * 5) ∧
    ¬ (Tstep (0 + 1 * 1) ≡ Tstep (0 + 1 * 5) [MOD 2 ^ (4 - 1)]) := by
  have hT1 : Tstep (0 + 1 * 1) = 2 := by decide
  have hT5 : Tstep (0 + 1 * 5) = 8 := by decide
  refine ⟨Nat.ModEq.refl 0, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · norm_num [Nat.ModEq]
  · rw [hT1, hT5]
    norm_num [Nat.ModEq]

#print axioms liftIter_spec
#print axioms da_essential
#print axioms liftStep_one

end CollatzConjecture.LiftResidue
