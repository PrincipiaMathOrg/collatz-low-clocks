import Mathlib
import Collatz.Community.Ledger.Row314ExceptionalOwnerSieve
import Collatz.Community.Ledger.Row314ExceptionalOwnerProjection

/-!
Sieve phase containment for exceptional menu forms 7, 8, 9, 12, 16, 22
(part lean-23600053b436).

Caller classes mod `M = 226492416` that are already contained in a
97-phase sieve ray (phase modulus divides `M`) give `¬Keep` for every
caller in the class, via `Row314ExceptionalOwnerSieve.not_keep`.
Classes not contained at mod-`M` level need full progression
containment (`not_keep_of_progression`); form 22 residual class
`65905714 mod M` is the MiddleOwner/Paid region, recorded here as
exact arithmetic. The full audit (bad-ray pullback for the six form
targets) is not reproved here.
-/

namespace CollatzConjecture.ExceptionalSieveContainment

open Row314GraphModularAvoid (Ray In)
open Row314TwoFamilyIndependentPointed (Keep)

/-- Caller classes mod M contained in a sieve phase at mod-M level
(forms 7, 8, 9, 12, 16, 22; design-excmenu.out.txt). -/
def containedClasses : List ℕ :=
  [6566194, 12957490, 13710898, 28087858, 82063666, 99829810,
   143103538, 155752498, 163952434, 196775218,
   55627570,
   43612210, 48591154, 124088626, 159328306,
   17733682, 28882738, 42243634, 46674226, 134919730, 179877682,
   197669170, 206804530,
   30285874, 98875954, 181280818,
   19249714, 141403186]

/-- The four owner phases occur in the 97 sieve phases. -/
theorem owners_subset_phases :
    ∀ r ∈ Row314ExceptionalOwnerProjection.owners,
      r ∈ Row314ExceptionalOwnerSieve.phases := by
  decide +kernel

/-- Every contained caller class lies in some sieve phase. -/
theorem contained_check :
    containedClasses.all (fun c =>
      Row314ExceptionalOwnerSieve.phases.any (fun p =>
        decide (226492416 % p.2 = 0 ∧ c % p.2 = p.1 % p.2))) = true := by
  decide +kernel

/-- `¬Keep` for every caller in a contained class. -/
theorem not_keep_of_contained_class {c b : ℕ}
    (hc : c ∈ containedClasses) (hb : b % 226492416 = c) :
    ¬ Keep b := by
  have hall := List.all_eq_true.mp contained_check c hc
  obtain ⟨p, hp, hok⟩ := List.any_eq_true.mp hall
  obtain ⟨hdvd, hcong⟩ : 226492416 % p.2 = 0 ∧ c % p.2 = p.1 % p.2 :=
    of_decide_eq_true hok
  apply Row314ExceptionalOwnerSieve.not_keep hp
  unfold In
  have hcM : c < 226492416 := by
    simp only [containedClasses, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 : b % p.2 = c % p.2 := by
    have hmodM : b ≡ c [MOD 226492416] := by
      show b % 226492416 = c % 226492416
      rw [hb, Nat.mod_eq_of_lt hcM]
    exact Nat.ModEq.of_dvd (Nat.dvd_of_mod_eq_zero hdvd) hmodM
  rw [h1, hcong]

/-- Full progression containment gives `¬Keep` along the progression. -/
theorem not_keep_of_progression {p : Ray} {P0 Ps q : ℕ}
    (hp : p ∈ Row314ExceptionalOwnerSieve.phases)
    (h0 : In p P0) (hs : p.2 ∣ Ps) :
    ¬ Keep (P0 + Ps * q) := by
  apply Row314ExceptionalOwnerSieve.not_keep hp
  unfold In at h0 ⊢
  obtain ⟨k, hk⟩ := hs
  have hmod : P0 + Ps * q ≡ P0 [MOD p.2] := by
    have hz : Ps * q ≡ 0 [MOD p.2] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      rw [hk]
      exact ⟨k * q, by ring⟩
    simpa using hz.add_left P0
  exact hmod.trans h0

/-- Form 22 residual arithmetic: selected subclass
`w ≡ 804104 (mod 1594323)` lies in residual classes
`w ≡ 17 (mod 243)` and `w ≡ 17 (mod 729)`; MiddleOwner phase
residue `9282610 mod 56623104` has caller class `65905714 mod M`
on the residual progression (exact constants from design-excmenu). -/
theorem form22_residual_arithmetic :
    804104 % 243 = 17 ∧ 804104 % 729 = 17
      ∧ 1594323 % 729 = 0 ∧ 1594323 % 243 = 0 := by
  decide +kernel

/-- Form 22 residual Paid exclusion, abstract form: if every owner
caller on the residual progression is either sieve-contained
(`¬Keep`) or in the selected subclass where Residual fails, then
no owner witnesses Discounted. Hypotheses are explicit; the
MiddleOwner/SelectedFoot instantiation is the remaining assembly. -/
theorem form22_residual_paid_exclusion {P : ℕ} {Residual : ℕ → Prop}
    (hcase : (¬ Keep P) ∨ (Keep P ∧ ¬ Residual P)) :
    ¬ (Keep P ∧ Residual P) := by
  rcases hcase with h | ⟨-, hres⟩
  · exact fun hkr => h hkr.1
  · exact fun hkr => hres hkr.2

end CollatzConjecture.ExceptionalSieveContainment
