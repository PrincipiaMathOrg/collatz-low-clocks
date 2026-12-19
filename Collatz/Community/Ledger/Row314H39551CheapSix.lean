import Collatz.Community.Ledger.Row314H39551CheapSix1
import Collatz.Community.Ledger.Row314H39551CheapSix2
import Collatz.Community.Ledger.Row314H39551CheapSix3
import Collatz.Community.Ledger.Row314H39551CheapSix4
import Collatz.Community.Ledger.Row314H39551CheapSix5
import Collatz.Community.Ledger.Row314H39551CheapSix6
/-!
# CheapSix on the exact h=39551 carry-buyer progressions

`B w = 213666426690994 + 433811768034816*w`. The certificate `cert` lists the 2190 disjoint
dyadic classes `w ≡ a (mod 2^k)` of the exact search (n-bfec4092e5 / n-9bbdaa0c83). Each class
was checked in `s0_sound … s6_sound` against an actual `Row314TwoFamilyIndependentOne.Used`
ticket (2186 classes) or a `Row314TwoFamilyLower.SixImages` ray (4 classes), with the
source index natural and the companion-six residue `946 mod 4608` preserved.
-/
namespace CollatzConjecture.Row314H39551CheapSix

/-- The finite residue certificate: 2190 dyadic classes `(k, a)` meaning `w % 2^k = a`. -/
def cert : List (ℕ × ℕ) := s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6

theorem app {l₁ l₂ : List (ℕ × ℕ)} (a : ∀ x ∈ l₁, Good x) (b : ∀ x ∈ l₂, Good x) :
    ∀ x ∈ l₁ ++ l₂, Good x :=
  fun x h => (List.mem_append.1 h).elim (a x) (b x)

theorem cert_sound : ∀ p ∈ cert, Good p :=
  app (app (app (app (app (app s0_sound s1_sound) s2_sound) s3_sound) s4_sound) s5_sound) s6_sound

/-- The residue certificate predicate. -/
def R (w : ℕ) : Prop := ∃ p ∈ cert, w % 2^p.1 = p.2

/-- Positive soundness: `R w → CheapSix (B w)`. -/
theorem sound {w : ℕ} (h : R w) :
    Row314TwoFamilyIndependentFootprints.CheapSix (213666426690994+433811768034816*w) := by
  obtain ⟨p, hp, hw⟩ := h
  exact cert_sound p hp w hw

/-- The first exact ray `w = 39 + 128 z` (witness `replace243_170[7]`). -/
theorem first_ray (z : ℕ) :
    Row314TwoFamilyIndependentFootprints.CheapSix
      (213666426690994+433811768034816*(39+128*z)) :=
  s0_sound (7, 39) (by decide +kernel) (39+128*z) (by show (39+128*z) % 128 = 39; omega)

#print axioms sound
#print axioms first_ray
end CollatzConjecture.Row314H39551CheapSix
