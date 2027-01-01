import Mathlib
namespace CollatzConjecture.DyadicMergeThresholdEight

/-- Before the remaining binary denominator clears, the last ten inverse odd
letters could start here only if their output is 67 modulo 243. -/
def Tower (l : Nat) (p : Int) : Prop :=
  (2^10*(p+2^l) - 68*3^10*(2:Int)^l) % (3^15) = 0

def bank : List Int := [56028,168081,168085,168086,504259,504267,504269]

/-- Starting at p/2^l, a putative escape from the seven integral checkpoints.
A path either begins its final tower early or clears the denominator outside
the bank. The last two constructors take an ordinary inverse letter. -/
inductive Escape : Nat → Int → Prop where
  | other (p : Int) (h : p ∉ bank) : Escape 0 p
  | tower (l : Nat) (p : Int) (h : Tower (l+1) p) : Escape (l+1) p
  | double {l p} (h : Escape l p) : Escape (l+1) p
  | invOdd {l : Nat} {p a : Int} (guard : p-2^l = 3*a)
      (h : Escape l a) : Escape (l+1) p

private def good : Nat → Int → Bool
  | 0,p => decide (p ∈ bank)
  | l+1,p => decide ((2^10*(p+2^(l+1))-68*3^10*(2:Int)^(l+1)) % (3^15) ≠ 0) &&
      good l p && (if (p-2^l)%3=0 then good l ((p-2^l)/3) else true)

private theorem exclude {l p} (h : Escape l p) : good l p ≠ true := by
  induction h with
  | other p hn => simpa [good] using hn
  | tower l p ht =>
    intro h
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1 ht
  | double _ ih =>
    intro h
    simp only [good,Bool.and_eq_true] at h
    exact ih h.1.2
  | @invOdd l p a hg _ ih =>
    intro h
    simp only [good,Bool.and_eq_true] at h
    have hed : (p-2^l)%3=0 := by omega
    have heq : (p-2^l)/3=a := by omega
    exact ih (by simpa [hed,heq] using h.2)

/-- The only empty or inverse-odd-ending signed-prefix endpoints before five doublings are (h,v)=(0,1),
(2,3),(4,11). The displayed roots are their exact rational numerators, with
denominators respectively 32, 8, 2. -/
theorem no_padding_escape :
    ¬ Escape 5 504259 ∧ ¬ Escape 3 504267 ∧ ¬ Escape 1 504269 :=
  ⟨fun h => exclude h (by decide +kernel),
   fun h => exclude h (by decide +kernel),
   fun h => exclude h (by decide +kernel)⟩

#print axioms no_padding_escape
end CollatzConjecture.DyadicMergeThresholdEight
