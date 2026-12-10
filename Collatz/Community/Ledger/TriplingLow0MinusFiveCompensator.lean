import Collatz.Community.Ledger.TriplingPairedCycleMerger

namespace CollatzConjecture.Low0MinusFiveCompensator
open TriplingAffineRoute TriplingTowerForkRoute
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 1000000

/-- Physical height-zero comparisons, with positive parents stated explicitly. -/
def Low0 (P : ℕ → Prop) : Prop :=
  ∀ c : ℕ, 0<c → c%288=10 → (P c ↔ P (9*c-1))

private theorem words :
    follow (fun _ => false) (37747594,37748736) (digits "HOHHHOHHHHH") = some (165883,165888) ∧
    follow (fun _ => false) (339728345,339738624) (digits "OHOOHHHHHHOHOHHHHOHHOH") = some (177142,177147) := by
  decide +kernel

private theorem shifted {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0 P) (s : ℕ) :
    P (165883+165888*s) ↔ P (177142+177147*s) := by
  have left := plain hp _ _ _ words.1 s
  have right := plain hp _ _ _ words.2 s
  simp only [value] at left right
  have paid := low (37747594+37748736*s) (by omega) (by omega)
  have eq : 9*(37747594+37748736*s)-1=339728345+339738624*s := by omega
  rw [eq] at paid
  exact left.symm.trans (paid.trans right)

/-- One height-zero comparison transports the -17-cycle multiplier within the -5 basin. -/
theorem compensator {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0 P) (t : ℕ) (ht : 0<t) :
    P (2^11*3^4*t-5) ↔ P (3^11*t-5) := by
  have h := shifted hp low (t-1)
  have left : 165883+165888*(t-1)=2^11*3^4*t-5 := by norm_num; omega
  have right : 177142+177147*(t-1)=3^11*t-5 := by norm_num; omega
  rwa [left,right] at h

/-- The same single comparison at every nonnegative pair of exponent grades. -/
theorem compensator_grid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0 P) (h e w : ℕ) (hw : 0<w) :
    P (2^(11+h)*3^(4+e)*w-5) ↔ P (2^h*3^(11+e)*w-5) := by
  have ht : 0<2^h*3^e*w := mul_pos (mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) hw
  have a := compensator hp low (2^h*3^e*w) ht
  simpa only [pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a

#print axioms compensator
#print axioms compensator_grid
end CollatzConjecture.Low0MinusFiveCompensator
