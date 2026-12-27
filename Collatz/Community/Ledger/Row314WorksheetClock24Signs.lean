import Collatz.Community.Ledger.Row314CrestSignatureModel
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314WorksheetClock24Signs

open Row314CrestSignatureModel (minus digit Slot)
open Row314AffineWordReplay (run sound)

abbrev source (s : Nat) := 273737926450 + 990677827584*s
abbrev lower (s : Nat) := 107049618 + 3^18*s
abbrev upper (s : Nat) := 234117510858 + 3^25*s

theorem heads (s : Nat) :
    (shortcutStep^[24]) (source s) + 1 = lower s ∧
    (shortcutStep^[24]) (9 * source s - 1) + 1 = upper s := by
  have lo := sound 24 273737926450 990677827584 107049617 (3^18) (by decide +kernel) s
  have hi := sound 24 (9*273737926450-1) (9*990677827584) 234117510857 (3^25)
    (by decide +kernel) s
  have eqn : 9*source s-1 = (9*273737926450-1) + (9*990677827584)*s := by
    unfold source
    omega
  unfold lower upper
  change (shortcutStep^[24]) (273737926450+990677827584*s) + 1 = _ ∧ _
  rw [lo, eqn, hi]
  omega

/-- Ignore the unread digits only after consuming the specified binary precision. -/
def possible : Nat → Nat → Bool → Bool
  | 0, _, _ => true
  | depth+1, x, c =>
    if x%2=1 then c == decide (x%4=3) else possible depth (x/2) (!c)

private theorem odd_read (x : Nat) (odd : x%2=1) : minus x = decide (x%4=3) := by
  have eqn := Slot.sound (.fixed 0 x 0) 1 0 0 (by decide) odd
  simpa [Slot.a, Slot.b, Slot.read, digit] using eqn

private theorem even_read (x : Nat) (pos : 0 < x) : minus (2*x) = !(minus x) := by
  have eqn := Slot.sound (.varying 1 1) x 0 0 pos (by decide)
  simpa [Slot.a, Slot.b, Slot.read, digit] using eqn

theorem accepts (depth x : Nat) (pos : 0 < x) : possible depth x (minus x) = true := by
  induction depth generalizing x with
  | zero => rfl
  | succ d ih =>
    by_cases h : x%2=1
    · simp [possible, h, odd_read x h]
    · have hx : 2*(x/2)=x := by omega
      have half : 0 < x/2 := by omega
      have neg := even_read (x/2) half
      rw [hx] at neg
      simp only [possible, if_neg h, neg, Bool.not_not]
      exact ih _ half

theorem extend (d x n : Nat) (c : Bool) :
    possible d (x+2^(d+1)*n) c = possible d x c := by
  induction d generalizing x c with
  | zero => rfl
  | succ d ih =>
    have four : 2^(d+1+1)*n=4*(2^d*n) := by simp only [pow_succ]; ring
    have two : 2^(d+1)*n=2*(2^d*n) := by simp only [pow_succ]; ring
    have parity : (x+2^(d+1+1)*n)%2 = x%2 := by rw [four]; omega
    have mod4 : (x+2^(d+1+1)*n)%4 = x%4 := by rw [four]; omega
    have half : (x+2^(d+1+1)*n)/2 = x/2+2^(d+1)*n := by rw [four,two]; omega
    simp only [possible, parity, mod4, half]
    rw [ih]

private theorem span (a b r n : Nat) (pos : 0 < a) :
    possible 18 (a+b*r) (minus (a+b*(r+524288*n))) = true := by
  have split : a+b*(r+524288*n) = (a+b*r)+2^(18+1)*(b*n) := by ring
  have all := accepts 18 (a+b*(r+524288*n)) (by omega)
  conv at all => lhs; arg 2; rw [split]
  rw [extend] at all
  exact all

/-- The two physical clock-24 readings are admitted by the least binary
    representative, including the four residues where a head is undetermined. -/
theorem physical (s : Nat) :
    possible 18 (lower (s%524288)) (minus ((shortcutStep^[24]) (source s)+1)) = true ∧
    possible 18 (upper (s%524288)) (minus ((shortcutStep^[24]) (9*source s-1)+1)) = true := by
  obtain ⟨lo,hi⟩ := heads s
  rw [lo,hi]
  have eqn := Nat.mod_add_div s 524288
  have lower_ok := span 107049618 (3^18) (s%524288) (s/524288) (by decide)
  have upper_ok := span 234117510858 (3^25) (s%524288) (s/524288) (by decide)
  rw [eqn] at lower_ok upper_ok
  exact ⟨lower_ok,upper_ok⟩

#print axioms heads
#print axioms physical
end CollatzConjecture.Row314WorksheetClock24Signs
