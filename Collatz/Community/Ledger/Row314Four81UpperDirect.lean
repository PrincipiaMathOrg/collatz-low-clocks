import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314DirectAffineCoupons

namespace CollatzConjecture.Row314Four81UpperDirect
open Row314DirectAffineCoupons (Form val cut valid grant val_cut stock Bought)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (issuer SignedRow rows)
open Row314Common13Phases (rawBuyer modulus)
open Row314Common13NativePorts (exact32 exact33 common34)

abbrev source : Form := (104845689586796338,519400496868360192)
abbrev Span (r m : ℕ) := ∀ k, Bought (val source (r+m*k))
abbrev Registered (chart : Form) (fee : ℕ) := ∀ k, stock (val chart k) = fee*val chart k

theorem from_chart {r m hs hd fee : ℕ} {chart : Form} {cross : Bool}
    (wallet : Registered chart fee) (i j : ℕ)
    (checked : valid (cut source r m) (cut chart i j) hs hd fee cross = true) :
    Span r m := by
  have priced (n : ℕ) : stock (val (cut chart i j) n) ≤ fee * val (cut chart i j) n := by
    rw [val_cut]
    exact (wallet _).le
  intro k
  rw [← val_cut]
  exact grant priced checked k

theorem trits {r m : ℕ} (zero : Span r (3*m))
    (one : Span (r+m) (3*m)) (two : Span (r+2*m) (3*m)) : Span r m := by
  intro k
  have repr (j : ℕ) (h : k % 3 = j) : r+m*k = (r+m*j)+3*m*(k/3) := by
    calc
      r+m*k = r+m*(k%3+3*(k/3)) := congrArg (fun x => r+m*x) (Nat.mod_add_div k 3).symm
      _ = (r+m*j)+3*m*(k/3) := by rw [h]; ring
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h
  · simpa only [repr 0 h,Nat.mul_zero,Nat.add_zero] using zero (k/3)
  · simpa only [repr 1 h,Nat.mul_one] using one (k/3)
  · rw [repr 2 h,Nat.mul_comm m 2]
    exact two (k/3)

theorem on_issuer (fund : Span 51 81) (n : ℕ) :
    Witness (issuer (1+8*(51+81*n))) := by
  have eq : issuer (1+8*(51+81*n)) = val source (51+81*n) := by
    unfold issuer val source
    ring
  rw [eq]
  exact fund n

theorem native32 (fund : Span 51 81) (n : ℕ) :
    Witness (exact32 (66+81*n)) := by
  have eq : exact32 (66+81*n) = issuer (1+8*(51+81*(1+2*n))) := by unfold exact32 issuer; ring
  rw [eq]
  exact on_issuer fund _

theorem native33 (fund : Span 51 81) (n : ℕ) :
    Witness (exact33 (12+81*n)) := by
  have eq : exact33 (12+81*n) = issuer (1+8*(51+81*(4*n))) := by unfold exact33 issuer; ring
  rw [eq]
  exact on_issuer fund _

theorem native34 (fund : Span 51 81) (n : ℕ) :
    Witness (common34 (53+81*n)) := by
  have eq : common34 (53+81*n) = issuer (1+8*(51+81*(2+4*n))) := by unfold common34 issuer; ring
  rw [eq]
  exact on_issuer fund _

theorem raw (fund : Span 51 81) (a : SignedRow) (row : a ∈ rows) (k : ℕ)
    (selected : k % modulus = a.first → (a.offset+a.stride*(k/modulus)) % 648 = 409)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314Common13Phases.raw a row k _ inv below
  intro hit
  let v := a.offset+a.stride*(k/modulus)
  have repr := Nat.mod_add_div v 648
  have residue : v%648 = 409 := selected hit
  rw [residue] at repr
  have eq : 1+8*(51+81*(v/648)) = v := by omega
  exact (congrArg (fun i => Witness (issuer i)) eq).mp (on_issuer fund (v/648))

#print axioms from_chart
#print axioms trits
#print axioms native32
#print axioms native33
#print axioms native34
#print axioms raw
end CollatzConjecture.Row314Four81UpperDirect
