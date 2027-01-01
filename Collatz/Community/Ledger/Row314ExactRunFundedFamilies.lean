import Collatz.Community.Ledger.Row314ExactRunCatalogue
import Collatz.Community.Ledger.Row314Legacy66OriginalClient
import Collatz.Community.Ledger.Row314RunFiveSignedFamilies
import Collatz.Community.Ledger.Row314Exact64OriginalClient
import Collatz.Community.Ledger.Row314RunFiveWholeExact24

namespace CollatzConjecture.Row314ExactRunFundedFamilies
open Row314ExactRunAddresses (SignedRow d h)
open Row314ExactRunCatalogue (rows)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private def Fits (r : SignedRow) (a m : ℕ) : Prop :=
  r.start % m = a ∧ r.step % m = 0

private instance (r : SignedRow) (a m : ℕ) : Decidable (Fits r a m) := by
  unfold Fits; infer_instance

private def accepted (r : SignedRow) : Bool := decide (
  Fits r 137654715721508862539 147573952589676412928 ∨
  Fits r 5149247485 8589934592 ∨
  Fits r 26974251279251552843 73786976294838206464 ∨
  Fits r 317409277 1073741824)

/-- All rows of the physical catalogue contained in the four proved original buyer domains. -/
def covered : List SignedRow := rows.filter accepted

theorem count : covered.length = 105 := by decide +kernel

private theorem inheritAddress {r : SignedRow} {a m : ℕ}
    (inside : Fits r a m) (n : ℕ) : (r.start+r.step*n)%m = a := by
  obtain ⟨base,step⟩ := inside
  have zero : (r.step*n)%m=0 := by rw [Nat.mul_mod,step]; simp
  exact (Nat.add_mod _ _ _).trans (by rw [zero,Nat.add_zero,Nat.mod_mod,base])

private theorem atAddress {a m u : ℕ} {A : ℕ → Prop}
    (address : u%m=a) (all : ∀ n, A (a+m*n)) : A u := by
  have eqn : a+m*(u/m)=u := by rw [← address]; exact Nat.mod_add_div _ _
  exact eqn ▸ all (u/m)

/-- The original comparison at every natural cofactor of each funded row. -/
theorem original (r : SignedRow) (listed : r ∈ covered) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below old P (82+576*(r.start+r.step*n))) :
    Q P (82+576*(r.start+r.step*n)) := by
  have acceptedRow := (List.mem_filter.mp listed).2
  unfold accepted at acceptedRow
  rcases of_decide_eq_true acceptedRow with h1 | h5 | h64 | h24
  · exact Row314Legacy66OriginalClient.of_residue (inheritAddress h1 n) inv prior
  · exact Row314RunFiveSignedFamilies.of_residue (inheritAddress h5 n) inv prior
  · exact atAddress (A:=fun u => Below old P (82+576*u) → Q P (82+576*u))
      (inheritAddress h64 n) (fun i => Row314Exact64OriginalClient.literal i inv) prior
  · exact atAddress (A:=fun u => Below old P (82+576*u) → Q P (82+576*u))
      (inheritAddress h24 n) (fun i => Row314RunFiveWholeExact24.pay inv i) prior

/-- Read the two actual odd factors and discharge the original comparison on each covered row. -/
theorem physical (r : SignedRow) (listed : r ∈ covered) {u a b : ℕ}
    (first : 107+729*u=d r*a) (odd : a%2=1) (second : 1+a=h r*(2*b+1))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below old P (82+576*u)) : Q P (82+576*u) :=
  Row314ExactRunCatalogue.apply_paid (C:=fun B => Below old P B → Q P B)
    (List.mem_filter.mp listed).1 (fun n => original r listed n inv) first odd second prior

#print axioms count
#print axioms original
#print axioms physical
end CollatzConjecture.Row314ExactRunFundedFamilies
