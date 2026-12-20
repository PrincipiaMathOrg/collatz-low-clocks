import Collatz.Community.Ledger.Row314ShieldTrees
import Collatz.Community.Ledger.Row314VirtualLocalRays

namespace CollatzConjecture.Row314OwnerVirtualBooks
open Row314ShieldTrees
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def books : Row314ShieldTrees.Tree (List Gate × ℕ × ℕ) :=
  (.pair (.pair (.leaf ((Row314JointCheap.book729_212,18236,16384))) (.pair (.leaf ((Row314JointCheap.book729_131,21877,16384))) (.leaf ((Row314JointCheap.book729_218,22214,16384))))) (.pair (.pair (.leaf ((Row314JointCheap.book729_653,23899,16384))) (.leaf ((Row314JointCheap.book729_653,3011,2048)))) (.pair (.leaf ((Row314JointCheap.book729_131,3037,2048))) (.leaf ((Row314JointCheap.book729_185,24911,16384))))))

theorem genuine : all (fun z => Row314VirtualLocalRays.Used z.1 z.2.1 z.2.2) books :=
  ⟨⟨Row314VirtualLocalRays.Used.u23748,⟨Row314VirtualLocalRays.Used.u70404,Row314VirtualLocalRays.Used.u74724⟩⟩,⟨⟨Row314VirtualLocalRays.Used.u96324,Row314VirtualLocalRays.Used.u98916⟩,⟨Row314VirtualLocalRays.Used.u101508,Row314VirtualLocalRays.Used.u109284⟩⟩⟩

theorem listed {gs : List Gate} {a m : ℕ} (tag : Row314VirtualLocalRays.Used gs a m) : mem (gs,a,m) books := by
  cases tag with
  | u23748 => exact Or.inl (Or.inl (rfl))
  | u70404 => exact Or.inl (Or.inr (Or.inl (rfl)))
  | u74724 => exact Or.inl (Or.inr (Or.inr (rfl)))
  | u96324 => exact Or.inr (Or.inl (Or.inl (rfl)))
  | u98916 => exact Or.inr (Or.inl (Or.inr (rfl)))
  | u101508 => exact Or.inr (Or.inr (Or.inl (rfl)))
  | u109284 => exact Or.inr (Or.inr (Or.inr (rfl)))


#print axioms listed

end CollatzConjecture.Row314OwnerVirtualBooks
