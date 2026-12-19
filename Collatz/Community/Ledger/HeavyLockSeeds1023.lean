import Collatz.Community.Ledger.HeavyLockHighWords00
import Collatz.Community.Ledger.HeavyLockHighWords14
import Collatz.Community.Ledger.HeavyLockHighWords28
import Collatz.Community.Ledger.HeavyLockHighWords42
import Collatz.Community.Ledger.HeavyLockHighWords56
import Collatz.Community.Ledger.HeavyLockHighWords70
namespace CollatzConjecture.HeavyLockSeeds1023
open HeavyLockSeedGeometry HeavyLockSeedWindow
def group0 := HeavyLockHighWords00.rows
def group1 := HeavyLockHighWords14.rows
def group2 := HeavyLockHighWords28.rows
def group3 := HeavyLockHighWords42.rows
def group4 := HeavyLockHighWords56.rows
def group5 := HeavyLockHighWords70.rows
def rows := group0++group1++group2++group3++group4++group5
theorem all_good {s : Seed} (m : s∈rows) : Valid s ∧ Unequal s := by
  simp only [rows,List.mem_append,or_assoc] at m
  rcases m with h0|h1|h2|h3|h4|h5
  · exact HeavyLockHighWords00.all_good h0
  · exact HeavyLockHighWords14.all_good h1
  · exact HeavyLockHighWords28.all_good h2
  · exact HeavyLockHighWords42.all_good h3
  · exact HeavyLockHighWords56.all_good h4
  · exact HeavyLockHighWords70.all_good h5
theorem all_valid {s : Seed} (m : s∈rows) : Valid s := (all_good m).1
theorem different {s : Seed} (m : s∈rows) : Unequal s := (all_good m).2
theorem count : rows.length=76 := by decide +kernel
#print axioms all_good
end CollatzConjecture.HeavyLockSeeds1023
