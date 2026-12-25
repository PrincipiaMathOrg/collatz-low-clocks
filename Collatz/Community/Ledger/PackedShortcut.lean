/-!
A closed numerical predicate for simultaneous shortcut trajectories.
Each 120-bit field starts at the top of a 46-step odd prefix. The guard
tests the high two bits before every update. At the end both the current
word and the word incremented once per field must have zero high bits
above the two low bits. Semantic justification is in PackedShortcutSound.
-/
namespace CollatzConjecture.PackedShortcut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def R : Nat := 2^120
def unit (n : Nat) := (R^n-1)/(R-1)
def idx (n : Nat) := (n*R^n + 1 - unit n - R^n)/(R-1)
def start (n t : Nat) := (3^46*(3+8*t)-1)*unit n + 3^46*8*idx n
def advance (u x : Nat) :=
  let e := x &&& u
  (x + 2*(x &&& ((e <<< 120)-e)) + e) >>> 1

def run (u g z : Nat) : Nat → Nat → Bool
  | 0,x => Nat.beq (x &&& z) 0 && Nat.beq ((x+u) &&& z) 0
  | k+1,x => Nat.beq (x &&& g) 0 && run u g z k (advance u x)

def test (n t j : Nat) : Bool :=
  let u := unit n
  run u ((R-2^118)*u) ((R-4)*u) j (start n t)

def Row (i : Nat) : Prop := test 4096 (4096*i) 1011 = true

def Band (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Row i

theorem combine (lo mi hi : Nat) (a : Band lo mi) (b : Band mi hi) : Band lo hi := by
  intro i h1 h2
  by_cases c : i < mi
  · exact a i h1 c
  · exact b i (Nat.le_of_not_lt c) h2

theorem single (i : Nat) (h : Row i) : Band i (i+1) := by
  intro j l u
  exact (Nat.le_antisymm l (Nat.le_of_lt_succ u)) ▸ h

end CollatzConjecture.PackedShortcut
