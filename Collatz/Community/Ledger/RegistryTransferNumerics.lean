import Collatz.Community.Ledger.RegistryEndpointCounts

/-! Exact arithmetic interface for three fixed height bins in the
all-length comparison. Each field uses a bounded Pascal recurrence. -/
namespace CollatzConjecture.RegistryTransferNumerics
open RegistryBallotWords RegistryEndpointCounts

def height (i o : ℕ) : ℚ := (3:ℚ)^o/2^i
def sourceStart (a o : ℕ) : ℚ := (100/99:ℚ)*height a o
def weakGate (s : ℚ) : Gate := fun i v => decide (1 ≤ s*height i v)
def strictGate (s : ℚ) : Gate := fun i v => decide (1 < s*height i v)
def endGate (s : ℚ) (R : ℕ) := fun v => decide (32 ≤ s*height R v)
def headStart : ℚ := height 6 5
def headPart : Gate := strictGate headStart

/-- The j additional odds in the head, on top of its fixed first six inputs. -/
def headCount (d j : ℕ) : ℕ := count headPart d (fun v => decide (v=j))

def outputCount (a b o R lo : ℕ) : ℕ :=
  let d:=b-8
  let s:=sourceStart a o
  ((List.range (d+1)).map (fun j => 
    let h:=height (6+d) (5+j)
    let scale:=(lo:ℚ)*(h/s)
    if s < h then headCount d j * count (strictGate scale) R (endGate scale R) else 0)).sum

def tailLength (b : ℕ) := min 14 (48-b)

def low : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 8

/-- The last bin has no finite upper endpoint and admits all 2^R tails. -/
def inputCount (R bin : ℕ) : ℕ :=
  if bin < 2 then count (weakGate (low (bin+1):ℚ)) R (fun _=>true) else 2^R

def checkPrice (a b o R micro : ℕ) : Bool :=
  (List.range 3).all fun i=>decide (1000000*inputCount R i ≤ micro*outputCount a b o R (low i))

theorem bin_price {a b o R micro i : ℕ} (check : checkPrice a b o R micro=true) (bound : i < 3) :
    (inputCount R i:ℚ) ≤ ((micro:ℚ)/1000000)*(outputCount a b o R (low i):ℚ) := by
  have rational : (1000000:ℚ)*(inputCount R i:ℚ) ≤ (micro:ℚ)*(outputCount a b o R (low i):ℚ) := by
    have ok := List.all_eq_true.mp check i (List.mem_range.mpr bound)
    exact_mod_cast (of_decide_eq_true ok)
  linarith

end CollatzConjecture.RegistryTransferNumerics
