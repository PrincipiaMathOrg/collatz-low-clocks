import Collatz.Community.Ledger.IndependentParentEndpoints
namespace CollatzConjecture.ParentBudgetScreen
open Function
open IndependentParentEndpoints (cap horizon)
set_option maxRecDepth 40000
set_option maxHeartbeats 0

/-- The first condition pays the finite residue representative. The second
pays every translated lift of its entire 16-bit cylinder. -/
def wins (q L r : ℕ) := (List.range 17).any fun j =>
  decide (q*shortcutStep^[j] (9*r-1) ≤ L*r ∧ (9*q)*shortcutSlope j (9*r-1) ≤ L*2^j)

theorem all_lifts {q L r v : ℕ} (level : q ≤ L) (positive : 0<r) (ok : wins q L r=true) :
    q*cap (r+65536*v) ≤ L*(r+65536*v) := by
  let b:=r+65536*v
  obtain ⟨j,mem,test⟩:=List.any_eq_true.mp ok
  obtain ⟨initial,slope⟩:=of_decide_eq_true test
  have short:=List.mem_range.mp mem
  let stride:=2^(16-j)*v
  have reserve : 2^j*stride=65536*v := by
    dsimp only [stride];rw [←Nat.mul_assoc,←pow_add,show j+(16-j)=16 by omega];rfl
  have shape : 9*b-1=(9*r-1)+2^j*(9*stride) := by
    rw [show 2^j*(9*stride)=9*(2^j*stride) by ring,reserve];dsimp [b];omega
  have up : q*shortcutStep^[j] (9*b-1) ≤ L*b := by
    have s:=Nat.mul_le_mul_right stride slope
    rw [shape,shortcutIterate_add_pow]
    calc
      _ = q*shortcutStep^[j] (9*r-1)+((9*q)*shortcutSlope j (9*r-1))*stride := by ring
      _ ≤ L*r+(L*2^j)*stride := Nat.add_le_add initial s
      _ = L*(r+2^j*stride) := by ring
      _ = L*b := by rw [reserve]
  have low:=Nat.mul_le_mul_right b level
  have best:=IndependentParentEndpoints.optimal (b:=b) (i:=0) (j:=j) (Nat.zero_le _)
    (by unfold horizon;omega)
  change cap b ≤ max b (shortcutStep^[j] (9*b-1)) at best
  change q*cap b ≤ L*b
  rcases le_total b (shortcutStep^[j] (9*b-1)) with eq|eq
  · rw [max_eq_right eq] at best;exact (Nat.mul_le_mul_left q best).trans up
  rw [max_eq_left eq] at best;exact (Nat.mul_le_mul_left q best).trans low

def score (q L start stride count : ℕ) :=
  ((List.range count).filter fun k => wins q L (start+stride*k)).length

/-- Distinct successful residue classes among the 2048, 4096 and 2048
possible low binary residues of rows 224, 303 and 314, respectively. -/
theorem counts :
    score 2 5 20 32 2048=1502 ∧ score 3 5 11 16 4096=3117 ∧ score 2 5 18 32 2048=1502 := by
  decide +kernel

#print axioms counts
#print axioms all_lifts
end CollatzConjecture.ParentBudgetScreen
