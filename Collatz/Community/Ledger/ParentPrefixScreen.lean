import Collatz.Community.Ledger.IndependentParentEndpoints
namespace CollatzConjecture.ParentPrefixScreen
open Function
open IndependentParentEndpoints (cap horizon)
set_option maxRecDepth 40000
set_option maxHeartbeats 0

/-- The first condition pays the finite residue representative. The second
pays every translated lift of its entire 16-bit cylinder. -/
def wins (L r : ℕ) := (List.range 17).any fun j =>
  decide (2*shortcutStep^[j] (9*r-1) ≤ L*r ∧ 18*shortcutSlope j (9*r-1) ≤ L*2^j)

theorem all_lifts {L r v : ℕ} (level : 2 ≤ L) (positive : 0<r) (ok : wins L r=true) :
    2*cap (r+65536*v) ≤ L*(r+65536*v) := by
  let b:=r+65536*v
  obtain ⟨j,mem,test⟩:=List.any_eq_true.mp ok
  obtain ⟨initial,slope⟩:=of_decide_eq_true test
  have short:=List.mem_range.mp mem
  let q:=2^(16-j)*v
  have reserve : 2^j*q=65536*v := by
    dsimp only [q];rw [←Nat.mul_assoc,←pow_add,show j+(16-j)=16 by omega];rfl
  have shape : 9*b-1=(9*r-1)+2^j*(9*q) := by
    rw [show 2^j*(9*q)=9*(2^j*q) by ring,reserve];dsimp [b];omega
  have up : 2*shortcutStep^[j] (9*b-1) ≤ L*b := by
    have s:=Nat.mul_le_mul_right q slope
    rw [shape,shortcutIterate_add_pow]
    calc
      _ = 2*shortcutStep^[j] (9*r-1)+(18*shortcutSlope j (9*r-1))*q := by ring
      _ ≤ L*r+(L*2^j)*q := Nat.add_le_add initial s
      _ = L*(r+2^j*q) := by ring
      _ = L*b := by rw [reserve]
  have low:=Nat.mul_le_mul_right b level
  have best:=IndependentParentEndpoints.optimal (b:=b) (i:=0) (j:=j) (Nat.zero_le _)
    (by unfold horizon;omega)
  change cap b ≤ max b (shortcutStep^[j] (9*b-1)) at best
  change 2*cap b ≤ L*b
  rcases le_total b (shortcutStep^[j] (9*b-1)) with eq|eq
  · rw [max_eq_right eq] at best;omega
  rw [max_eq_left eq] at best;omega

def score (L start stride count : ℕ) :=
  ((List.range count).filter fun k => wins L (start+stride*k)).length

/-- Distinct successful residue classes among the 2048, 4096 and 2048
possible low binary residues of rows 224, 303 and 314, respectively. -/
theorem counts :
    score 4 20 32 2048=1416 ∧ score 3 11 16 4096=3048 ∧ score 4 18 32 2048=1416 := by
  decide +kernel

#print axioms counts
#print axioms all_lifts
end CollatzConjecture.ParentPrefixScreen
