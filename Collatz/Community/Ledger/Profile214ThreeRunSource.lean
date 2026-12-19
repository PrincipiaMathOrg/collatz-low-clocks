import Collatz.Community.Ledger.Profile214TwoRunSource

namespace CollatzConjecture.Profile214ThreeRunSource
open Profile214TwoRunSource (parent no_smaller_canonical_gate)
open TriplingSparseObstruction (oorWitness)
open SparseExponentialFamily (tower)

def cofactor (L W j r : ℕ) := 2^(L-j)*3^(j+2-r)*W

def before (L W j r : ℕ) := 2^r*cofactor L W j r-1

def after (L W j r : ℕ) := 3^r*cofactor L W j r-1

theorem last_run (L W j r : ℕ) (hw : 0<W) :
    shortcutStep^[r] (before L W j r)=after L W j r := by
  unfold before after
  exact tower _ _ (by unfold cofactor; positivity)

private theorem before_lower {L W j r : ℕ} (hj : j≤L) (hr : r≤j+2) :
    4*(2^L*W)≤2^r*cofactor L W j r := by
  have sum : r+(L-j)+(j+2-r)=L+2 := by omega
  have slope : 2^r*2^(L-j)*2^(j+2-r)=4*2^L := by
    rw [←pow_add,←pow_add,sum,pow_add]
    ring
  have tail : (2:ℕ)^(j+2-r)≤3^(j+2-r) := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 2^r*(2^(L-j)*2^(j+2-r)*W) := by
      calc
        _ = (4*2^L)*W := by ring
        _ = _ := by rw [←slope]; ring
    _ ≤ _ := by unfold cofactor; gcongr

/-- A smaller canonical helper cannot use one even run followed by an arbitrary
 final odd run to enter this late part of the buyer's tower if sufficient ternary
 precision remains before the final run. -/
theorem no_canonical_three_run_gate {b k L W j r q w p : ℕ}
    (buyer_phase : 17+243*b=2^L*W) (hj : j≤L) (hr : r+6≤j+2)
    (small : parent k<parent b) (hp : 0<p)
    (bound : 3*(after L W j r).size+10<3^(j+2-r-1))
    (helper_phase : 17+243*k=2^q*w)
    (bridge : 3^(q+2)*w=2^p*before L W j r+1) : ¬oorWitness (parent k) := by
  have hw : 0<W := by
    by_cases wzero : W=0
    · simp [wzero] at buyer_phase
    · omega
  have lower := before_lower (W:=W) hj (by omega : r≤j+2)
  have physically : parent b<before L W j r := by
    have price : 27*parent b+2=16*(2^L*W) := by unfold parent; omega
    have basepos : 0<2^L*W := by positivity
    unfold before
    omega
  have step_ge : before L W j r≤after L W j r := by
    unfold before after
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r)) _
  have size_le := Nat.size_le_size step_ge
  have ternary : 3^(j+2-r)∣before L W j r+1 := by
    unfold before cofactor
    have start_pos : 0<(2:ℕ)^r*(2^(L-j)*3^(j+2-r)*W) := by positivity
    rw [Nat.sub_add_cancel (show 1≤_ from start_pos)]
    refine ⟨2^r*2^(L-j)*W,?_⟩
    ring
  exact no_smaller_canonical_gate (by omega : 6≤j+2-r) hp (small.trans physically)
    (by omega) ternary helper_phase bridge

#print axioms last_run
#print axioms no_canonical_three_run_gate
end CollatzConjecture.Profile214ThreeRunSource
