import Collatz.Community.Ledger.SparseGateSplice

/-! General reverse-tree sparse gate criterion (n-829e86e892).
A gate word `T^n Z0 = 89` with slope `3^o` and stride `2^n*m0` gives `T^n Z = 9B-1` on the
whole family `Z = Z0+2^n*m0*l`, `B = buyer (g*l)`. A gate equation `A+Bc*l = 3^(q+1)*w`
with `2^q*w = tower v` bridges `T^(q+4)(9*buyer v-1) = Z`. With the segment safety bound,
the splice pays `buyer (g*l)` given only oor / Small / cash inputs. -/
namespace CollatzConjecture.SparseGateCriterion
open Function SparseReverseBlocks SparseMixedGate
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)

/-- The gate word is kept along the whole family. -/
theorem gate_hit {n Z0 m0 g : ℕ} (hz : shortcutStep^[n] Z0 = 89)
    (hm : shortcutSlope n Z0 * m0 = 1296*g) (l : ℕ) :
    shortcutStep^[n] (Z0 + 2^n*m0*l) = X (g*l) := by
  rw [mul_assoc (2^n) m0 l, shortcutIterate_add_pow, hz, ← mul_assoc, hm]
  show 89 + 1296*g*l = 9*(10+144*(g*l))-1
  rw [show 1296*g*l = 1296*(g*l) by ring]
  omega

/-- The ternary gate equation and the binary tower equation bridge the upper arm of `buyer v`. -/
theorem gate_bridge {q w v A Bc l : ℕ} (hA : 0 < A) (gate : A + Bc*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = (3*A-1) + 3*(Bc*l) := by
  have tern : 3^(q+2)*w = ((3*A-1) + 3*(Bc*l))+1 := by
    rw [show q+2 = (q+1)+1 by omega, pow_succ, mul_comm (3^(q+1)) 3, mul_assoc 3 (3^(q+1)) w, ← gate]
    omega
  rw [show q+4 = q+2+2 by omega, iterate_add_apply, (source v).2.1,
    (SparseGateSplice.ascent bin tern).1]

/-- Along the gate word the family grows at least by the binary-ternary slope. -/
theorem seg_lower (Z0 n m0 l : ℕ) {j : ℕ} (hj : j ≤ n) :
    shortcutSlope j Z0 * 2^(n-j) * m0 * l ≤ shortcutStep^[j] (Z0 + 2^n*m0*l) := by
  have e : Z0 + 2^n*m0*l = Z0 + 2^j*(2^(n-j)*m0*l) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  rw [e, shortcutIterate_add_pow]
  calc shortcutSlope j Z0 * 2^(n-j) * m0 * l = shortcutSlope j Z0 * (2^(n-j)*m0*l) := by ring
    _ ≤ _ := Nat.le_add_left _ _

/-- The splice payment for one gate: only oor / Small / cash are inputs. -/
theorem gate_paid {n Z0 m0 g A Bc lo q w v l : ℕ}
    (hz : shortcutStep^[n] Z0 = 89) (hm : shortcutSlope n Z0 * m0 = 1296*g)
    (hA : 0 < A) (hZ : Z0 + 1 = 3*A) (hS : 2^n*m0 = 3*Bc)
    (seg : ∀ j < n, lo ≤ shortcutSlope j Z0 * 2^(n-j))
    (ratio : 4*buyer v-1 ≤ lo*m0*l) (vp : 0 < v) (vk : v < g*l)
    (gate : A + Bc*l = 3^(q+1)*w) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (g*l))) (cashB : Small (buyer (g*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (g*l)) :
    shortcutStep^[n+(q+4)] (9*buyer v-1) = X (g*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (g*l)) := by
  have hZl : Z0 + 2^n*m0*l + 1 = 3*(A + Bc*l) := by
    rw [hS, mul_assoc 3 Bc l]; omega
  have zform : (3*A-1) + 3*(Bc*l) = Z0 + 2^n*m0*l := by omega
  have tern : 3^(q+2)*w = (Z0 + 2^n*m0*l)+1 := by
    rw [show q+2 = (q+1)+1 by omega, pow_succ, mul_comm (3^(q+1)) 3, mul_assoc 3 (3^(q+1)) w,
      ← gate, hZl]
  have hit := gate_hit hz hm l
  have br := gate_bridge hA gate bin
  rw [zform] at br
  have safe : ∀ j < n, 4*buyer v-1 ≤ shortcutStep^[j] (Z0 + 2^n*m0*l) := by
    intro j hj
    have a := seg_lower Z0 n m0 l hj.le
    have b := Nat.mul_le_mul_right l (Nat.mul_le_mul_right m0 (seg j hj))
    exact ratio.trans (b.trans a)
  obtain ⟨memc, -, -, -, -, -, paid⟩ :=
    SparseGateSplice.gate_splice vp vk bin tern hit safe mem cashB cashC
  refine ⟨?_, memc, paid⟩
  rw [iterate_add_apply, br, hit]

#print axioms gate_hit
#print axioms gate_bridge
#print axioms seg_lower
#print axioms gate_paid
end CollatzConjecture.SparseGateCriterion
