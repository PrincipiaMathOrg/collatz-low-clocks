import Collatz.Community.Ledger.SparseGateCriterion

/-! Gate2342: the `H = 6`, `v₃(k) = 6` sparse gate (part lean-7bece9e48104, n-b047beaecb).

* `Z l = 2342 + 25165824 l`, `B = buyer (729 l)`, and `gate`: `T^19 Z = 9B - 1` for all `l`.
* The gate equation `781 + 8388608 l = 3^(q+1) w` together with `2^q w = tower v`
  forces `l ≡ 1 (mod 3)` (`l_mod_three`). So `v₃(k) = 6` exactly.
* `bridge`: `T^(q+4)(9c - 1) = Z` for `c = buyer v`.
* `bounds`: for `q ≥ 7`, the slope ratio gives `81c < 78B` and the segment safety
  `4c - 1 ≤ 13122·48·l`, with `13122 = min_{j<19} slope_j(2342)·2^(19-j)`.
* `paid`: the splice pays `B` from the oor witness and the two Small/cash inputs only.
* `q7_instance`: the exact `q = 7` member `l = 792121`, `w = 1012771309`, `v = 533476245`,
  `k = 577456209`. -/
namespace CollatzConjecture.SparseGate2342
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGateCriterion

def Z (l : ℕ) : ℕ := 2342 + 25165824*l

theorem word : shortcutStep^[19] 2342 = 89 := by decide +kernel
theorem slope : shortcutSlope 19 2342 * 48 = 1296*729 := by decide +kernel
theorem seg : ∀ j < 19, 13122 ≤ shortcutSlope j 2342 * 2^(19-j) := by decide +kernel

/-- The gate word on the whole family. -/
theorem gate (l : ℕ) : shortcutStep^[19] (Z l) = 9*buyer (729*l)-1 := by
  have h := gate_hit word slope l
  rw [show 2342 + 2^19*48*l = Z l by unfold Z; ring] at h
  exact h

/-- The bridge from the ternary gate equation and the binary tower equation. -/
theorem bridge {q w v l : ℕ} (g : 781 + 8388608*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [gate_bridge (by norm_num) g bin]
  unfold Z; omega

/-- The gate equation forces the class `l ≡ 1 (mod 3)`. -/
theorem l_mod_three {q w l : ℕ} (hq : 2 ≤ q) (g : 781 + 8388608*l = 3^(q+1)*w) : l%3 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 2+d := ⟨q-2, by omega⟩
  rw [show 2+d+1 = 3+d by omega, pow_add, mul_assoc, show (3:ℕ)^3 = 27 by norm_num] at g
  omega

/-- The slope ratio for `q ≥ 7`, in exact form. -/
theorem ratio {q w v l : ℕ} (hq : 7 ≤ q) (g : 781 + 8388608*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*6561 ≤ 128*(781+8388608*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 7+d := ⟨q-7, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(7+d)*w = 128*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(7+d+1)*w = 6561*(3^d*w) := by
    rw [show 7+d+1 = 8+d by omega, pow_add]; ring
  have b : 128*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  omega

theorem bounds {q w v l : ℕ} (hq : 7 ≤ q) (g : 781 + 8388608*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 729*l ∧ 4*buyer v-1 ≤ 13122*48*l ∧ 81*buyer v < 78*buyer (729*l) := by
  have r := ratio hq g bin
  have m := l_mod_three (by omega) g
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 13122*48*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(729*l))
    omega

/-- **Gate2342 splice payment**: only the oor witness and the two Small/cash inputs remain. -/
theorem paid {q w v l : ℕ} (hq : 7 ≤ q) (g : 781 + 8388608*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (729*l))) (cashB : Small (buyer (729*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (729*l)) :
    shortcutStep^[19+(q+4)] (9*buyer v-1) = 9*buyer (729*l)-1 ∧
      81*buyer v < 78*buyer (729*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (729*l)) := by
  obtain ⟨vp, -, vk, safe, small⟩ := bounds hq g bin
  obtain ⟨hit, memc, pay⟩ := gate_paid (n:=19) (Z0:=2342) (m0:=48) (g:=729) (A:=781)
    (Bc:=8388608) (lo:=13122) word slope (by norm_num) (by norm_num) (by norm_num) seg safe vp vk
    g bin mem cashB cashC
  exact ⟨hit, small, memc, pay⟩

/-- The exact `q = 7` instance. -/
theorem q7_equations : 781 + 8388608*792121 = 3^(7+1)*1012771309 ∧
    2^7*1012771309 = tower 533476245 :=
  ⟨by norm_num, show 2^7*1012771309 = 17+243*533476245 by norm_num⟩

theorem q7_instance :
    shortcutStep^[19] (Z 792121) = 9*buyer 577456209-1 ∧
    shortcutStep^[11] (9*buyer 533476245-1) = Z 792121 ∧
    81*buyer 533476245 < 78*buyer 577456209 := by
  have hk : 729*792121 = 577456209 := by norm_num
  refine ⟨by rw [gate, hk], bridge q7_equations.1 q7_equations.2, ?_⟩
  have s := (bounds (le_refl 7) q7_equations.1 q7_equations.2).2.2.2.2
  rwa [hk] at s

theorem q7_paid (mem : oorWitness (buyer 577456209)) (cashB : Small (buyer 577456209))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer 533476245) ∧
      196609*shortcutStep^[j] (buyer 533476245) ≤ buyer 577456209) :
    Paid (buyer 577456209) := by
  have hk : 729*792121 = 577456209 := by norm_num
  rw [← hk] at mem cashB cashC ⊢
  exact (paid (le_refl 7) q7_equations.1 q7_equations.2 mem cashB cashC).2.2.2

#print axioms gate
#print axioms bridge
#print axioms l_mod_three
#print axioms bounds
#print axioms paid
#print axioms q7_instance
#print axioms q7_paid
end CollatzConjecture.SparseGate2342
