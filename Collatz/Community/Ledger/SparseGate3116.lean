import Collatz.Community.Ledger.SparseGateCriterion

/-! Gate3116: the `H = 7`, `v₃(k) = 7` sparse gate (part lean-7bece9e48104, n-b047beaecb).

* `Z l = 3116 + 100663296 l`, `B = buyer (2187 l)`, and `gate`: `T^21 Z = 9B - 1` for all `l`.
* The gate equation `1039 + 33554432 l = 3^(q+1) w` together with `2^q w = tower v`
  forces `l ≡ 1 (mod 3)` (`l_mod_three`). So `v₃(k) = 7` exactly.
* `bridge`: `T^(q+4)(9c - 1) = Z` for `c = buyer v`.
* `bounds`: for `q ≥ 8`, the slope ratio gives `81c < 78B` and the segment safety
  `4c - 1 ≤ 39366·48·l`, with `39366 = min_{j<21} slope_j(3116)·2^(21-j)`.
* `paid`: the splice pays `B` from the oor witness and the two Small/cash inputs only.
* `q8_instance`: the exact `q = 8` member `l = 2986333`, `w = 5090926565`, `v = 5363280661`,
  `k = 6531110271`. -/
namespace CollatzConjecture.SparseGate3116
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGateCriterion

def Z (l : ℕ) : ℕ := 3116 + 100663296*l

theorem word : shortcutStep^[21] 3116 = 89 := by decide +kernel
theorem slope : shortcutSlope 21 3116 * 48 = 1296*2187 := by decide +kernel
theorem seg : ∀ j < 21, 39366 ≤ shortcutSlope j 3116 * 2^(21-j) := by decide +kernel

/-- The gate word on the whole family. -/
theorem gate (l : ℕ) : shortcutStep^[21] (Z l) = 9*buyer (2187*l)-1 := by
  have h := gate_hit word slope l
  rw [show 3116 + 2^21*48*l = Z l by unfold Z; ring] at h
  exact h

/-- The bridge from the ternary gate equation and the binary tower equation. -/
theorem bridge {q w v l : ℕ} (g : 1039 + 33554432*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [gate_bridge (by norm_num) g bin]
  unfold Z; omega

/-- The gate equation forces the class `l ≡ 1 (mod 3)`. -/
theorem l_mod_three {q w l : ℕ} (hq : 2 ≤ q) (g : 1039 + 33554432*l = 3^(q+1)*w) : l%3 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 2+d := ⟨q-2, by omega⟩
  rw [show 2+d+1 = 3+d by omega, pow_add, mul_assoc, show (3:ℕ)^3 = 27 by norm_num] at g
  omega

/-- The slope ratio for `q ≥ 8`, in exact form. -/
theorem ratio {q w v l : ℕ} (hq : 8 ≤ q) (g : 1039 + 33554432*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*19683 ≤ 256*(1039+33554432*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 8+d := ⟨q-8, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(8+d)*w = 256*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(8+d+1)*w = 19683*(3^d*w) := by
    rw [show 8+d+1 = 9+d by omega, pow_add]; ring
  have b : 256*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  omega

theorem bounds {q w v l : ℕ} (hq : 8 ≤ q) (g : 1039 + 33554432*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 2187*l ∧ 4*buyer v-1 ≤ 39366*48*l ∧ 81*buyer v < 78*buyer (2187*l) := by
  have r := ratio hq g bin
  have m := l_mod_three (by omega) g
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 39366*48*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(2187*l))
    omega

/-- **Gate3116 splice payment**: only the oor witness and the two Small/cash inputs remain. -/
theorem paid {q w v l : ℕ} (hq : 8 ≤ q) (g : 1039 + 33554432*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (2187*l))) (cashB : Small (buyer (2187*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (2187*l)) :
    shortcutStep^[21+(q+4)] (9*buyer v-1) = 9*buyer (2187*l)-1 ∧
      81*buyer v < 78*buyer (2187*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (2187*l)) := by
  obtain ⟨vp, -, vk, safe, small⟩ := bounds hq g bin
  obtain ⟨hit, memc, pay⟩ := gate_paid (n:=21) (Z0:=3116) (m0:=48) (g:=2187) (A:=1039)
    (Bc:=33554432) (lo:=39366) word slope (by norm_num) (by norm_num) (by norm_num) seg safe vp vk
    g bin mem cashB cashC
  exact ⟨hit, small, memc, pay⟩

/-- The exact `q = 8` instance. -/
theorem q8_equations : 1039 + 33554432*2986333 = 3^(8+1)*5090926565 ∧
    2^8*5090926565 = tower 5363280661 :=
  ⟨by norm_num, show 2^8*5090926565 = 17+243*5363280661 by norm_num⟩

theorem q8_instance :
    shortcutStep^[21] (Z 2986333) = 9*buyer 6531110271-1 ∧
    shortcutStep^[12] (9*buyer 5363280661-1) = Z 2986333 ∧
    81*buyer 5363280661 < 78*buyer 6531110271 := by
  have hk : 2187*2986333 = 6531110271 := by norm_num
  refine ⟨by rw [gate, hk], bridge q8_equations.1 q8_equations.2, ?_⟩
  have s := (bounds (le_refl 8) q8_equations.1 q8_equations.2).2.2.2.2
  rwa [hk] at s

theorem q8_paid (mem : oorWitness (buyer 6531110271)) (cashB : Small (buyer 6531110271))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer 5363280661) ∧
      196609*shortcutStep^[j] (buyer 5363280661) ≤ buyer 6531110271) :
    Paid (buyer 6531110271) := by
  have hk : 2187*2986333 = 6531110271 := by norm_num
  rw [← hk] at mem cashB cashC ⊢
  exact (paid (le_refl 8) q8_equations.1 q8_equations.2 mem cashB cashC).2.2.2

#print axioms gate
#print axioms bridge
#print axioms l_mod_three
#print axioms bounds
#print axioms paid
#print axioms q8_instance
#print axioms q8_paid
end CollatzConjecture.SparseGate3116
