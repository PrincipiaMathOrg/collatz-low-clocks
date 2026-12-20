import Collatz.Community.Ledger.SparseGateCriterion

/-! Gate878: the `H = 5`, `v₃(k) = 5` sparse gate (part lean-41feee5328d4, n-07b0e009b0).

* `Z l = 878 + 3145728 l`, `B = buyer (243 l)`, and `gate`: `T^16 Z = 9B - 1` for all `l`.
* The gate equation `293 + 1048576 l = 3^(q+1) w` together with `2^q w = tower v`
  forces `l ≡ 1 (mod 3)` (`l_mod_three`). So `v₃(k) = 5` exactly.
* `bridge`: `T^(q+4)(9c - 1) = Z` for `c = buyer v`.
* `bounds`: for `q ≥ 5`, the slope ratio gives `81c < 78B` and the segment safety
  `4c - 1 ≤ 4374·48·l`, with `4374 = min_{j<16} slope_j(878)·2^(16-j)`.
* `paid`: the splice pays `B` from the oor witness and the two Small/cash inputs only.
* `q5_instance`: the exact `q = 5` member `l = 197236`, `w = 283699501`, `v = 37359605`,
  `k = 47928348`. -/
namespace CollatzConjecture.SparseGate878
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGateCriterion

def Z (l : ℕ) : ℕ := 878 + 3145728*l

theorem word : shortcutStep^[16] 878 = 89 := by decide +kernel
theorem slope : shortcutSlope 16 878 * 48 = 1296*243 := by decide +kernel
theorem seg : ∀ j < 16, 4374 ≤ shortcutSlope j 878 * 2^(16-j) := by decide +kernel

/-- The gate word on the whole family. -/
theorem gate (l : ℕ) : shortcutStep^[16] (Z l) = 9*buyer (243*l)-1 := by
  have h := gate_hit word slope l
  rw [show 878 + 2^16*48*l = Z l by unfold Z; ring] at h
  exact h

/-- The bridge from the ternary gate equation and the binary tower equation. -/
theorem bridge {q w v l : ℕ} (g : 293 + 1048576*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [gate_bridge (by norm_num) g bin]
  unfold Z; omega

/-- The gate equation forces the class `l ≡ 1 (mod 3)`. -/
theorem l_mod_three {q w l : ℕ} (hq : 2 ≤ q) (g : 293 + 1048576*l = 3^(q+1)*w) : l%3 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 2+d := ⟨q-2, by omega⟩
  rw [show 2+d+1 = 3+d by omega, pow_add, mul_assoc, show (3:ℕ)^3 = 27 by norm_num] at g
  omega

/-- The slope ratio for `q ≥ 5`, in exact form. -/
theorem ratio {q w v l : ℕ} (hq : 5 ≤ q) (g : 293 + 1048576*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*729 ≤ 32*(293+1048576*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 5+d := ⟨q-5, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(5+d)*w = 32*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(5+d+1)*w = 729*(3^d*w) := by
    rw [show 5+d+1 = 6+d by omega, pow_add]; ring
  have b : 32*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  omega

theorem bounds {q w v l : ℕ} (hq : 5 ≤ q) (g : 293 + 1048576*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 243*l ∧ 4*buyer v-1 ≤ 4374*48*l ∧ 81*buyer v < 78*buyer (243*l) := by
  have r := ratio hq g bin
  have m := l_mod_three (by omega) g
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 4374*48*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(243*l))
    omega

/-- **Gate878 splice payment**: only the oor witness and the two Small/cash inputs remain. -/
theorem paid {q w v l : ℕ} (hq : 5 ≤ q) (g : 293 + 1048576*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (243*l))) (cashB : Small (buyer (243*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (243*l)) :
    shortcutStep^[16+(q+4)] (9*buyer v-1) = 9*buyer (243*l)-1 ∧
      81*buyer v < 78*buyer (243*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (243*l)) := by
  obtain ⟨vp, -, vk, safe, small⟩ := bounds hq g bin
  obtain ⟨hit, memc, pay⟩ := gate_paid (n:=16) (Z0:=878) (m0:=48) (g:=243) (A:=293)
    (Bc:=1048576) (lo:=4374) word slope (by norm_num) (by norm_num) (by norm_num) seg safe vp vk
    g bin mem cashB cashC
  exact ⟨hit, small, memc, pay⟩

/-- The Linear helper comparison: under any valuation `V` that is the identity on the two
buyers (as `rank_at_sparse` gives under `S c`, `S B`), the helper is strictly cheaper. -/
theorem linear {q w v l : ℕ} (hq : 5 ≤ q) (g : 293 + 1048576*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (V : ℕ → ℕ) (hc : V (buyer v) = buyer v)
    (hB : V (buyer (243*l)) = buyer (243*l)) : buyer v < buyer (243*l) ∧ V (buyer v) < V (buyer (243*l)) := by
  have s := (bounds hq g bin).2.2.2.2
  rw [hc, hB]; omega

/-- The exact `q = 5` instance. -/
theorem q5_equations : 293 + 1048576*197236 = 3^(5+1)*283699501 ∧
    2^5*283699501 = tower 37359605 :=
  ⟨by norm_num, show 2^5*283699501 = 17+243*37359605 by norm_num⟩

theorem q5_instance :
    shortcutStep^[16] (Z 197236) = 9*buyer 47928348-1 ∧
    shortcutStep^[9] (9*buyer 37359605-1) = Z 197236 ∧
    81*buyer 37359605 < 78*buyer 47928348 := by
  have hk : 243*197236 = 47928348 := by norm_num
  refine ⟨by rw [gate, hk], bridge q5_equations.1 q5_equations.2, ?_⟩
  have s := (bounds (le_refl 5) q5_equations.1 q5_equations.2).2.2.2.2
  rwa [hk] at s

theorem q5_paid (mem : oorWitness (buyer 47928348)) (cashB : Small (buyer 47928348))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer 37359605) ∧
      196609*shortcutStep^[j] (buyer 37359605) ≤ buyer 47928348) :
    Paid (buyer 47928348) := by
  have hk : 243*197236 = 47928348 := by norm_num
  rw [← hk] at mem cashB cashC ⊢
  exact (paid (le_refl 5) q5_equations.1 q5_equations.2 mem cashB cashC).2.2.2

#print axioms gate
#print axioms bridge
#print axioms l_mod_three
#print axioms bounds
#print axioms paid
#print axioms linear
#print axioms q5_instance
#print axioms q5_paid
end CollatzConjecture.SparseGate878
