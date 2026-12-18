import Collatz.Community.Ledger.SparseGateCriterion

/-! Gate21032: the missing `H = 6`, `l ≡ 2 (mod 3)` sparse gate (n-829e86e892).
`Z = 21032+226492416*l`, `B = buyer (729*l)`, `T^19 Z = 9B-1` for all `l`; the gate equation
`7011+75497472*l = 3^(q+1)*w` with `2^q*w = tower v` forces `l ≡ 2 (mod 3)` and bridges
`T^(q+4)(9c-1) = Z` for `c = buyer v`. For `q ≥ 13` the slope ratio gives `81c < 78B` and the
segment safety, so the splice pays `B` from oor / Small / cash inputs only. -/
namespace CollatzConjecture.SparseGate21032
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGateCriterion

def Z (l : ℕ) : ℕ := 21032 + 226492416*l

theorem word : shortcutStep^[19] 21032 = 89 := by decide +kernel
theorem slope : shortcutSlope 19 21032 * 432 = 1296*729 := by decide +kernel
theorem seg : ∀ j < 19, 1458 ≤ shortcutSlope j 21032 * 2^(19-j) := by decide +kernel

/-- The gate word on the whole family. -/
theorem gate (l : ℕ) : shortcutStep^[19] (Z l) = 9*buyer (729*l)-1 := by
  have h := gate_hit word slope l
  rw [show 21032 + 2^19*432*l = Z l by unfold Z; ring] at h
  exact h

/-- The bridge from the ternary gate equation and the binary tower equation. -/
theorem bridge {q w v l : ℕ} (g : 7011 + 75497472*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [gate_bridge (by norm_num) g bin]
  unfold Z; omega

/-- The gate equation forces the class `l ≡ 2 (mod 3)`. -/
theorem l_mod_three {q w l : ℕ} (hq : 2 ≤ q) (g : 7011 + 75497472*l = 3^(q+1)*w) : l%3 = 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 2+d := ⟨q-2, by omega⟩
  rw [show 2+d+1 = 3+d by omega, pow_add, mul_assoc, show (3:ℕ)^3 = 27 by norm_num] at g
  omega

/-- The slope ratio `2^(q+23)/3^(q+10) ≤ 2^36/3^23` for `q ≥ 13`, in exact form. -/
theorem ratio {q w v l : ℕ} (hq : 13 ≤ q) (g : 7011 + 75497472*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*4782969 ≤ 8192*(7011+75497472*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 13+d := ⟨q-13, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(13+d)*w = 8192*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(13+d+1)*w = 4782969*(3^d*w) := by rw [show 13+d+1 = 14+d by omega, pow_add]; ring
  have b : 8192*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  omega

theorem bounds {q w v l : ℕ} (hq : 13 ≤ q) (g : 7011 + 75497472*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 729*l ∧ 4*buyer v-1 ≤ 1458*432*l ∧ 81*buyer v < 78*buyer (729*l) := by
  have r := ratio hq g bin
  have m := l_mod_three (by omega) g
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 1458*432*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(729*l))
    omega

/-- **Gate21032 splice payment**: only the oor witness and the two Small cash inputs remain. -/
theorem paid {q w v l : ℕ} (hq : 13 ≤ q) (g : 7011 + 75497472*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (729*l))) (cashB : Small (buyer (729*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (729*l)) :
    shortcutStep^[19+(q+4)] (9*buyer v-1) = 9*buyer (729*l)-1 ∧
      81*buyer v < 78*buyer (729*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (729*l)) := by
  obtain ⟨vp, -, vk, safe, small⟩ := bounds hq g bin
  obtain ⟨hit, memc, pay⟩ := gate_paid (n:=19) (Z0:=21032) (m0:=432) (g:=729) (A:=7011)
    (Bc:=75497472) (lo:=1458) word slope (by norm_num) (by norm_num) (by norm_num) seg safe vp vk
    g bin mem cashB cashC
  exact ⟨hit, small, memc, pay⟩

/-- The exact `q = 13` instance: `l = 118175993`, `w = 1865366203`, `v = 62885102613`,
`k = 86150298897`, so `ν₃(k) = 6` and the `l ≡ 2` class has a gate. -/
theorem q13_equations : 7011 + 75497472*118175993 = 3^(13+1)*1865366203 ∧
    2^13*1865366203 = tower 62885102613 :=
  ⟨by norm_num, show 2^13*1865366203 = 17+243*62885102613 by norm_num⟩

theorem q13_instance :
    shortcutStep^[19] (Z 118175993) = 9*buyer 86150298897-1 ∧
    shortcutStep^[17] (9*buyer 62885102613-1) = Z 118175993 ∧
    81*buyer 62885102613 < 78*buyer 86150298897 := by
  have hk : 729*118175993 = 86150298897 := by norm_num
  refine ⟨by rw [gate, hk], bridge q13_equations.1 q13_equations.2, ?_⟩
  have s := (bounds (le_refl 13) q13_equations.1 q13_equations.2).2.2.2.2
  rwa [hk] at s

theorem q13_paid (mem : oorWitness (buyer 86150298897)) (cashB : Small (buyer 86150298897))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer 62885102613) ∧
      196609*shortcutStep^[j] (buyer 62885102613) ≤ buyer 86150298897) :
    Paid (buyer 86150298897) := by
  have hk : 729*118175993 = 86150298897 := by norm_num
  rw [← hk] at mem cashB cashC ⊢
  exact (paid (le_refl 13) q13_equations.1 q13_equations.2 mem cashB cashC).2.2.2

#print axioms gate
#print axioms bridge
#print axioms l_mod_three
#print axioms bounds
#print axioms paid
#print axioms q13_instance
#print axioms q13_paid
end CollatzConjecture.SparseGate21032
