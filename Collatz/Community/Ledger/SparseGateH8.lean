import Collatz.Community.Ledger.SparseGate21032

/-! The `H = 8` sparse gates of n-829e86e892: Gate9368 (`l ≡ 2`, first slope-Small `q = 11`)
and Gate28268 (`l ≡ 1`, `q = 14`), with `k = 6561*l` so `ν₃(k) = 8`. Same packaging as Gate21032:
gate word on the whole family, bridge from the gate equation, forced class, slope ratio for
`q ≥ q₀`, `81c < 78B`, segment safety and the splice payment from oor / Small / cash inputs. -/
namespace CollatzConjecture.SparseGateH8
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGateCriterion
set_option maxHeartbeats 1000000

/-! ### Gate9368: `Z = 9368+905969664*l`, `B = buyer (6561*l)`, `l ≡ 2 (mod 3)`, `q ≥ 11`. -/
namespace Gate9368

def Z (l : ℕ) : ℕ := 9368 + 905969664*l

theorem word : shortcutStep^[21] 9368 = 89 := by decide +kernel
theorem slope : shortcutSlope 21 9368 * 432 = 1296*6561 := by decide +kernel
theorem seg : ∀ j < 21, 13122 ≤ shortcutSlope j 9368 * 2^(21-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[21] (Z l) = 9*buyer (6561*l)-1 := by
  have h := gate_hit word slope l
  rw [show 9368 + 2^21*432*l = Z l by unfold Z; ring] at h
  exact h

theorem bridge {q w v l : ℕ} (g : 3123 + 301989888*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [gate_bridge (by norm_num) g bin]
  unfold Z; omega

theorem l_mod_three {q w l : ℕ} (hq : 2 ≤ q) (g : 3123 + 301989888*l = 3^(q+1)*w) : l%3 = 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 2+d := ⟨q-2, by omega⟩
  rw [show 2+d+1 = 3+d by omega, pow_add, mul_assoc, show (3:ℕ)^3 = 27 by norm_num] at g
  have h : (3123 + 301989888*l) % 27 = 0 := by rw [g]; exact Nat.mul_mod_right _ _
  rw [Nat.add_mod, Nat.mul_mod] at h
  norm_num at h
  omega

theorem ratio {q w v l : ℕ} (hq : 11 ≤ q) (g : 3123 + 301989888*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*531441 ≤ 2048*(3123+301989888*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 11+d := ⟨q-11, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(11+d)*w = 2048*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(11+d+1)*w = 531441*(3^d*w) := by rw [show 11+d+1 = 12+d by omega, pow_add]; ring
  have b : 2048*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  rw [show 243*v+17 = 2048*(2^d*w) by omega, g]
  calc 2048*(2^d*w)*531441 = 2048*(531441*(2^d*w)) := by ring
    _ ≤ 2048*(531441*(3^d*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p)

theorem bounds {q w v l : ℕ} (hq : 11 ≤ q) (g : 3123 + 301989888*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 6561*l ∧ 4*buyer v-1 ≤ 13122*432*l ∧ 81*buyer v < 78*buyer (6561*l) := by
  have rt := ratio hq g bin
  have m := l_mod_three (by omega) g
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 13122*432*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(6561*l))
    omega

theorem paid {q w v l : ℕ} (hq : 11 ≤ q) (g : 3123 + 301989888*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (6561*l))) (cashB : Small (buyer (6561*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (6561*l)) :
    shortcutStep^[21+(q+4)] (9*buyer v-1) = 9*buyer (6561*l)-1 ∧
      81*buyer v < 78*buyer (6561*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (6561*l)) := by
  obtain ⟨vp, -, vk, safe, small⟩ := bounds hq g bin
  obtain ⟨hit, memc, pay⟩ := gate_paid (n:=21) (Z0:=9368) (m0:=432) (g:=6561) (A:=3123)
    (Bc:=301989888) (lo:=13122) word slope (by norm_num) (by norm_num) (by norm_num) seg safe vp vk
    g bin mem cashB cashC
  exact ⟨hit, small, memc, pay⟩

theorem instance_equations : 3123 + 301989888*6909554 = 3^(11+1)*3926335075 ∧ 2^11*3926335075 = tower 33091087381 :=
  ⟨by norm_num, show 2^11*3926335075 = 17+243*33091087381 by norm_num⟩

theorem instance_hits :
    shortcutStep^[21] (Z 6909554) = 9*buyer 45333583794-1 ∧
    shortcutStep^[15] (9*buyer 33091087381-1) = Z 6909554 ∧ 81*buyer 33091087381 < 78*buyer 45333583794 := by
  have hk : 6561*6909554 = 45333583794 := by norm_num
  refine ⟨by rw [gate, hk], bridge instance_equations.1 instance_equations.2, ?_⟩
  have s := (bounds (le_refl 11) instance_equations.1 instance_equations.2).2.2.2.2
  rwa [hk] at s

end Gate9368

/-! ### Gate28268: `Z = 28268+2717908992*l`, `B = buyer (6561*l)`, `l ≡ 1 (mod 3)`, `q ≥ 14`. -/
namespace Gate28268

def Z (l : ℕ) : ℕ := 28268 + 2717908992*l

theorem word : shortcutStep^[21] 28268 = 89 := by decide +kernel
theorem slope : shortcutSlope 21 28268 * 1296 = 1296*6561 := by decide +kernel
theorem seg : ∀ j < 21, 4374 ≤ shortcutSlope j 28268 * 2^(21-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[21] (Z l) = 9*buyer (6561*l)-1 := by
  have h := gate_hit word slope l
  rw [show 28268 + 2^21*1296*l = Z l by unfold Z; ring] at h
  exact h

theorem bridge {q w v l : ℕ} (g : 9423 + 905969664*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [gate_bridge (by norm_num) g bin]
  unfold Z; omega

theorem l_mod_three {q w l : ℕ} (hq : 3 ≤ q) (g : 9423 + 905969664*l = 3^(q+1)*w) : l%3 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 3+d := ⟨q-3, by omega⟩
  rw [show 3+d+1 = 4+d by omega, pow_add, mul_assoc, show (3:ℕ)^4 = 81 by norm_num] at g
  have h : (9423 + 905969664*l) % 81 = 0 := by rw [g]; exact Nat.mul_mod_right _ _
  rw [Nat.add_mod, Nat.mul_mod] at h
  norm_num at h
  omega

theorem ratio {q w v l : ℕ} (hq : 14 ≤ q) (g : 9423 + 905969664*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*14348907 ≤ 16384*(9423+905969664*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 14+d := ⟨q-14, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(14+d)*w = 16384*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(14+d+1)*w = 14348907*(3^d*w) := by rw [show 14+d+1 = 15+d by omega, pow_add]; ring
  have b : 16384*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  rw [show 243*v+17 = 16384*(2^d*w) by omega, g]
  calc 16384*(2^d*w)*14348907 = 16384*(14348907*(2^d*w)) := by ring
    _ ≤ 16384*(14348907*(3^d*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p)

theorem bounds {q w v l : ℕ} (hq : 14 ≤ q) (g : 9423 + 905969664*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 6561*l ∧ 4*buyer v-1 ≤ 4374*1296*l ∧ 81*buyer v < 78*buyer (6561*l) := by
  have rt := ratio hq g bin
  have m := l_mod_three (by omega) g
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 4374*1296*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(6561*l))
    omega

theorem paid {q w v l : ℕ} (hq : 14 ≤ q) (g : 9423 + 905969664*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (6561*l))) (cashB : Small (buyer (6561*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (6561*l)) :
    shortcutStep^[21+(q+4)] (9*buyer v-1) = 9*buyer (6561*l)-1 ∧
      81*buyer v < 78*buyer (6561*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (6561*l)) := by
  obtain ⟨vp, -, vk, safe, small⟩ := bounds hq g bin
  obtain ⟨hit, memc, pay⟩ := gate_paid (n:=21) (Z0:=28268) (m0:=1296) (g:=6561) (A:=9423)
    (Bc:=905969664) (lo:=4374) word slope (by norm_num) (by norm_num) (by norm_num) seg safe vp vk
    g bin mem cashB cashC
  exact ⟨hit, small, memc, pay⟩

theorem instance_equations : 9423 + 905969664*22781998 = 3^(14+1)*1438423085 ∧ 2^14*1438423085 = tower 96984048661 :=
  ⟨by norm_num, show 2^14*1438423085 = 17+243*96984048661 by norm_num⟩

theorem instance_hits :
    shortcutStep^[21] (Z 22781998) = 9*buyer 149472688878-1 ∧
    shortcutStep^[18] (9*buyer 96984048661-1) = Z 22781998 ∧ 81*buyer 96984048661 < 78*buyer 149472688878 := by
  have hk : 6561*22781998 = 149472688878 := by norm_num
  refine ⟨by rw [gate, hk], bridge instance_equations.1 instance_equations.2, ?_⟩
  have s := (bounds (le_refl 14) instance_equations.1 instance_equations.2).2.2.2.2
  rwa [hk] at s

end Gate28268

#print axioms Gate9368.paid
#print axioms Gate9368.instance_hits
#print axioms Gate28268.paid
#print axioms Gate28268.instance_hits
end CollatzConjecture.SparseGateH8
