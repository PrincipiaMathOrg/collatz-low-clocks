import Collatz.Community.Ledger.SparseGate998

/-! # Scope B gate families α314/944/422/278/986/658 (part lean-f4610528e425; n-a88e31089f,
n-79e91b3cf1, n-307fda89c7)

Each family is a gate word `T^n Z0 = 89` (for α422 the shifted `T^10 422 = 101 = T^3 89`) on
`Z l = Z0 + 2^n m0 l`, buyer `B = buyer (g l)`, with the gate equation in ternary form
`3^(q+2) w = Z l + 1` and `2^q w = tower v`, helper `c = buyer v`.

* `family_paid` / `family_paid_shift`: the generic splice (`SparseGateSplice.gate_splice`,
  `SparseGate998.gate_splice_shift`) with Small at both ends (`Small B`, `Small c`).
* `ratio_of`: for `q ≥ q0`, `(243v+17)·3^(q0+2) ≤ 2^q0 (Z+1)`.
* Per family `bounds` (`0<v<gl`, segment safety `4c-1 ≤ lo·m0·l`, `81c < 78B`), `paid`
  (`Paid B` from `oorWitness B`, `Small B`, `Small c`), and an exact inhabited `q = q0` instance.

| family | H | n | stride | g | q0 | instance l, k, c/B |
|---|---|---|---|---|---|---|
| 314 | 0 | 5 | 4608 | 1 | 2 | 881, 881, 0.936 |
| 944 | 0 | 5 | 13824 | 1 | 5 | 8675, 8675, 0.832 |
| 422 | 1 | 10 (shift 3) | 6144 | 1 | 3 | 10626, 10626, 0.832 |
| 278 | 2 | 8 | 4096 | 1 | 2 | 17541, 17541, 0.832 |
| 986 | 3 | 13 | 131072 | 9 | 5 | 319353, 2874177, 0.877 |
| 658 | 3 | 14 | 262144 | 27 | 4 | 122920, 3318840, 0.877 |
-/
namespace CollatzConjecture.SparseGateScopeB
open Function SparseReverseBlocks SparseMixedGate
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)

theorem vpos {q w v : ℕ} (hq : 1 ≤ q) (bin : 2^q*w = tower v) : 0 < v := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
  have b : 2*(2^d*w) = 17+243*v :=
    calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
      _ = 17+243*v := bin
  omega

theorem ratio_of {q0 q w v N : ℕ} (hq : q0 ≤ q) (t : 3^(q+2)*w = N) (bin : 2^q*w = tower v) :
    (243*v+17)*3^(q0+2) ≤ 2^q0*N := by
  obtain ⟨d, rfl⟩ : ∃ d, q = q0+d := ⟨q-q0, by omega⟩
  have b : 2^q0*(2^d*w) = 243*v+17 := by
    rw [← mul_assoc, ← pow_add, bin]
    show 17+243*v = 243*v+17
    omega
  have t' : 3^(q0+2)*(3^d*w) = N := by
    rw [← mul_assoc, ← pow_add, show q0+2+d = q0+d+2 by omega]
    exact t
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  calc (243*v+17)*3^(q0+2) = 2^q0*(2^d*w)*3^(q0+2) := by rw [b]
    _ ≤ 2^q0*(3^d*w)*3^(q0+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
    _ = 2^q0*N := by rw [← t']; ring

theorem family_paid {n Z0 m0 g lo q w v l : ℕ} (hz : shortcutStep^[n] Z0 = 89)
    (hm : shortcutSlope n Z0 * m0 = 1296*g) (seg : ∀ j < n, lo ≤ shortcutSlope j Z0 * 2^(n-j))
    (safe0 : 4*buyer v-1 ≤ lo*m0*l) (vp : 0 < v) (vk : v < g*l)
    (tern : 3^(q+2)*w = Z0 + 2^n*m0*l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (g*l))) (cashB : Small (buyer (g*l))) (cashC : Small (buyer v))
    (cv : buyer v < buyer (g*l)) :
    shortcutStep^[n+(q+4)] (9*buyer v-1) = X (g*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (g*l)) := by
  have hit := SparseGateCriterion.gate_hit hz hm l
  have safe : ∀ j < n, 4*buyer v-1 ≤ shortcutStep^[j] (Z0 + 2^n*m0*l) := fun j hj =>
    safe0.trans ((Nat.mul_le_mul_right l (Nat.mul_le_mul_right m0 (seg j hj))).trans
      (SparseGateCriterion.seg_lower Z0 n m0 l hj.le))
  obtain ⟨i, ip, ic⟩ := cashC
  obtain ⟨memc, -, -, -, -, -, pay⟩ :=
    SparseGateSplice.gate_splice vp vk bin tern hit safe mem cashB ⟨i, ip, ic.trans cv.le⟩
  exact ⟨SparseGateSplice.bridge bin tern hit, memc, pay⟩

theorem family_paid_shift {n Z0 m0 g lo s q w v l : ℕ} (hs : s ≤ n+(q+4))
    (hit : shortcutStep^[n] (Z0 + 2^n*m0*l) = shortcutStep^[s] (X (g*l)))
    (seg : ∀ j < n, lo ≤ shortcutSlope j Z0 * 2^(n-j))
    (safe0 : 4*buyer v-1 ≤ lo*m0*l) (vp : 0 < v) (vk : v < g*l)
    (tern : 3^(q+2)*w = Z0 + 2^n*m0*l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (g*l))) (cashB : Small (buyer (g*l))) (cashC : Small (buyer v))
    (cv : buyer v < buyer (g*l)) :
    shortcutStep^[n+(q+4)] (9*buyer v-1) = shortcutStep^[s] (X (g*l)) ∧ oorWitness (buyer v) ∧
      Paid (buyer (g*l)) := by
  have safe : ∀ j < n, 4*buyer v-1 ≤ shortcutStep^[j] (Z0 + 2^n*m0*l) := fun j hj =>
    safe0.trans ((Nat.mul_le_mul_right l (Nat.mul_le_mul_right m0 (seg j hj))).trans
      (SparseGateCriterion.seg_lower Z0 n m0 l hj.le))
  obtain ⟨i, ip, ic⟩ := cashC
  obtain ⟨memc, -, -, -, -, -, pay⟩ :=
    SparseGate998.gate_splice_shift hs vp vk bin tern hit safe mem cashB ⟨i, ip, ic.trans cv.le⟩
  exact ⟨SparseGate998.bridge_shift bin tern hit, memc, pay⟩

/-! ### Gate314 (`H = 0`): `T^5 (314 + 4608 l) = 9·buyer(1 l) - 1`, `q ≥ 2` -/
namespace G314
def Z (l : ℕ) : ℕ := 314 + 4608*l
theorem word : shortcutStep^[5] 314 = 89 := by decide +kernel
theorem slope : shortcutSlope 5 314 * 144 = 1296*1 := by decide +kernel
theorem seg : ∀ j < 5, 6 ≤ shortcutSlope j 314 * 2^(5-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[5] (Z l) = X (1*l) := by
  have h := SparseGateCriterion.gate_hit word slope l
  rw [show 314 + 2^5*144*l = Z l by unfold Z; ring] at h
  exact h

theorem bounds {q w v l : ℕ} (hq : 2 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v) :
    0 < v ∧ v < 1*l ∧ 4*buyer v-1 ≤ 6*144*l ∧ 81*buyer v < 78*buyer (1*l) := by
  have r := ratio_of hq t bin
  rw [show (3:ℕ)^(2+2) = 81 by norm_num, show (2:ℕ)^2 = 4 by norm_num] at r
  have vp := vpos (by omega : 1 ≤ q) bin
  unfold Z at r
  refine ⟨vp, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 6*144*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(1*l))
    omega

/-- **Gate314 payment** from the oor witness of `B` and Small at both ends. -/
theorem paid {q w v l : ℕ} (hq : 2 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (1*l))) (cashB : Small (buyer (1*l))) (cashC : Small (buyer v)) :
    shortcutStep^[5+(q+4)] (9*buyer v-1) = X (1*l) ∧ 81*buyer v < 78*buyer (1*l) ∧
      oorWitness (buyer v) ∧ Paid (buyer (1*l)) := by
  obtain ⟨vp, vk, safe0, small⟩ := bounds hq t bin
  have t' : 3^(q+2)*w = 314 + 2^5*144*l + 1 := by rw [t]; unfold Z; ring
  obtain ⟨hit, memc, pay⟩ := family_paid word slope seg safe0 vp vk t' bin mem cashB cashC
    (by show 10+144*v < 10+144*(1*l); omega)
  exact ⟨hit, small, memc, pay⟩

theorem q2_equations : 3^(2+2)*50123 = Z 881 + 1 ∧ 2^2*50123 = tower 825 :=
  ⟨by unfold Z; norm_num, show 2^2*50123 = 17+243*825 by norm_num⟩

theorem q2_paid (mem : oorWitness (buyer 881)) (cashB : Small (buyer 881))
    (cashC : Small (buyer 825)) : Paid (buyer 881) := by
  have hk : 1*881 = 881 := by norm_num
  rw [← hk] at mem cashB ⊢
  exact (paid (le_refl 2) q2_equations.1 q2_equations.2 mem cashB cashC).2.2.2

end G314

/-! ### Gate944 (`H = 0`): `T^5 (944 + 13824 l) = 9·buyer(1 l) - 1`, `q ≥ 5` -/
namespace G944
def Z (l : ℕ) : ℕ := 944 + 13824*l
theorem word : shortcutStep^[5] 944 = 89 := by decide +kernel
theorem slope : shortcutSlope 5 944 * 432 = 1296*1 := by decide +kernel
theorem seg : ∀ j < 5, 2 ≤ shortcutSlope j 944 * 2^(5-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[5] (Z l) = X (1*l) := by
  have h := SparseGateCriterion.gate_hit word slope l
  rw [show 944 + 2^5*432*l = Z l by unfold Z; ring] at h
  exact h

theorem bounds {q w v l : ℕ} (hq : 5 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v) :
    0 < v ∧ v < 1*l ∧ 4*buyer v-1 ≤ 2*432*l ∧ 81*buyer v < 78*buyer (1*l) := by
  have r := ratio_of hq t bin
  rw [show (3:ℕ)^(5+2) = 2187 by norm_num, show (2:ℕ)^5 = 32 by norm_num] at r
  have vp := vpos (by omega : 1 ≤ q) bin
  unfold Z at r
  refine ⟨vp, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 2*432*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(1*l))
    omega

/-- **Gate944 payment** from the oor witness of `B` and Small at both ends. -/
theorem paid {q w v l : ℕ} (hq : 5 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (1*l))) (cashB : Small (buyer (1*l))) (cashC : Small (buyer v)) :
    shortcutStep^[5+(q+4)] (9*buyer v-1) = X (1*l) ∧ 81*buyer v < 78*buyer (1*l) ∧
      oorWitness (buyer v) ∧ Paid (buyer (1*l)) := by
  obtain ⟨vp, vk, safe0, small⟩ := bounds hq t bin
  have t' : 3^(q+2)*w = 944 + 2^5*432*l + 1 := by rw [t]; unfold Z; ring
  obtain ⟨hit, memc, pay⟩ := family_paid word slope seg safe0 vp vk t' bin mem cashB cashC
    (by show 10+144*v < 10+144*(1*l); omega)
  exact ⟨hit, small, memc, pay⟩

theorem q5_equations : 3^(5+2)*54835 = Z 8675 + 1 ∧ 2^5*54835 = tower 7221 :=
  ⟨by unfold Z; norm_num, show 2^5*54835 = 17+243*7221 by norm_num⟩

theorem q5_paid (mem : oorWitness (buyer 8675)) (cashB : Small (buyer 8675))
    (cashC : Small (buyer 7221)) : Paid (buyer 8675) := by
  have hk : 1*8675 = 8675 := by norm_num
  rw [← hk] at mem cashB ⊢
  exact (paid (le_refl 5) q5_equations.1 q5_equations.2 mem cashB cashC).2.2.2

end G944

/-! ### Gate422 (`H = 1`, endpoint-shifted): `T^10 (422 + 6144 l) = T^3 (9·buyer l - 1)`, `q ≥ 3` -/
namespace G422
def Z (l : ℕ) : ℕ := 422 + 6144*l
theorem word : shortcutStep^[10] 422 = 101 := by decide +kernel
theorem slope : shortcutSlope 10 422 = 243 := by decide +kernel
theorem word3 : shortcutStep^[3] 89 = 101 := by decide +kernel
theorem slope3 : shortcutSlope 3 89 = 9 := by decide +kernel
theorem seg : ∀ j < 10, 288 ≤ shortcutSlope j 422 * 2^(10-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[10] (422 + 2^10*6*l) = shortcutStep^[3] (X (1*l)) := by
  have e1 : 422 + 2^10*6*l = 422 + 2^10*(6*l) := by ring
  have e2 : X (1*l) = 89 + 2^3*(162*l) := by
    show 9*(10+144*(1*l))-1 = 89 + 2^3*(162*l)
    omega
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, word, slope, word3, slope3]
  ring

theorem bounds {q w v l : ℕ} (hq : 3 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v) :
    0 < v ∧ v < 1*l ∧ 4*buyer v-1 ≤ 288*6*l ∧ 81*buyer v < 78*buyer (1*l) := by
  have r := ratio_of hq t bin
  rw [show (3:ℕ)^(3+2) = 243 by norm_num, show (2:ℕ)^3 = 8 by norm_num] at r
  have vp := vpos (by omega : 1 ≤ q) bin
  unfold Z at r
  refine ⟨vp, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 288*6*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(1*l))
    omega

/-- **Gate422 payment** through the shifted splice, from oor of `B` and Small at both ends. -/
theorem paid {q w v l : ℕ} (hq : 3 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (1*l))) (cashB : Small (buyer (1*l))) (cashC : Small (buyer v)) :
    shortcutStep^[10+(q+4)] (9*buyer v-1) = shortcutStep^[3] (X (1*l)) ∧ 81*buyer v < 78*buyer (1*l) ∧
      oorWitness (buyer v) ∧ Paid (buyer (1*l)) := by
  obtain ⟨vp, vk, safe0, small⟩ := bounds hq t bin
  have t' : 3^(q+2)*w = 422 + 2^10*6*l + 1 := by rw [t]; unfold Z; ring
  obtain ⟨hit, memc, pay⟩ := family_paid_shift (s:=3) (by omega) (gate l) seg safe0 vp vk t' bin mem
    cashB cashC (by show 10+144*v < 10+144*(1*l); omega)
  exact ⟨hit, small, memc, pay⟩

theorem q3_equations : 3^(3+2)*268669 = Z 10626 + 1 ∧ 2^3*268669 = tower 8845 :=
  ⟨by unfold Z; norm_num, show 2^3*268669 = 17+243*8845 by norm_num⟩

theorem q3_paid (mem : oorWitness (buyer 10626)) (cashB : Small (buyer 10626))
    (cashC : Small (buyer 8845)) : Paid (buyer 10626) := by
  have hk : 1*10626 = 10626 := by norm_num
  rw [← hk] at mem cashB ⊢
  exact (paid (le_refl 3) q3_equations.1 q3_equations.2 mem cashB cashC).2.2.2

end G422

/-! ### Gate278 (`H = 2`): `T^8 (278 + 4096 l) = 9·buyer(1 l) - 1`, `q ≥ 2` -/
namespace G278
def Z (l : ℕ) : ℕ := 278 + 4096*l
theorem word : shortcutStep^[8] 278 = 89 := by decide +kernel
theorem slope : shortcutSlope 8 278 * 16 = 1296*1 := by decide +kernel
theorem seg : ∀ j < 8, 54 ≤ shortcutSlope j 278 * 2^(8-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[8] (Z l) = X (1*l) := by
  have h := SparseGateCriterion.gate_hit word slope l
  rw [show 278 + 2^8*16*l = Z l by unfold Z; ring] at h
  exact h

theorem bounds {q w v l : ℕ} (hq : 2 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v) :
    0 < v ∧ v < 1*l ∧ 4*buyer v-1 ≤ 54*16*l ∧ 81*buyer v < 78*buyer (1*l) := by
  have r := ratio_of hq t bin
  rw [show (3:ℕ)^(2+2) = 81 by norm_num, show (2:ℕ)^2 = 4 by norm_num] at r
  have vp := vpos (by omega : 1 ≤ q) bin
  unfold Z at r
  refine ⟨vp, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 54*16*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(1*l))
    omega

/-- **Gate278 payment** from the oor witness of `B` and Small at both ends. -/
theorem paid {q w v l : ℕ} (hq : 2 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (1*l))) (cashB : Small (buyer (1*l))) (cashC : Small (buyer v)) :
    shortcutStep^[8+(q+4)] (9*buyer v-1) = X (1*l) ∧ 81*buyer v < 78*buyer (1*l) ∧
      oorWitness (buyer v) ∧ Paid (buyer (1*l)) := by
  obtain ⟨vp, vk, safe0, small⟩ := bounds hq t bin
  have t' : 3^(q+2)*w = 278 + 2^8*16*l + 1 := by rw [t]; unfold Z; ring
  obtain ⟨hit, memc, pay⟩ := family_paid word slope seg safe0 vp vk t' bin mem cashB cashC
    (by show 10+144*v < 10+144*(1*l); omega)
  exact ⟨hit, small, memc, pay⟩

theorem q2_equations : 3^(2+2)*887015 = Z 17541 + 1 ∧ 2^2*887015 = tower 14601 :=
  ⟨by unfold Z; norm_num, show 2^2*887015 = 17+243*14601 by norm_num⟩

theorem q2_paid (mem : oorWitness (buyer 17541)) (cashB : Small (buyer 17541))
    (cashC : Small (buyer 14601)) : Paid (buyer 17541) := by
  have hk : 1*17541 = 17541 := by norm_num
  rw [← hk] at mem cashB ⊢
  exact (paid (le_refl 2) q2_equations.1 q2_equations.2 mem cashB cashC).2.2.2

end G278

/-! ### Gate986 (`H = 3`): `T^13 (986 + 131072 l) = 9·buyer(9 l) - 1`, `q ≥ 5` -/
namespace G986
def Z (l : ℕ) : ℕ := 986 + 131072*l
theorem word : shortcutStep^[13] 986 = 89 := by decide +kernel
theorem slope : shortcutSlope 13 986 * 16 = 1296*9 := by decide +kernel
theorem seg : ∀ j < 13, 486 ≤ shortcutSlope j 986 * 2^(13-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[13] (Z l) = X (9*l) := by
  have h := SparseGateCriterion.gate_hit word slope l
  rw [show 986 + 2^13*16*l = Z l by unfold Z; ring] at h
  exact h

theorem bounds {q w v l : ℕ} (hq : 5 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v) :
    0 < v ∧ v < 9*l ∧ 4*buyer v-1 ≤ 486*16*l ∧ 81*buyer v < 78*buyer (9*l) := by
  have r := ratio_of hq t bin
  rw [show (3:ℕ)^(5+2) = 2187 by norm_num, show (2:ℕ)^5 = 32 by norm_num] at r
  have vp := vpos (by omega : 1 ≤ q) bin
  unfold Z at r
  refine ⟨vp, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 486*16*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(9*l))
    omega

/-- **Gate986 payment** from the oor witness of `B` and Small at both ends. -/
theorem paid {q w v l : ℕ} (hq : 5 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (9*l))) (cashB : Small (buyer (9*l))) (cashC : Small (buyer v)) :
    shortcutStep^[13+(q+4)] (9*buyer v-1) = X (9*l) ∧ 81*buyer v < 78*buyer (9*l) ∧
      oorWitness (buyer v) ∧ Paid (buyer (9*l)) := by
  obtain ⟨vp, vk, safe0, small⟩ := bounds hq t bin
  have t' : 3^(q+2)*w = 986 + 2^13*16*l + 1 := by rw [t]; unfold Z; ring
  obtain ⟨hit, memc, pay⟩ := family_paid word slope seg safe0 vp vk t' bin mem cashB cashC
    (by show 10+144*v < 10+144*(9*l); omega)
  exact ⟨hit, small, memc, pay⟩

theorem q5_equations : 3^(5+2)*19139569 = Z 319353 + 1 ∧ 2^5*19139569 = tower 2520437 :=
  ⟨by unfold Z; norm_num, show 2^5*19139569 = 17+243*2520437 by norm_num⟩

theorem q5_paid (mem : oorWitness (buyer 2874177)) (cashB : Small (buyer 2874177))
    (cashC : Small (buyer 2520437)) : Paid (buyer 2874177) := by
  have hk : 9*319353 = 2874177 := by norm_num
  rw [← hk] at mem cashB ⊢
  exact (paid (le_refl 5) q5_equations.1 q5_equations.2 mem cashB cashC).2.2.2

end G986

/-! ### Gate658 (`H = 3`): `T^14 (658 + 262144 l) = 9·buyer(27 l) - 1`, `q ≥ 4` -/
namespace G658
def Z (l : ℕ) : ℕ := 658 + 262144*l
theorem word : shortcutStep^[14] 658 = 89 := by decide +kernel
theorem slope : shortcutSlope 14 658 * 16 = 1296*27 := by decide +kernel
theorem seg : ∀ j < 14, 1458 ≤ shortcutSlope j 658 * 2^(14-j) := by decide +kernel

theorem gate (l : ℕ) : shortcutStep^[14] (Z l) = X (27*l) := by
  have h := SparseGateCriterion.gate_hit word slope l
  rw [show 658 + 2^14*16*l = Z l by unfold Z; ring] at h
  exact h

theorem bounds {q w v l : ℕ} (hq : 4 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v) :
    0 < v ∧ v < 27*l ∧ 4*buyer v-1 ≤ 1458*16*l ∧ 81*buyer v < 78*buyer (27*l) := by
  have r := ratio_of hq t bin
  rw [show (3:ℕ)^(4+2) = 729 by norm_num, show (2:ℕ)^4 = 16 by norm_num] at r
  have vp := vpos (by omega : 1 ≤ q) bin
  unfold Z at r
  refine ⟨vp, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 1458*16*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(27*l))
    omega

/-- **Gate658 payment** from the oor witness of `B` and Small at both ends. -/
theorem paid {q w v l : ℕ} (hq : 4 ≤ q) (t : 3^(q+2)*w = Z l + 1) (bin : 2^q*w = tower v)
    (mem : oorWitness (buyer (27*l))) (cashB : Small (buyer (27*l))) (cashC : Small (buyer v)) :
    shortcutStep^[14+(q+4)] (9*buyer v-1) = X (27*l) ∧ 81*buyer v < 78*buyer (27*l) ∧
      oorWitness (buyer v) ∧ Paid (buyer (27*l)) := by
  obtain ⟨vp, vk, safe0, small⟩ := bounds hq t bin
  have t' : 3^(q+2)*w = 658 + 2^14*16*l + 1 := by rw [t]; unfold Z; ring
  obtain ⟨hit, memc, pay⟩ := family_paid word slope seg safe0 vp vk t' bin mem cashB cashC
    (by show 10+144*v < 10+144*(27*l); omega)
  exact ⟨hit, small, memc, pay⟩

theorem q4_equations : 3^(4+2)*44201291 = Z 122920 + 1 ∧ 2^4*44201291 = tower 2910373 :=
  ⟨by unfold Z; norm_num, show 2^4*44201291 = 17+243*2910373 by norm_num⟩

theorem q4_paid (mem : oorWitness (buyer 3318840)) (cashB : Small (buyer 3318840))
    (cashC : Small (buyer 2910373)) : Paid (buyer 3318840) := by
  have hk : 27*122920 = 3318840 := by norm_num
  rw [← hk] at mem cashB ⊢
  exact (paid (le_refl 4) q4_equations.1 q4_equations.2 mem cashB cashC).2.2.2

end G658

#print axioms family_paid
#print axioms family_paid_shift
#print axioms G314.paid
#print axioms G944.paid
#print axioms G422.paid
#print axioms G278.paid
#print axioms G986.paid
#print axioms G658.paid
#print axioms G658.q4_paid
end CollatzConjecture.SparseGateScopeB
