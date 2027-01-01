import Collatz.Community.Ledger.HeavyLockSeedWindow
namespace CollatzConjecture.HeavyLockSeedStrict
open Function HeavyLockSignedTrace HeavyLockNegativeCompression HeavyLockSeedGeometry HeavyLockSeedWindow
open private addr exact_phase bounds from Collatz.Community.Ledger.HeavyLockSeedGeometry
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 25000
theorem purchase {x : Seed} (v : Valid x) (apart : Unequal x) (floor G k cap : ℕ)
    (base : 1≤cap) (shrink : cap*2^k<3^k) :
    ∃ t u, floor≤t ∧ floor≤u ∧
    e x t%2^(x.atDepth+1)=2^x.atDepth ∧ e x u%2^(x.atDepth+1)=2^x.atDepth ∧
    (∀ i j, i≤G → j≤G → shortcutStep^[i] (b x t)≠shortcutStep^[j] (9*b x t-1)) ∧
    cap*b x u < b x t ∧
    shortcutStep^[x.leftClock] (b x t) = shortcutStep^[x.leftClock+k] (b x u) ∧
    shortcutStep^[x.rightClock] (9*b x t-1) = shortcutStep^[x.rightClock+k] (9*b x u-1) := by
  let w:=x.back+floor+1
  let n:=2^(J x+G)*3^k*w
  let d:=2^(J x+G)*2^k*w
  have wp : 0<w := by dsimp [w];omega
  have nw : w≤n := by
    apply Nat.le_mul_of_pos_left _ (by positivity : 0<2^(J x+G)*3^k)
  have dw : w≤d := by
    apply Nat.le_mul_of_pos_left _ (by positivity : 0<2^(J x+G)*2^k)
  obtain ⟨hn,lowerN⟩:=bounds nw
  obtain ⟨hd,lowerD⟩:=bounds dw
  let U:=576*x.period*w
  have Upos : 0<U := Nat.mul_pos (Nat.mul_pos (by decide) v.1) wp
  have B : b x (n-x.back)+x.shift=2^(J x+G)*3^k*U := by rw [addr v hn];dsimp [n,U];ring
  have D : b x (d-x.back)+x.shift=2^(J x+G)*2^k*U := by rw [addr v hd];dsimp [d,U];ring
  have bp : 0<b x (n-x.back) := by unfold b;omega
  have dp : 0<b x (d-x.back) := by unfold b;omega
  have pair:=both bp dp B D (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..) : x.leftClock≤J x) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..) : x.rightClock≤J x) (Nat.le_add_right _ _)) v.2.2.2.1 v.2.2.2.2
  have exp : 2^(x.atDepth+1)∣2^(J x+G) := pow_dvd_pow _ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_add_right _ _))
  have z : 2^(x.atDepth+1) ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left exp _) _
  have dz : 2^(x.atDepth+1) ∣ d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left exp _) _
  have pole : b x (n-x.back)+x.shift=2^(J x+G)*(3^k*U) := by rw [B];ring
  have fac : 0<3^k*U := Nat.mul_pos (by positivity) Upos
  exact ⟨_,_,lowerN,lowerD,exact_phase v hn z,exact_phase v hd dz,
    fun _ _ hi hj=>misses v apart bp fac pole hi hj,discount Upos base shrink B D,pair⟩


#print axioms purchase
end CollatzConjecture.HeavyLockSeedStrict
