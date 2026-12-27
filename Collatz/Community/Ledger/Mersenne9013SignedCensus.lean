import Collatz.Community.Ledger.Mersenne9013OriginalRequests
import Collatz.Community.Ledger.Mersenne9013SignedForest
namespace CollatzConjecture.Mersenne9013Forest
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

private theorem row1 : byDepth 1 = [] := by decide +kernel
private theorem row2 : byDepth 2 = [] := by decide +kernel
private theorem row3 : byDepth 3 = [] := by decide +kernel
private theorem row4 : byDepth 4 = [] := by decide +kernel
private theorem row5 : byDepth 5 = [] := by decide +kernel
private theorem row6 : byDepth 6 = [] := by decide +kernel
private theorem row7 : byDepth 7 = [] := by decide +kernel
private theorem row8 : byDepth 8 = [] := by decide +kernel
private theorem row9 : byDepth 9 = [] := by decide +kernel
private theorem row10 : byDepth 10 = [(10,23,8802998)] := by decide +kernel
private theorem row11 : byDepth 11 = [] := by decide +kernel
private theorem row12 : byDepth 12 = [] := by decide +kernel
private theorem row13 : byDepth 13 = [] := by decide +kernel
private theorem row14 : byDepth 14 = [] := by decide +kernel
private theorem row15 : byDepth 15 = [] := by decide +kernel
private theorem row16 : byDepth 16 = [] := by decide +kernel

theorem shallow_fractional (k u p : ℕ) (pos : 1 ≤ k) (cap : k ≤ 16) (hu : u < 33)
    (ku : k+4 ≤ u) (price : 2^u ≤ 144*3^k) (bound : p ≤ ceiling k u)
    (dyadic : p%16=binary k) (triadic : p%modulus k=ternary k u)
    (pass : accepts u k p=true) : k=10 ∧ u=23 ∧ p=8802998 := by
  have mem := candidate_mem k u p (by omega) hu ku price bound dyadic triadic pass
  interval_cases k
  · simp [row1] at mem
  · simp [row2] at mem
  · simp [row3] at mem
  · simp [row4] at mem
  · simp [row5] at mem
  · simp [row6] at mem
  · simp [row7] at mem
  · simp [row8] at mem
  · simp [row9] at mem
  · simp [row10] at mem
    exact ⟨rfl,mem.1,mem.2⟩
  · simp [row11] at mem
  · simp [row12] at mem
  · simp [row13] at mem
  · simp [row14] at mem
  · simp [row15] at mem
  · simp [row16] at mem


theorem unique_fractional {k u p : ℕ} (path : FractionalPath u k p)
    (pos : 1 ≤ k) (cap : k ≤ 16) (price : 2^u ≤ 144*3^k)
    (dyadic : p%16=binary k) (triadic : p%modulus k=ternary k u) :
    k=10 ∧ u=23 ∧ p=8802998 := by
  have uk : u < 33 := by
    by_contra! h
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have up := Nat.pow_le_pow_right (by decide : 0 < 3) cap
    omega
  obtain ⟨ku,bound,ok⟩ := path_sound path
  have more : k+4 ≤ u := by
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    exact extra_bits path
  exact shallow_fractional k u p pos cap uk more price bound dyadic triadic ok

end CollatzConjecture.Mersenne9013Forest

namespace CollatzConjecture.Mersenne9013Sources
open Mersenne9013Forest

private theorem terminal_mods (t k u p l : ℕ) (cap : k ≤ 16) (reserve : k+4 ≤ u)
    (phys : 3^k*(10+144*l)+p=2^u*X t) :
    p%16=binary k ∧ p%modulus k=ternary k u := by
  obtain ⟨v,hv⟩ := X_power t
  have rem : (10*3^k+p)%16=0 := by
    have eq : 10*3^k+p+16*(9*3^k*l)=16*(2^u*2^60*v) := by
      rw [hv] at phys; nlinarith only [phys]
    omega
  constructor
  · unfold binary
    omega
  · have hm : modulus k ∣ 3^(k+2) := pow_dvd_pow _ (Nat.min_le_right _ _)
    have hm' : modulus k ∣ 3^14 := pow_dvd_pow _ (Nat.min_le_left _ _)
    have clear : Nat.ModEq (modulus k) (3^(k+2)*(1+16*l)) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm _)
    have shape : 3^k+p+3^(k+2)*(1+16*l)=2^u*X t := by
      rw [←phys, pow_add]; ring
    have same : Nat.ModEq (modulus k) (3^k+p) (2^u*3378688) := by
      have h := (clear.add_left (3^k+p)).symm
      rw [Nat.add_zero,shape] at h
      exact h.trans (((mod_X t).of_dvd hm').mul_left _)
    have low : 3^k ≤ 2^u*3378688 := by
      have ht : ∀ j < 17, 3^j ≤ 2^(j+4)*3378688 := by decide +kernel
      exact le_trans (ht k (by omega)) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) reserve))
    apply Nat.ModEq.add_left_cancel' (3^k)
    rw [Nat.mul_comm 3378688, Nat.add_sub_of_le low]
    exact same

theorem physical_gate {k u p : ℕ} (path : FractionalPath u k p)
    (pos : 1 ≤ k) (cap : k ≤ 16) (price : 2^u ≤ 144*3^k)
    (t l : ℕ) (phys : 3^k*(10+144*l)+p=2^u*X t) :
    k=10 ∧ u=23 ∧ p=8802998 ∧ l=ell t := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  obtain ⟨two,three⟩ := terminal_mods t _ _ _ l cap (extra_bits path) phys
  obtain ⟨hk,hu,hp⟩ := unique_fractional path pos cap price two three
  refine ⟨hk,hu,hp,?_⟩
  rw [hk,hu,hp] at phys
  have eq := ell_equation t
  omega

end CollatzConjecture.Mersenne9013Sources
