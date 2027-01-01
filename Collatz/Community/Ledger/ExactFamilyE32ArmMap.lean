import Mathlib
import Collatz.Community.Ledger.ExactFamilyE32
import Collatz.Community.Ledger.WalletCalledSisterCore

/-!
# The arm map `L` on the exact family `E` (H = 32)

Part think-bf25e2dc15ec. The input map of the deep transport of n-2fbb41e621 is matched with the
landed `WalletCalledSisterCore.L v = 122772455 + 3^17 v`; its partner is `M v = 81 L v - 262`.
The state `L v` lies in the integrality class `4997743566676 mod 2^43` of the transport exactly
on the pieces `U = 903 mod 2048`. The transport itself is not proved here.
-/

namespace CollatzConjecture.ExactFamilyE32ArmMap

open ExactFamilyE32 (pieceResidue exactFamily)
open WalletCalledSisterCore (L M)

/-- The second lower arm is the generalised partner `81 x - 262` of `x = L v`. -/
theorem M_add (v : ℕ) : M v + 262 = 81 * L v := by
  show 9944568593 + 10460353203 * v + 262 = 81 * (122772455 + 129140163 * v)
  omega

theorem M_eq (v : ℕ) : M v = 81 * L v - 262 := by
  have h := M_add v
  omega

/-- `L v` is in the transport class iff `v` is in one class modulo `2^43`. -/
theorem L_class_iff (v : ℕ) :
    L v % 8796093022208 = 4997743566676 ↔ v % 8796093022208 = 1880547249935 := by
  have hL : L v = 122772455 + 129140163 * v := rfl
  have hc : (122772455 + 129140163 * 1880547249935) % 8796093022208 = 4997743566676 := by
    norm_num
  rw [hL]
  constructor
  · intro h
    have h1 : 122772455 + 129140163 * v ≡ 122772455 + 129140163 * 1880547249935
        [MOD 8796093022208] := h.trans hc.symm
    have h2 : 129140163 * v ≡ 129140163 * 1880547249935 [MOD 8796093022208] :=
      Nat.ModEq.add_left_cancel' 122772455 h1
    have h3 : v ≡ 1880547249935 [MOD 8796093022208] :=
      Nat.ModEq.cancel_left_of_coprime (by norm_num) h2
    have h4 : v % 8796093022208 = 1880547249935 % 8796093022208 := h3
    exact h4.trans (by norm_num)
  · intro h
    have h3 : v ≡ 1880547249935 [MOD 8796093022208] := h.trans (by norm_num)
    have h5 : (122772455 + 129140163 * v) % 8796093022208
        = (122772455 + 129140163 * 1880547249935) % 8796093022208 :=
      (h3.mul_left 129140163).add_left 122772455
    exact h5.trans hc

/-- Among the pieces, the transport class is exactly `U = 903 mod 2048`. -/
theorem L_piece_iff {U v : ℕ} (hv : v % 2 ^ 46 = pieceResidue U) :
    L v % 2 ^ 43 = 4997743566676 ↔ U % 2048 = 903 := by
  have hv' : v % 70368744177664 = (17346724482831 + 9178345111552 * U) % 70368744177664 := by
    have h : v % 2 ^ 46 = (17346724482831 + 2137 * 2 ^ 32 * U) % 2 ^ 46 := hv
    norm_num at h
    exact h
  have hp : (2 : ℕ) ^ 43 = 8796093022208 := by norm_num
  rw [hp, L_class_iff]
  omega

/-- The eight labels below `16384`. -/
theorem labels {U : ℕ} (hU : U < 16384) :
    U % 2048 = 903 ↔ U = 903 ∨ U = 2951 ∨ U = 4999 ∨ U = 7047 ∨ U = 9095 ∨ U = 11143 ∨
      U = 13191 ∨ U = 15239 := by
  omega

/-- Members of `E` on the eight pieces enter the transport class. -/
theorem mem_class {U v : ℕ} (_ : v ∈ exactFamily) (hv : v % 2 ^ 46 = pieceResidue U)
    (hU : U % 2048 = 903) : ∃ m, L v = 4997743566676 + 2 ^ 43 * m := by
  have h := (L_piece_iff hv).mpr hU
  refine ⟨L v / 2 ^ 43, ?_⟩
  have hd := Nat.mod_add_div (L v) (2 ^ 43)
  rw [h] at hd
  exact hd.symm

/-- Every arm state is `8 mod 9`; this is the triadic test a transport target must pass. -/
theorem L_mod_nine (v : ℕ) : L v % 9 = 8 := by
  show (122772455 + 129140163 * v) % 9 = 8
  omega

end CollatzConjecture.ExactFamilyE32ArmMap

#print axioms CollatzConjecture.ExactFamilyE32ArmMap.M_eq
#print axioms CollatzConjecture.ExactFamilyE32ArmMap.L_piece_iff
#print axioms CollatzConjecture.ExactFamilyE32ArmMap.mem_class
