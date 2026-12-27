import Mathlib
import Collatz.Community.Ledger.ExactFamilyE32
import Collatz.Community.Ledger.WalletCalledSisterCore
import Collatz.Community.Ledger.NeighbourRayE1Identities
import Collatz.Community.Ledger.ExactFamilyE32ArmMap

/-!
# The deep transport map on eight pieces of the exact family `E` (H = 32)

Part lean-46934c8fc3e2, claim of n-2fbb41e621. The map
`phi x = 3^19 x / 2^43 + 7112604306889 / 2^41` acts on the arm state `x = L v`
(`WalletCalledSisterCore.L`), not on `v`. On the pieces `U = 903 mod 2048`, and on no other
piece, it is integral; there 43 shortcut steps send the pair `(L v, M v) = (x, 81 x - 262)` to the
smaller pair `(y, 81 y - 262)` with `y = phi x`. The target is `2 mod 9` while every `L w` is
`8 mod 9`, so the target is never the arm state of any `w`, in particular of no `w` in `E`.

The count `8 / 8192 = 1 / 1024` is a statement about piece labels only.
-/

namespace CollatzConjecture.ExactFamilyE32DeepTransport

open ExactFamilyE32 (pieceResidue exactFamily)
open WalletCalledSisterCore (L M)
open NeighbourRayE1 (run run_eval)

/-- The transport map of n-2fbb41e621. -/
def phi (x : ℚ) : ℚ := 3 ^ 19 * x / 2 ^ 43 + 7112604306889 / 2 ^ 41

theorem slope_lt_one : (3 : ℚ) ^ 19 / 2 ^ 43 < 1 := by norm_num

/-! ### The two 43-step runs -/

set_option maxRecDepth 100000 in
theorem runLower : run 43 (4997743566676, 8796093022208) =
    some (660371006, 1162261467) := by
  first | decide +kernel | rfl | decide

set_option maxRecDepth 100000 in
theorem runUpper : run 43 (404817228900494, 712483534798848) =
    some (53490051224, 94143178827) := by
  first | decide +kernel | rfl | decide

theorem lower (m : ℕ) :
    shortcutStep^[43] (4997743566676 + 8796093022208 * m) = 660371006 + 1162261467 * m :=
  run_eval 43 _ _ runLower m

theorem upper (m : ℕ) :
    shortcutStep^[43] (81 * (4997743566676 + 8796093022208 * m) - 262)
      = 81 * (660371006 + 1162261467 * m) - 262 := by
  have e : 81 * (4997743566676 + 8796093022208 * m) - 262
      = 404817228900494 + 712483534798848 * m := Nat.sub_eq_of_eq_add (by ring)
  have e' : 81 * (660371006 + 1162261467 * m) - 262
      = 53490051224 + 94143178827 * m := Nat.sub_eq_of_eq_add (by ring)
  rw [e, e']
  exact run_eval 43 _ _ runUpper m

theorem phi_class (m : ℕ) :
    phi ((4997743566676 + 8796093022208 * m : ℕ) : ℚ)
      = ((660371006 + 1162261467 * m : ℕ) : ℚ) := by
  unfold phi
  push_cast
  ring

/-! ### Exactly which pieces are transported -/

/-- `phi x` is a natural number iff `x` is in one class modulo `2^43` (cleared denominators). -/
theorem integral_iff (x : ℕ) :
    (∃ y : ℕ, 8796093022208 * y = 1162261467 * x + 28450417227556) ↔
      x % 8796093022208 = 4997743566676 := by
  constructor
  · rintro ⟨y, hy⟩
    have h1 : 1162261467 * x + 28450417227556
        ≡ 1162261467 * 4997743566676 + 28450417227556 [MOD 8796093022208] := by
      show (1162261467 * x + 28450417227556) % 8796093022208
        = (1162261467 * 4997743566676 + 28450417227556) % 8796093022208
      rw [← hy, Nat.mul_mod_right]
    have h2 : 1162261467 * x ≡ 1162261467 * 4997743566676 [MOD 8796093022208] :=
      Nat.ModEq.add_right_cancel' 28450417227556 h1
    have h3 : x ≡ 4997743566676 [MOD 8796093022208] :=
      Nat.ModEq.cancel_left_of_coprime (by norm_num) h2
    have h4 : x % 8796093022208 = 4997743566676 % 8796093022208 := h3
    exact h4.trans (by norm_num)
  · intro h
    refine ⟨660371006 + 1162261467 * (x / 8796093022208), ?_⟩
    have hd := Nat.mod_add_div x 8796093022208
    rw [h] at hd
    generalize x / 8796093022208 = q at hd ⊢
    omega

/-- Clearing a denominator, with every constant a variable. -/
theorem clear_denom (a c S x y : ℕ) (hS : S ≠ 0) :
    ((a : ℚ) * (x : ℚ) + (c : ℚ)) / (S : ℚ) = (y : ℚ) ↔ S * y = a * x + c := by
  have hS' : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  rw [div_eq_iff hS']
  constructor
  · intro e
    have h : a * x + c = y * S := by exact_mod_cast e
    rw [h]
    exact Nat.mul_comm S y
  · intro e
    have h : (S : ℚ) * (y : ℚ) = (a : ℚ) * (x : ℚ) + (c : ℚ) := by exact_mod_cast e
    exact h.symm.trans (mul_comm _ _)

theorem phi_eq_iff (x y : ℕ) :
    phi (x : ℚ) = (y : ℚ) ↔ 8796093022208 * y = 1162261467 * x + 28450417227556 := by
  have h : phi (x : ℚ) = (((1162261467 : ℕ) : ℚ) * (x : ℚ) + ((28450417227556 : ℕ) : ℚ))
      / ((8796093022208 : ℕ) : ℚ) := by
    unfold phi
    push_cast
    ring
  rw [h]
  exact clear_denom 1162261467 28450417227556 8796093022208 x y (by norm_num)

/-- On the piece `U`, `phi (L v)` is a natural number iff `U = 903 mod 2048`. -/
theorem piece_integral_iff {U v : ℕ} (hv : v % 2 ^ 46 = pieceResidue U) :
    (∃ y : ℕ, phi (L v : ℚ) = (y : ℚ)) ↔ U % 2048 = 903 := by
  have hp : (2 : ℕ) ^ 43 = 8796093022208 := by norm_num
  have h := ExactFamilyE32ArmMap.L_piece_iff hv
  rw [hp] at h
  rw [← h, ← integral_iff]
  exact exists_congr fun y => phi_eq_iff (L v) y

/-! ### The transport -/

/-- The target residue: `2 mod 9`, whereas every arm state is `8 mod 9`. -/
theorem target_not_arm (m w : ℕ) : 660371006 + 1162261467 * m ≠ L w := by
  intro h
  have h9 := ExactFamilyE32ArmMap.L_mod_nine w
  rw [← h] at h9
  omega

/-- **Deep transport.** For `v` in `E` on a piece `U = 903 mod 2048`, 43 shortcut steps send
`(L v, 81 L v - 262)` to `(y, 81 y - 262)` with `y = phi (L v)`, `0 < y < L v`, and `y` is not
the arm state of any `w`. -/
theorem deep_transport {U v : ℕ} (hE : v ∈ exactFamily) (hv : v % 2 ^ 46 = pieceResidue U)
    (hU : U % 2048 = 903) :
    ∃ y : ℕ, shortcutStep^[43] (L v) = y ∧ shortcutStep^[43] (81 * L v - 262) = 81 * y - 262 ∧
      phi (L v : ℚ) = (y : ℚ) ∧ 0 < y ∧ y < L v ∧ ∀ w, y ≠ L w := by
  obtain ⟨m, hm⟩ := ExactFamilyE32ArmMap.mem_class hE hv hU
  have hp : (2 : ℕ) ^ 43 = 8796093022208 := by norm_num
  rw [hp] at hm
  rw [hm]
  exact ⟨660371006 + 1162261467 * m, lower m, upper m, phi_class m, by omega, by omega,
    target_not_arm m⟩

/-- The same transport on the landed second arm `M v`. -/
theorem deep_transport_M {U v : ℕ} (hE : v ∈ exactFamily) (hv : v % 2 ^ 46 = pieceResidue U)
    (hU : U % 2048 = 903) :
    ∃ y : ℕ, shortcutStep^[43] (L v) = y ∧ shortcutStep^[43] (M v) = 81 * y - 262 ∧
      0 < y ∧ y < L v ∧ ∀ w, y ≠ L w := by
  obtain ⟨y, h1, h2, -, h4, h5, h6⟩ := deep_transport hE hv hU
  refine ⟨y, h1, ?_, h4, h5, h6⟩
  rw [ExactFamilyE32ArmMap.M_eq]
  exact h2

/-- The hypotheses of `deep_transport` are satisfiable: a member of `E` on the piece `903`. -/
theorem witness : 109522438467529297164626415375 ∈ exactFamily ∧
    109522438467529297164626415375 % 2 ^ 46 = pieceResidue 903 := by
  refine ⟨?_, by decide +kernel⟩
  show 3 ^ 32 ≤ 109522438467529297164626415375 ∧ 109522438467529297164626415375 % 2 ^ 33 = 7941508879 ∧
    109522438467529297164626415375 % 3 ^ 32 = 4 * 3 ^ 30
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### Counting labels -/

/-- Distinct labels below `16384` are distinct pieces. -/
theorem pieces_distinct {U V : ℕ} (hU : U < 16384) (hV : V < 16384)
    (h : pieceResidue U = pieceResidue V) : U = V := by
  have h' : (17346724482831 + 9178345111552 * U) % 70368744177664
      = (17346724482831 + 9178345111552 * V) % 70368744177664 := by
    have h0 : (17346724482831 + 2137 * 2 ^ 32 * U) % 2 ^ 46
        = (17346724482831 + 2137 * 2 ^ 32 * V) % 2 ^ 46 := h
    norm_num at h0
    exact h0
  omega

theorem transported_labels :
    (Finset.range 16384).filter (fun U => U % 2048 = 903)
      = {903, 2951, 4999, 7047, 9095, 11143, 13191, 15239} := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem odd_labels_card :
    ((Finset.range 16384).filter (fun U => U % 2 = 1)).card = 8192 := by
  have h : (Finset.range 16384).filter (fun U => U % 2 = 1)
      = (Finset.range 8192).image (fun j => 2 * j + 1) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨U / 2, by omega, by omega⟩
    · rintro ⟨j, h1, h2⟩
      omega
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by
    have hab' : 2 * a + 1 = 2 * b + 1 := hab
    omega), Finset.card_range]

/-- Exactly `1/1024` of the odd labels are transported. -/
theorem label_share :
    1024 * ((Finset.range 16384).filter (fun U => U % 2048 = 903)).card
      = ((Finset.range 16384).filter (fun U => U % 2 = 1)).card := by
  rw [transported_labels, odd_labels_card]
  rfl

end CollatzConjecture.ExactFamilyE32DeepTransport

#print axioms CollatzConjecture.ExactFamilyE32DeepTransport.piece_integral_iff
#print axioms CollatzConjecture.ExactFamilyE32DeepTransport.deep_transport
#print axioms CollatzConjecture.ExactFamilyE32DeepTransport.deep_transport_M
#print axioms CollatzConjecture.ExactFamilyE32DeepTransport.witness
#print axioms CollatzConjecture.ExactFamilyE32DeepTransport.label_share
