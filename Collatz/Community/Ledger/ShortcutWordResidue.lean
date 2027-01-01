import Collatz.Community.Ledger.ParityCylinder

/-! Word residue uniqueness for shortcut itineraries.
`word x k` lists the parities of x, T x, ..., T^(k-1) x for T = shortcutStep.
Two starting values share their length-k word exactly when they agree modulo 2^k.
On the ray 82+288h the word of length k ≥ 5 determines exactly h modulo 2^(k-5). -/
namespace CollatzConjecture.ShortcutWordResidue
open ParityCylinder

/-- The length-k shortcutStep parity itinerary of x (0 = even, 1 = odd). -/
def word (x k : ℕ) : Fin k → Fin 2 := parityCode k x

theorem word_apply (x k : ℕ) (i : Fin k) :
    (word x k i).val = shortcutStep^[i.val] x % 2 := rfl

theorem word_eq_iff (x y k : ℕ) : word x k = word y k ↔ x % 2^k = y % 2^k := by
  have pos : 0 < 2^k := by positivity
  constructor
  · intro h
    have hx : parityCode k (x % 2^k) = parityCode k x := parityCode_mod_pow k x
    have hy : parityCode k (y % 2^k) = parityCode k y := parityCode_mod_pow k y
    have e := parityCode_residue_injective k
      (a₁ := ⟨x % 2^k, Nat.mod_lt _ pos⟩) (a₂ := ⟨y % 2^k, Nat.mod_lt _ pos⟩)
      (hx.trans (h.trans hy.symm))
    exact congrArg Fin.val e
  · intro h
    calc word x k = parityCode k (x % 2^k) := (parityCode_mod_pow k x).symm
      _ = parityCode k (y % 2^k) := by rw [h]
      _ = word y k := parityCode_mod_pow k y

theorem ray_mod_iff {k h h' : ℕ} (hk : 5 ≤ k) :
    (82+288*h) % 2^k = (82+288*h') % 2^k ↔ h % 2^(k-5) = h' % 2^(k-5) := by
  have split : (2:ℕ)^k = 32*2^(k-5) := by
    rw [show (32:ℕ) = 2^5 by norm_num, ← pow_add]; congr 1; omega
  have cop : Nat.Coprime (2^(k-5)) 9 := Nat.Coprime.pow_left _ (by norm_num)
  change 82+288*h ≡ 82+288*h' [MOD 2^k] ↔ h ≡ h' [MOD 2^(k-5)]
  rw [split]
  constructor
  · intro e
    have e1 : 32*(9*h) ≡ 32*(9*h') [MOD 32*2^(k-5)] := by
      rw [show 32*(9*h) = 288*h by ring, show 32*(9*h') = 288*h' by ring]
      exact Nat.ModEq.add_left_cancel' 82 e
    have e2 := (Nat.ModEq.mul_left_cancel_iff' (by norm_num : (32:ℕ) ≠ 0)).mp e1
    exact Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.gcd_comm] using cop) e2
  · intro e
    have e1 : 32*(9*h) ≡ 32*(9*h') [MOD 32*2^(k-5)] :=
      (Nat.ModEq.mul_left_cancel_iff' (by norm_num : (32:ℕ) ≠ 0)).mpr (e.mul_left 9)
    have e2 : 288*h ≡ 288*h' [MOD 32*2^(k-5)] := by
      rwa [show 32*(9*h) = 288*h by ring, show 32*(9*h') = 288*h' by ring] at e1
    exact e2.add_left 82

/-- On the ray 82+288h, the length-k word (k ≥ 5) determines exactly h mod 2^(k-5). -/
theorem ray_word_iff {k h h' : ℕ} (hk : 5 ≤ k) :
    word (82+288*h) k = word (82+288*h') k ↔ h % 2^(k-5) = h' % 2^(k-5) :=
  (word_eq_iff _ _ k).trans (ray_mod_iff hk)

#print axioms word_eq_iff
#print axioms ray_word_iff
end CollatzConjecture.ShortcutWordResidue
