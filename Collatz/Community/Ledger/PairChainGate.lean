import Mathlib
import Collatz.Community.Ledger.PairChainMerge
import Collatz.Community.Ledger.TowerMersenneGate
import Collatz.Community.Ledger.TowerCarries

/-!
# The tower gate is paid in every 2-adic cell

On joshuaalsalihi's tower `2^h w = 17 + 243 k` (`h ≥ 230`), `TowerMersenneGate.gate_of_cert`
pays the gate `P(10 + 144k) ↔ P(9(10 + 144k) - 1)` (under strict Below) from a merge
certificate `certOk j c n p` with `3^(h+2-j) w ≡ c (mod 2^n)`, `3 ≤ j ≤ h + 1`.

* `cert_of_merge`: an equal-clock merge of `3^j U - 1` and `U - 1` at `U` itself is a
  certificate at depth `N` for every `N ≥ p` with `U < 2^N`.
* `gate_dense`: **for every level `h ≥ 230`, every index `3 ≤ j ≤ h + 1` and every 2-adic cell
  `w ≡ r (mod 2^n)`, some tower member `w` in that cell has its gate paid by such a
  certificate.** Proof: `PairChainMerge.dense_merge` on the cell of `3^(h+2-j) r`, then the
  Chinese remainder theorem for `2^N` and `243`.

`TowerCorner` shows the single 2-adic point `w* = 3^(-(h+2))` is never certified, so this is
density, not a cover: every cell holds paid members, while the corner cells need ever deeper
certificates.

Connection to Collatz: OneFamilyChainEndToEnd needs Q on S for noDivergentOrbit /
noNontrivialCycle; on the tower `TowerMersenneGate.gate_iff` reduces Q under Below to the gate.
This file pays the gate on a dense set of tower members at every level; it proves no link of
the chain, and the gate on the remaining members stays open.
-/

namespace CollatzConjecture
namespace PairChainGate

open Function TowerMersenneGate

/-- A merge at `U` itself is a certificate at any depth `N ≥ p` with `U < 2^N`. -/
theorem cert_of_merge {j U p N : ℕ} (hU : 1 ≤ U) (hUN : U < 2 ^ N) (hpN : p ≤ N)
    (hT : shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1))
    (hk : shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j) :
    certOk j U N p = true := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨by omega, hUN⟩, hpN⟩, hT⟩, hk⟩

/-- `3^a` is invertible mod `2^N`. -/
theorem exists_inv (a N U : ℕ) : ∃ w₁ : ℕ, (3 ^ a * w₁) % 2 ^ N = U % 2 ^ N := by
  have hcop : Nat.Coprime (3 ^ a) (2 ^ N) := Nat.Coprime.pow _ _ (by norm_num)
  let u := ZMod.unitOfCoprime (3 ^ a) hcop
  refine ⟨((u⁻¹ : (ZMod (2 ^ N))ˣ) * (U : ZMod (2 ^ N))).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have hu : ((u : ZMod (2 ^ N))) = ((3 ^ a : ℕ) : ZMod (2 ^ N)) := ZMod.coe_unitOfCoprime _ _
  push_cast
  rw [ZMod.natCast_zmod_val, ← mul_assoc]
  have : ((3 : ZMod (2 ^ N)) ^ a) * ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = 1 := by
    rw [show ((3 : ZMod (2 ^ N)) ^ a) = ((3 ^ a : ℕ) : ZMod (2 ^ N)) by push_cast; rfl, ← hu,
      Units.mul_inv]
  rw [this, one_mul]

/-- **The tower gate is paid in every 2-adic cell.** -/
theorem gate_dense {h j : ℕ} (hh : 230 ≤ h) (hj : 3 ≤ j) (hjh : j ≤ h + 1) (n r : ℕ) :
    ∃ w k : ℕ, w % 2 ^ n = r % 2 ^ n ∧ 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧
      ∀ {P : ℕ → Prop}, (∀ m, P m ↔ P (shortcutStep m)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  set a := h + 2 - j
  obtain ⟨U, p, hU, hUc, hT, hk⟩ := PairChainMerge.dense_merge j n (3 ^ a * r)
  set N := p + U + n
  have hUN : U < 2 ^ N := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc := cert_of_merge hU hUN (by omega : p ≤ N) hT hk
  obtain ⟨w₁, hw₁⟩ := exists_inv a N U
  set w₀ := (17 * 2 ^ (161 * h)) % 243 with hw₀
  have hs := TowerCarries.w0_spec h
  have h3 := TowerCarries.w0_mod_three h
  rw [← hw₀] at hs h3
  have hco : Nat.Coprime (2 ^ N) 243 := Nat.Coprime.pow_left _ (by norm_num)
  obtain ⟨w, hw1, hw2⟩ := Nat.chineseRemainder hco w₁ w₀
  -- the 2-adic cell of `3^a w`
  have hUw : (3 ^ a * w) % 2 ^ N = U := by
    have := Nat.ModEq.mul_left (3 ^ a) hw1
    rw [Nat.ModEq] at this
    rw [this, hw₁, Nat.mod_eq_of_lt hUN]
  -- the 3-adic condition
  have h243 : (2 ^ h * w) % 243 = 17 := by
    have := Nat.ModEq.mul_left (2 ^ h) hw2
    rw [Nat.ModEq] at this
    rw [this, hs]
  have hwpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with hz | hz
    · exfalso
      rw [hz] at hw2
      have e : w₀ % 243 = 0 := by rw [Nat.ModEq] at hw2; simpa using hw2.symm
      rw [hw₀, Nat.mod_mod] at e
      rw [hw₀, e] at h3; simp at h3
    · exact hz
  refine ⟨w, 2 ^ h * w / 243, ?_, hwpos, ?_, ?_⟩
  · -- `w` lies in the requested cell
    have h1 : 3 ^ a * w ≡ U [MOD 2 ^ n] := by
      have : 3 ^ a * w ≡ U [MOD 2 ^ N] := by
        rw [Nat.ModEq, hUw, Nat.mod_eq_of_lt hUN]
      exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) this
    have h2 : 3 ^ a * w ≡ 3 ^ a * r [MOD 2 ^ n] := h1.trans hUc
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 3)) h2
  · have := Nat.div_add_mod (2 ^ h * w) 243
    omega
  · intro P hp below
    have hv : 2 ^ h * w = 17 + 243 * (2 ^ h * w / 243) := by
      have := Nat.div_add_mod (2 ^ h * w) 243
      omega
    exact gate_of_cert hh hj hjh hwpos hv hc hUw hp below

end PairChainGate
end CollatzConjecture
