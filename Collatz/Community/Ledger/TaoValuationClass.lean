import Mathlib
import Collatz.Ledger.MazurPredecessorDensity

/-! # A prescribed valuation list is one odd residue class (Tao §4)

Lemma L3 of the plan by @mali (note n-93d5570df3): the odd `N` whose first `|as|` Syracuse valuations
are exactly `as` form a single odd residue class modulo `2^(w+1)`, `w` the sum of `as`. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao

/-- One step: exponent `a` and next value `≡ s` mod `2^(w+1)` (`s` odd) is one congruence on `3N+1`. -/
lemma step_iff {N a w s : ℕ} (hs : Odd s) (hsw : s < 2 ^ (w + 1)) :
    (syracuseExponent N = a ∧ syracuse N % 2 ^ (w + 1) = s) ↔
      3 * N + 1 ≡ 2 ^ a * s [MOD 2 ^ (a + w + 1)] := by
  have hstep := two_pow_syracuseExponent_mul_syracuse N
  have hodd := syracuse_odd N
  constructor
  · rintro ⟨rfl, h⟩
    rw [← hstep, add_assoc, pow_add]
    refine Nat.ModEq.mul_left' _ ?_
    unfold Nat.ModEq; rw [h, Nat.mod_eq_of_lt hsw]
  · intro h
    have hd : 2 ^ a ∣ 3 * N + 1 := by
      have h1 := (h.of_dvd (pow_dvd_pow 2 (by omega : a ≤ a + w + 1)))
      exact (h1.dvd_iff dvd_rfl).mpr (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hd
    rw [ht, add_assoc, pow_add] at h
    have h2 : t ≡ s [MOD 2 ^ (w + 1)] := Nat.ModEq.mul_left_cancel' (by positivity) h
    have hto : Odd t := by
      have h3 : t ≡ s [MOD 2] := h2.of_dvd (dvd_pow_self 2 (by omega))
      rw [Nat.odd_iff] at hs ⊢; unfold Nat.ModEq at h3; omega
    -- the power of two is unique
    have he : syracuseExponent N = a := by
      have e : 2 ^ syracuseExponent N * syracuse N = 2 ^ a * t := hstep.trans ht
      have c1 : (2 ^ syracuseExponent N).Coprime t := Nat.Coprime.pow_left _ hto.coprime_two_left
      have c2 : (2 ^ a).Coprime (syracuse N) := Nat.Coprime.pow_left _ hodd.coprime_two_left
      have d1 : 2 ^ syracuseExponent N ∣ 2 ^ a := c1.dvd_of_dvd_mul_right (e ▸ dvd_mul_right _ _)
      have d2 : 2 ^ a ∣ 2 ^ syracuseExponent N := c2.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right _ _)
      exact Nat.pow_right_injective le_rfl (Nat.dvd_antisymm d1 d2)
    refine ⟨he, ?_⟩
    have e : 2 ^ a * syracuse N = 2 ^ a * t := by rw [← he, hstep, ht, he]
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) e]
    unfold Nat.ModEq at h2; rw [h2, Nat.mod_eq_of_lt hsw]

/-- Solving `3N + 1 ≡ c` modulo a power of two. -/
lemma solve_three {k c : ℕ} : ∃ r < 2 ^ k, ∀ N, 3 * N + 1 ≡ c [MOD 2 ^ k] ↔ N % 2 ^ k = r := by
  have hc : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left _ (by norm_num)
  let u : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime 3 hc.symm
  have hu : (u : ZMod (2 ^ k)) = 3 := by simp [u, ZMod.coe_unitOfCoprime]
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  refine ⟨((↑u⁻¹ : ZMod (2 ^ k)) * ((c : ZMod (2 ^ k)) - 1)).val, ZMod.val_lt _, fun N => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.val_natCast]
  rw [(ZMod.val_injective (2 ^ k)).eq_iff, Units.eq_inv_mul_iff_mul_eq, hu]
  push_cast
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

theorem valuationList_eq_iff_residue (as : List ℕ+) :
    ∃ r : ℕ, Odd r ∧ r < 2 ^ (taoTupleWeight as + 1) ∧ ∀ (N : ℕ) (hN : Odd N),
      syracuseValuationPNatList as.length N hN = as ↔ N % 2 ^ (taoTupleWeight as + 1) = r := by
  induction as with
  | nil =>
    refine ⟨1, odd_one, by simp [taoTupleWeight], fun N hN => ?_⟩
    simpa [taoTupleWeight, syracuseValuationPNatList] using Nat.odd_iff.mp hN
  | cons a as ih =>
    obtain ⟨s, hs, hsw, h⟩ := ih
    obtain ⟨r, hr, hsol⟩ := solve_three (k := (a : ℕ) + taoTupleWeight as + 1) (c := 2 ^ (a : ℕ) * s)
    have hw : taoTupleWeight (a :: as) = a + taoTupleWeight as := by simp [taoTupleWeight]
    rw [hw]
    refine ⟨r, ?_, hr, fun N hN => ?_⟩
    · have h1 := (hsol r).mpr (Nat.mod_eq_of_lt hr)
      have h2 := h1.of_dvd (dvd_pow_self 2 (by omega))
      have h3 : 2 ^ (a : ℕ) * s ≡ 0 [MOD 2] :=
        (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_right (dvd_pow_self 2 a.pos.ne') _)
      have h4 := h2.trans h3
      rw [Nat.odd_iff]; unfold Nat.ModEq at h4; omega
    · rw [← hsol, ← step_iff hs hsw, ← h (syracuse N) (syracuse_odd N)]
      exact List.cons_eq_cons.trans (and_congr_left' PNat.coe_inj.symm)

/-- Two odd numbers share their first valuations iff they agree modulo `2^(w+1)`. -/
theorem valuationList_eq_iff_modEq (as : List ℕ+) {N : ℕ} (hN : Odd N)
    (h : syracuseValuationPNatList as.length N hN = as) (N' : ℕ) (hN' : Odd N') :
    syracuseValuationPNatList as.length N' hN' = as ↔
      N' ≡ N [MOD 2 ^ (taoTupleWeight as + 1)] := by
  obtain ⟨r, -, -, hr⟩ := valuationList_eq_iff_residue as
  rw [hr N' hN', ← (hr N hN).mp h]; rfl

end CollatzConjecture.TaoTransfer
