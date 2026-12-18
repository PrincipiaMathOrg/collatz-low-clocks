import Mathlib
import Collatz.Community.Ledger.ParityWordResidue

/-!
# Parity word bijection / forcing cylinders

The map `x ↦ word L x` from residues `x < 2^L` to binary words of
length `L` is a bijection: injectivity is `ParityWordResidue`, and
surjectivity is by predecessor construction (the odd predecessor uses
`3` invertible modulo `2^(L+1)`). Hence every binary word forces a
unique residue cylinder modulo `2^L`.
-/

namespace ParityWordBijection

open GuardOorParityPrefix ParityWordResidue

/-- Injectivity on residues. -/
theorem word_injOn (L : ℕ) :
    Set.InjOn (word L) (Set.Iio (2 ^ L)) := by
  intro x hx y hy h
  have hmod : x ≡ y [MOD 2 ^ L] := modEq_of_word_eq L h
  simp only [Set.mem_Iio] at hx hy
  exact Nat.ModEq.eq_of_lt_of_lt hmod hx hy

/-- Odd predecessor: some odd `x < 2^(L+1)` with `T x ≡ y [MOD 2^L]`. -/
theorem exists_odd_pred (L y : ℕ) :
    ∃ x, x < 2 ^ (L + 1) ∧ x % 2 = 1 ∧ T x ≡ y [MOD 2 ^ L] := by
  set n := 2 ^ (L + 1) with hn
  have hn0 : NeZero n := ⟨by positivity⟩
  have hunit : IsUnit (3 : ZMod n) := by
    have h : IsUnit (((3 : ℕ) : ZMod n)) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.symm
      apply Nat.Coprime.pow_left
      decide
    exact_mod_cast h
  obtain ⟨u, hu⟩ := hunit
  -- Solve 3x = 2y - 1 in ZMod n.
  set x0 : ZMod n := u⁻¹ * (2 * (y : ZMod n) - 1) with hx0
  have hsol : 3 * x0 = 2 * (y : ZMod n) - 1 := by
    rw [hx0, ← hu]
    simp
  have h2 : (3 * x0.val : ZMod n) = 2 * (y : ZMod n) - 1 := by
    rw [ZMod.natCast_val, ZMod.cast_id]
    exact hsol
  have hmod : 3 * x0.val + 1 ≡ 2 * y [MOD n] := by
    have hcast : ((3 * x0.val + 1 : ℕ) : ZMod n) = ((2 * y : ℕ) : ZMod n) := by
      push_cast
      rw [h2]
      ring
    exact (ZMod.natCast_eq_natCast_iff _ _ n).mp hcast
  have hodd : x0.val % 2 = 1 := by
    have hpar := hmod.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero L) : (2:ℕ) ∣ n)
    simp [Nat.ModEq] at hpar
    omega
  refine ⟨x0.val, ZMod.val_lt x0, hodd, ?_⟩
  have hTx : T x0.val = (3 * x0.val + 1) / 2 := by
    unfold T
    rw [if_neg]
    rw [Nat.even_iff]
    omega
  rw [hTx]
  have hpow : n = 2 * 2 ^ L := by rw [hn, pow_succ]; ring
  rcases eq_add_of_modEq' hmod with ⟨m, hm⟩ | ⟨m, hm⟩
  · apply modEq_of_eq_add_mul'
    refine ⟨m, ?_⟩
    have e1 : n * m = 2 * (2 ^ L * m)
    · rw [hpow]; ring
    omega
  · exact (modEq_of_eq_add_mul' (n := 2 ^ L) ⟨m, by
      have e1 : n * m = 2 * (2 ^ L * m)
      · rw [hpow]; ring
      omega⟩).symm
where
  modEq_of_eq_add_mul' {n a b : ℕ} (h : ∃ m, a = b + n * m) : a ≡ b [MOD n] := by
    obtain ⟨m, rfl⟩ := h
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  eq_add_of_modEq' {n a b : ℕ} (h : a ≡ b [MOD n]) :
      (∃ m, a = b + n * m) ∨ (∃ m, b = a + n * m) := by
    rcases le_total b a with hle | hle
    · left
      obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
      exact ⟨m, by omega⟩
    · right
      obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h
      exact ⟨m, by omega⟩

/-- Surjectivity: every binary word of length `L` is realized by a
unique residue `x < 2^L` (forcing cylinder). -/
theorem exists_unique_word (L : ℕ) (w : List ℕ)
    (hlen : w.length = L) (hbit : ∀ b ∈ w, b < 2) :
    ∃! x, x < 2 ^ L ∧ word L x = w := by
  induction L generalizing w with
  | zero =>
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons b w' => simp at hlen
    refine ⟨0, ⟨by simp, by rw [hw]; rfl⟩, ?_⟩
    rintro x ⟨hx, -⟩
    simp at hx
    omega
  | succ L ih =>
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hlen
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hb : b < 2 := hbit b (by simp)
    have hbit' : ∀ c ∈ w', c < 2 := fun c hc => hbit c (by simp [hc])
    obtain ⟨y, ⟨hy, hwy⟩, hyuniq⟩ := ih w' hlen hbit'
    -- Predecessor with parity b.
    obtain ⟨x, hxlt, hxpar, hxT⟩ : ∃ x, x < 2 ^ (L + 1) ∧ x % 2 = b ∧
        T x ≡ y [MOD 2 ^ L] := by
      interval_cases b
      · exact ⟨2 * y, by
          have hpow : (2:ℕ) ^ (L + 1) = 2 * 2 ^ L
          · rw [pow_succ]; ring
          omega, by omega, by
          have hT : T (2 * y) = y := by
            unfold T
            rw [if_pos (by exact ⟨y, by ring⟩)]
            omega
          rw [hT]⟩
      · obtain ⟨x, hx1, hx2, hx3⟩ := exists_odd_pred L y
        exact ⟨x, hx1, hx2, hx3⟩
    have hword : word (L + 1) x = b :: w' := by
      rw [word_succ, hxpar, word_eq_of_modEq L hxT, hwy]
    refine ⟨x, ⟨hxlt, hword⟩, ?_⟩
    rintro x' ⟨hx'lt, hx'word⟩
    have hmod : x' ≡ x [MOD 2 ^ (L + 1)] :=
      modEq_of_word_eq (L + 1) (by rw [hx'word, hword])
    exact Nat.ModEq.eq_of_lt_of_lt hmod hx'lt hxlt

end ParityWordBijection
