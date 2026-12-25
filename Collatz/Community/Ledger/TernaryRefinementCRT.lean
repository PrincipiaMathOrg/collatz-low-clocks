import Mathlib

/-!
Ternary refinement and compatible locus (abstract core).

Consumer chain: Row314 Remaining callbacks; fixed-padding original
Paid donor cofinally versus nested avoidance is the remaining branch
toward `noDivergentOrbit` / `noNontrivialCycle`. This file supplies
the abstract refinement relation `v` (agreement modulo `3^K`), its
nesting under increasing `K`, the candidate form
`x = c + 3^K * t`, and CRT compatibility of a dyadic class modulo
`2^a` with a ternary class modulo `3^K` for every `K`, with a
representative below `2^a * 3^K`. Identification with the concrete
`V, U, t, c, B, O` data and the Paid donor conclusion are NOT claimed
here; they remain caller hypotheses.
-/

namespace TernaryRefinementCRT

/-- Ternary refinement relation `v`: `x` refines the class of `c`
at depth `K` when they agree modulo `3^K`. -/
def v (K c x : ℕ) : Prop := x % 3 ^ K = c % 3 ^ K

/-- Refinement is reflexive. -/
theorem v_refl (K x : ℕ) : v K x x := rfl

/-- Nesting: refinement at depth `L` implies refinement at any
shallower depth `K ≤ L`. -/
theorem v_mono {K L c x : ℕ} (hKL : K ≤ L) (h : v L c x) : v K c x := by
  unfold v at h ⊢
  have hdvd : 3 ^ K ∣ 3 ^ L := pow_dvd_pow 3 hKL
  rw [← Nat.mod_mod_of_dvd x hdvd, h, Nat.mod_mod_of_dvd c hdvd]

/-- Candidate form: for `c < 3^K`, refinement is exactly
`x = c + 3^K * t` for some `t`. -/
theorem v_iff_candidate {K c x : ℕ} (hc : c < 3 ^ K) :
    v K c x ↔ ∃ t : ℕ, x = c + 3 ^ K * t := by
  constructor
  · intro h
    refine ⟨x / 3 ^ K, ?_⟩
    have h1 : x % 3 ^ K = c := by
      unfold v at h
      rw [h, Nat.mod_eq_of_lt hc]
    calc x = 3 ^ K * (x / 3 ^ K) + x % 3 ^ K := (Nat.div_add_mod x _).symm
      _ = c + 3 ^ K * (x / 3 ^ K) := by rw [h1]; ring
  · rintro ⟨t, rfl⟩
    unfold v
    rw [Nat.add_mul_mod_self_left c (3 ^ K) t, Nat.mod_eq_of_lt hc]

/-- Coprimality of dyadic and ternary moduli. -/
theorem coprime_pow_two_three (a K : ℕ) : Nat.Coprime (2 ^ a) (3 ^ K) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · simp [ha]
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · simp [hK]
    · rw [Nat.coprime_pow_left_iff ha, Nat.coprime_pow_right_iff hK]
      norm_num

/-- CRT compatibility for every `K`: a dyadic class modulo `2^a` and
a ternary class modulo `3^K` have a common representative below
`2^a * 3^K`. -/
theorem crt_compatible (a K r s : ℕ) :
    ∃ x : ℕ, x < 2 ^ a * 3 ^ K ∧ x % 2 ^ a = r % 2 ^ a ∧ v K s x := by
  have hcop : Nat.Coprime (2 ^ a) (3 ^ K) := coprime_pow_two_three a K
  set e := ZMod.chineseRemainder hcop with he
  obtain ⟨x0, hx0⟩ := e.surjective (r, s)
  refine ⟨x0.val, ZMod.val_lt x0, ?_, ?_⟩
  · have h2 : ZMod.castHom (dvd_mul_right (2 ^ a) (3 ^ K)) (ZMod (2 ^ a)) x0
        = r := by
      have h := congrArg Prod.fst hx0
      simpa [he, ZMod.chineseRemainder] using h
    have h1 : (x0.val : ZMod (2 ^ a)) = r := by
      have h3 : (x0.val : ZMod (2 ^ a))
          = ZMod.castHom (dvd_mul_right (2 ^ a) (3 ^ K)) (ZMod (2 ^ a)) x0 := by
        simp [ZMod.cast_natCast]
      rw [h3]
      exact h2
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  · have h2 : ZMod.castHom (dvd_mul_left (3 ^ K) (2 ^ a)) (ZMod (3 ^ K)) x0
        = s := by
      have h := congrArg Prod.snd hx0
      simpa [he, ZMod.chineseRemainder] using h
    have h1 : (x0.val : ZMod (3 ^ K)) = s := by
      have h3 : (x0.val : ZMod (3 ^ K))
          = ZMod.castHom (dvd_mul_left (3 ^ K) (2 ^ a)) (ZMod (3 ^ K)) x0 := by
        simp [ZMod.cast_natCast]
      rw [h3]
      exact h2
    unfold v
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1

end TernaryRefinementCRT
