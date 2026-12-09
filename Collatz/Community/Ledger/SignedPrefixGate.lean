import Mathlib
import Collatz.Ledger.DirectSignedCycleGate

/-!
# Signed-prefix transfer of affine gates to arbitrary parity prefixes

Formalizes, and generalizes to any signed reference `−ρ`, the written claim
"Every finite negative prefix ending at −17 gives a forbidden cylinder"
(Astra campaign, descent notes, `mixed-rise-reset-visitors.md`). The `−17` gate is
Anton's `directSignedCycleGate_of_residue` (imported, not re-proved).

* `prefix_signed_bound`: for EVERY start `a`, clock `H`, `ρ ≥ 1`, with `K` odd inputs
  among the first `H` shortcut steps, `2^H (T^H a + ρ) = 3^K a + C` with `3^K ≤ C` and
  `2^K C ≤ ρ 2^H 3^K` (the signed start `−C/3^K` of the same word ending at `−ρ` has
  size at most `ρ 2^(H−K)` for every word; it is an integer iff `3^K ∣ T^H a + ρ`).
* `meetsSmaller_of_signedPrefix`: a gate with visitor `(b+ρ)/2^j − 1` transfers to every
  prefix with `b + ρ = 3^K 2^(j+1) q`, `3q + ρ ≤ 2^(j+1) q`, `K ≥ 1`; the smaller start
  is `3·2^K·q − 1`, reaching the visitor by `K − 1` pure gap-one steps.
* `meetsSmaller_of_signedPrefix_gate17`: the `−17` instance, no gate hypothesis.

Route: Mixed descent (`MixedDescent.remaining_mergers`); eliminates a family, closes no link.
-/

namespace CollatzConjecture.SignedPrefixGate

open Function

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if Even n then 0 else 1) + oddCount k (shortcutStep n)

theorem oddCount_le (k n : ℕ) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    have := ih (shortcutStep n)
    split_ifs <;> omega

theorem prefix_signed_bound (ρ H a : ℕ) (hρ : 1 ≤ ρ) :
    ∃ C, 2 ^ H * (shortcutStep^[H] a + ρ) = 3 ^ oddCount H a * a + C ∧
      3 ^ oddCount H a ≤ C ∧
      2 ^ oddCount H a * C ≤ ρ * 2 ^ H * 3 ^ oddCount H a := by
  induction H generalizing a with
  | zero => exact ⟨ρ, by simp [oddCount], by simpa [oddCount] using hρ, by simp [oddCount]⟩
  | succ H ih =>
    obtain ⟨C', hC', hlo, hhi⟩ := ih (shortcutStep a)
    set K := oddCount H (shortcutStep a) with hK
    set a' := shortcutStep a with ha'
    rw [iterate_succ_apply, ← ha']
    by_cases he : Even a
    · have hodd : oddCount (H + 1) a = K := by simp [oddCount, he, hK, ha']
      have h2 : a = 2 * a' := by
        rw [ha', shortcutStep, if_pos he]; obtain ⟨r, hr⟩ := he; omega
      refine ⟨2 * C', ?_, ?_, ?_⟩
      · rw [hodd, pow_succ]; nlinarith [hC']
      · rw [hodd]; omega
      · rw [hodd, pow_succ]; nlinarith [hhi]
    · have hodd : oddCount (H + 1) a = K + 1 := by
        simp [oddCount, he, hK, ha']; omega
      have h2 : 2 * a' = 3 * a + 1 := by
        rw [ha', shortcutStep, if_neg he]
        rw [Nat.not_even_iff_odd] at he; obtain ⟨r, hr⟩ := he; omega
      refine ⟨2 * C' + 3 ^ K, ?_, ?_, ?_⟩
      · rw [hodd, pow_succ, pow_succ]; nlinarith [hC']
      · rw [hodd, pow_succ]; omega
      · rw [hodd, pow_succ, pow_succ, pow_succ]
        have h1 : 2 ^ K * 3 ^ K ≤ 2 ^ K * C' := Nat.mul_le_mul_left _ hlo
        nlinarith [hhi, h1]

theorem pure_odd_ascent (j M : ℕ) (hM : 0 < M) :
    shortcutStep^[j] (2 ^ (j + 1) * M - 1) = 2 * 3 ^ j * M - 1 := by
  induction j generalizing M with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply]
    have hpos : 0 < 2 ^ (j + 2) * M := by positivity
    have hodd : ¬Even (2 ^ (j + 2) * M - 1) := by
      rw [Nat.not_even_iff_odd]
      have : Even (2 ^ (j + 2) * M) := by
        rw [pow_succ]; exact ⟨2 ^ (j + 1) * M, by ring⟩
      obtain ⟨r, hr⟩ := this
      exact ⟨r - 1, by omega⟩
    have hstep : shortcutStep (2 ^ (j + 1 + 1) * M - 1) = 2 ^ (j + 1) * (3 * M) - 1 := by
      rw [shortcutStep, if_neg hodd]
      have e : 2 ^ (j + 1 + 1) * M = 2 * (2 ^ (j + 1) * M) := by ring
      have e2 : 2 ^ (j + 1) * (3 * M) = 3 * (2 ^ (j + 1) * M) := by ring
      have hp : 0 < 2 ^ (j + 1) * M := by positivity
      rw [e, e2]; omega
    rw [hstep, ih (3 * M) (by omega)]
    congr 1; ring

theorem meetsSmaller_of_signedPrefix (ρ j cb cv a H q : ℕ) (hρ : 1 ≤ ρ)
    (hK : 1 ≤ oddCount H a)
    (hq : shortcutStep^[H] a + ρ = 3 ^ oddCount H a * 2 ^ (j + 1) * q)
    (hbig : 3 * q + ρ ≤ 2 ^ (j + 1) * q)
    (hgate : shortcutStep^[cv] ((shortcutStep^[H] a + ρ) / 2 ^ j - 1) =
      shortcutStep^[cb] (shortcutStep^[H] a)) :
    MeetsSmaller a := by
  obtain ⟨C, hC, -, hhi⟩ := prefix_signed_bound ρ H a hρ
  set b := shortcutStep^[H] a with hb
  set K := oddCount H a with hKdef
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  have hvis : (b + ρ) / 2 ^ j - 1 = 2 * 3 ^ (K - 1) * (3 * q) - 1 := by
    have h3 : 3 ^ K = 3 * 3 ^ (K - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hq, h3, pow_succ]
    have : 3 * 3 ^ (K - 1) * (2 ^ j * 2) * q = 2 ^ j * (2 * 3 ^ (K - 1) * (3 * q)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  set x := 2 ^ ((K - 1) + 1) * (3 * q) - 1 with hx
  have hv : shortcutStep^[K - 1] x = (b + ρ) / 2 ^ j - 1 := by
    rw [hx, pure_odd_ascent (K - 1) (3 * q) (by omega), hvis]
  have hmeet : shortcutStep^[cv + (K - 1)] x = shortcutStep^[cb + H] a := by
    rw [iterate_add_apply, hv, hgate, iterate_add_apply]
  have hKH : K ≤ H := oddCount_le H a
  have hK1 : (K - 1) + 1 = K := by omega
  rw [hK1] at hx
  have hPQ : 2 ^ K ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hKH
  have hxa : x < a := by
    have e1 : 2 ^ H * (3 ^ K * 2 ^ (j + 1) * q) = 3 ^ K * a + C := by rw [← hq]; exact hC
    have key : 3 ^ K * 2 ^ K * (2 ^ K * (3 * q)) < 3 ^ K * 2 ^ K * (a + 1) := by
      have e2 : 2 ^ K * (3 ^ K * a) + 2 ^ K * C =
          2 ^ K * (2 ^ H * (3 ^ K * 2 ^ (j + 1) * q)) := by rw [e1]; ring
      have hS : 0 < 3 ^ K := by positivity
      have hQ : 0 < 2 ^ K := by positivity
      clear_value x b K
      generalize 2 ^ (j + 1) = J at hbig e2 ⊢
      generalize 2 ^ K = Q at hPQ e2 hhi hQ ⊢
      generalize 2 ^ H = P at hPQ e2 hhi ⊢
      generalize 3 ^ K = S at e2 hhi hS ⊢
      have f0 : (3 * q + ρ) * (P * Q * S) ≤ J * q * (P * Q * S) :=
        Nat.mul_le_mul_right _ hbig
      have f1 : S * Q * (3 * q) * Q ≤ S * Q * (3 * q) * P := Nat.mul_le_mul_left _ hPQ
      have f2 : ρ * P * S * 1 ≤ ρ * P * S * Q := Nat.mul_le_mul_left _ hQ
      have f3 : 0 < S * Q := Nat.mul_pos hS hQ
      nlinarith [f0, f1, f2, f3, e2, hhi]
    have := lt_of_mul_lt_mul_left key
    have hxp : 0 < 2 ^ K * (3 * q) := by positivity
    omega
  have hxpos : 0 < x := by
    have : 2 ≤ 2 ^ K * (3 * q) := by
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      nlinarith
    omega
  obtain ⟨i₁, hi₁⟩ := exists_collatzIterate_eq_shortcutIterate (cb + H) a
  obtain ⟨i₂, hi₂⟩ := exists_collatzIterate_eq_shortcutIterate (cv + (K - 1)) x
  exact ⟨x, i₁, i₂, hxpos, hxa, hi₁.trans (hmeet.symm.trans hi₂.symm)⟩

theorem meetsSmaller_of_signedPrefix_gate17 (a H : ℕ)
    (hgate : shortcutStep^[H] a % 2 ^ 24 = 10639)
    (hK : 1 ≤ oddCount H a)
    (hdvd : 3 ^ oddCount H a ∣ shortcutStep^[H] a + 17) :
    MeetsSmaller a := by
  have hg : shortcutStep^[H] a % 16777216 = 10639 := by simpa using hgate
  obtain ⟨m, hm⟩ := hdvd
  have h32 : 32 ∣ m := by
    have hcop : Nat.Coprime 32 (3 ^ oddCount H a) := Nat.Coprime.pow_right _ (by norm_num)
    have : 32 ∣ 3 ^ oddCount H a * m := by rw [← hm]; omega
    exact hcop.dvd_of_dvd_mul_left this
  obtain ⟨q, hq⟩ := h32
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hq; subst hq; simp at hm
    · exact h
  obtain ⟨_, hbz, hvz⟩ := directSignedCycleGate_of_residue hgate
  have h16 : (2 : ℕ) ^ (3 + 1) = 16 := by norm_num
  have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  refine meetsSmaller_of_signedPrefix 17 3 24 21 a H (2 * q) (by norm_num) hK ?_ ?_ ?_
  · rw [hm, hq, h16]; ring
  · rw [h16]; omega
  · rw [h8, show (shortcutStep^[H] a + 17) / 8 - 1 = (shortcutStep^[H] a + 9) / 8 by omega]
    exact hvz.trans hbz.symm

#print axioms prefix_signed_bound
#print axioms meetsSmaller_of_signedPrefix
#print axioms meetsSmaller_of_signedPrefix_gate17

end CollatzConjecture.SignedPrefixGate
