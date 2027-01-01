import Collatz.Community.Ledger.M331EndpointLock

/-! Endpoint lock on both arms (n-ef2736e550, §1). The upper arm `9P(s) - 1`, `9c(s) - 1` locks
the same way as the lower arm. Uniqueness of `2^a 3^b` then forces one shared pair: `j - i =
j' - i' = Δ`, `oP - oc = oU - oc' = δ`, and `β = 2^(24+Δ) 3^(7+δ)`. The meeting also holds at
the maximal clocks `24 + d` and `24 + d + Δ`. -/

namespace CollatzConjecture.M331EndpointLockBoth
open Function M331EndpointLock

/-- Upper arm: `T^i' (9P(s) - 1) = T^j' (9c(s) - 1)` on `s = r + 2^d u`, `i' ≤ 24 + d`. -/
theorem upper (r d i j α β : ℕ) (hi : i ≤ 24 + d) (hβ : 0 < β) (hc : 0 < α + β * r)
    (h : ∀ u, shortcutStep^[i] (9 * P (r + 2 ^ d * u) - 1) =
      shortcutStep^[j] (9 * (α + β * (r + 2 ^ d * u)) - 1)) :
    β * 2 ^ i * 3 ^ shortcutOddCount j (9 * (α + β * r) - 1) =
      2 ^ (24 + j) * 3 ^ (7 + shortcutOddCount i (9 * P r - 1)) := by
  have hP : 0 < P r := by unfold P; omega
  obtain ⟨m', hb, hs⟩ := lock (9 * P r - 1) (2 ^ (24 + d - i) * 3 ^ 9) i (9 * (α + β * r) - 1)
    (β * 2 ^ d * 9) j (by positivity) (fun u => by
      have e1 : 9 * P (r + 2 ^ d * u) - 1 = 9 * P r - 1 + 2 ^ i * (2 ^ (24 + d - i) * 3 ^ 9) * u := by
        rw [P_split r d i u hi, show 2 ^ i * (2 ^ (24 + d - i) * 3 ^ 9) * u =
          9 * (2 ^ i * (2 ^ (24 + d - i) * 3 ^ 7) * u) by ring]
        generalize 2 ^ i * (2 ^ (24 + d - i) * 3 ^ 7) * u = X
        omega
      have e2 : 9 * (α + β * (r + 2 ^ d * u)) - 1 = 9 * (α + β * r) - 1 + β * 2 ^ d * 9 * u := by
        rw [show α + β * (r + 2 ^ d * u) = α + β * r + β * 2 ^ d * u by ring,
          show β * 2 ^ d * 9 * u = 9 * (β * 2 ^ d * u) by ring]
        generalize β * 2 ^ d * u = X
        omega
      rw [← e1, h u, e2])
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at hs
  have := combine (c := 9) hi (by rw [hb]) hs
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9)
  calc 9 * (β * 2 ^ i * 3 ^ shortcutOddCount j (9 * (α + β * r) - 1))
      = β * 9 * 2 ^ i * 3 ^ shortcutOddCount j (9 * (α + β * r) - 1) := by ring
    _ = _ := this
    _ = _ := by ring

lemma two_le {a b c e : ℕ} (hac : a ≤ c) (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ e) : a = c := by
  by_contra hne
  have h3 : 3 ^ b = 2 ^ (c - a) * 3 ^ e := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) a)
    rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hac]
  obtain ⟨k, hk⟩ : ∃ k, c - a = k + 1 := ⟨c - a - 1, by omega⟩
  rw [hk] at h3
  have : 2 ∣ 3 ^ b := ⟨2 ^ k * 3 ^ e, by rw [h3, pow_succ]; ring⟩
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this) (by decide)

/-- Uniqueness of `2^a 3^b`. -/
theorem uniq {a b c e : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ e) : a = c ∧ b = e := by
  have hac : a = c := by
    rcases le_total a c with h' | h'
    · exact two_le h' h
    · exact (two_le h' h.symm).symm
  subst hac
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3)
    (Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) a) h)⟩

/-- Shared pair: two lock equations for the same `β` have equal `Δ` and `δ`. -/
theorem shared {β i c A B i' c' A' B' : ℕ} (h1 : β * 2 ^ i * 3 ^ c = 2 ^ A * 3 ^ B)
    (h2 : β * 2 ^ i' * 3 ^ c' = 2 ^ A' * 3 ^ B') : A + i' = A' + i ∧ B + c' = B' + c := by
  have e : 2 ^ (A + i') * 3 ^ (B + c') = 2 ^ (A' + i) * 3 ^ (B' + c) := by
    have := congrArg (· * (2 ^ i' * 3 ^ c')) h1
    have h2' := congrArg (· * (2 ^ i * 3 ^ c)) h2
    rw [pow_add, pow_add, pow_add, pow_add]
    calc 2 ^ A * 2 ^ i' * (3 ^ B * 3 ^ c') = 2 ^ A * 3 ^ B * (2 ^ i' * 3 ^ c') := by ring
      _ = β * 2 ^ i * 3 ^ c * (2 ^ i' * 3 ^ c') := this.symm
      _ = β * 2 ^ i' * 3 ^ c' * (2 ^ i * 3 ^ c) := by ring
      _ = _ := by rw [h2']; ring
  exact uniq e

/-- Explicit form `β = 2^(A-i) 3^(B-c)`. -/
theorem explicit {β i c A B : ℕ} (h : β * 2 ^ i * 3 ^ c = 2 ^ A * 3 ^ B) :
    i ≤ A ∧ c ≤ B ∧ β = 2 ^ (A - i) * 3 ^ (B - c) := by
  have hiA : i ≤ A := by
    by_contra hlt
    have e : β * 2 ^ (i - A) * 3 ^ c = 3 ^ B := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) A)
      rw [← h, show i = A + (i - A) by omega, pow_add]; ring_nf; rw [Nat.add_sub_cancel_left]
    obtain ⟨k, hk⟩ : ∃ k, i - A = k + 1 := ⟨i - A - 1, by omega⟩
    rw [hk] at e
    have : 2 ∣ 3 ^ B := ⟨β * 2 ^ k * 3 ^ c, by rw [← e, pow_succ]; ring⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this) (by decide)
  have hcB : c ≤ B := by
    by_contra hlt
    have e : β * 2 ^ i * 3 ^ (c - B) = 2 ^ A := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 3) B)
      rw [← h, show c = B + (c - B) by omega, pow_add]; ring_nf; rw [Nat.add_sub_cancel_left]
    obtain ⟨k, hk⟩ : ∃ k, c - B = k + 1 := ⟨c - B - 1, by omega⟩
    rw [hk] at e
    have : 3 ∣ 2 ^ A := ⟨β * 2 ^ i * 3 ^ k, by rw [← e, pow_succ]; ring⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three this) (by decide)
  refine ⟨hiA, hcB, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ i * 3 ^ c) ?_⟩
  calc β * (2 ^ i * 3 ^ c) = 2 ^ A * 3 ^ B := by rw [← h]; ring
    _ = 2 ^ (A - i) * 3 ^ (B - c) * (2 ^ i * 3 ^ c) := by
      rw [show A = (A - i) + i by omega, show B = (B - c) + c by omega, pow_add, pow_add,
        Nat.add_sub_cancel, Nat.add_sub_cancel]; ring

/-- Maximal clocks: a lower meeting at `(i, j)` with `i ≤ 24 + d` also holds at
`(24 + d, j + (24 + d - i))`. -/
theorem maximal (r d i j α β : ℕ) (hi : i ≤ 24 + d)
    (h : ∀ u, shortcutStep^[i] (P (r + 2 ^ d * u)) = shortcutStep^[j] (α + β * (r + 2 ^ d * u)))
    (u : ℕ) : shortcutStep^[24 + d] (P (r + 2 ^ d * u)) =
      shortcutStep^[j + (24 + d - i)] (α + β * (r + 2 ^ d * u)) := by
  have := persist (f := fun u => P (r + 2 ^ d * u)) (g := fun u => α + β * (r + 2 ^ d * u)) h
    (24 + d - i) u
  rwa [Nat.add_sub_cancel' hi] at this

/-- The endpoint lock: both arms with `i, i' ≤ 24 + d` share `Δ = j - i = j' - i'` and
`δ = oP - oc = oU - oc'`, and `β = 2^(24+Δ) 3^(7+δ)`. -/
theorem endpoint_lock (r d i j i' j' α β : ℕ) (hi : i ≤ 24 + d) (hi' : i' ≤ 24 + d) (hβ : 0 < β)
    (hl : ∀ u, shortcutStep^[i] (P (r + 2 ^ d * u)) =
      shortcutStep^[j] (α + β * (r + 2 ^ d * u)))
    (hu : ∀ u, shortcutStep^[i'] (9 * P (r + 2 ^ d * u) - 1) =
      shortcutStep^[j'] (9 * (α + β * (r + 2 ^ d * u)) - 1)) :
    (j : ℤ) - i = (j' : ℤ) - i' ∧
      (shortcutOddCount i (P r) : ℤ) - shortcutOddCount j (α + β * r) =
        (shortcutOddCount i' (9 * P r - 1) : ℤ) - shortcutOddCount j' (9 * (α + β * r) - 1) ∧
      i ≤ 24 + j ∧ shortcutOddCount j (α + β * r) ≤ 7 + shortcutOddCount i (P r) ∧
      β = 2 ^ (24 + j - i) * 3 ^ (7 + shortcutOddCount i (P r) - shortcutOddCount j (α + β * r)) := by
  obtain ⟨hc, -, h1⟩ := lower r d i j α β hi hβ hl
  have h2 := upper r d i' j' α β hi' hβ hc hu
  obtain ⟨s1, s2⟩ := shared h1 h2
  obtain ⟨e1, e2, e3⟩ := explicit h1
  exact ⟨by omega, by omega, e1, e2, e3⟩

end CollatzConjecture.M331EndpointLockBoth
