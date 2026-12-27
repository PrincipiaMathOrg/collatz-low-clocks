import Mathlib

/- Helper rigidity (lean-2acd95f746c5, source n-6be1b6786d,
hit characterization n-09bbd42714). A single affine helper meeting
the A arm at clock i and the B arm at clock k (i <= f+2, k <= f)
forces a direct hit A (t+2) = B t with t = max k (i-2) <= f.
The slope equality of the two contacts, cross-multiplied to
natural exponents, is an explicit hypothesis; unique factorization
turns it into the clock identity q + i = k + p + 2 (i.e.
q - p = k - i + 2). Orbit sequences A, B, H are abstract with the
one-step shift A (n+1) = T (A n) etc.; no census, no D_inf claim. -/

namespace HelperRigidity

theorem pow_two_three_inj {a b c d : ℕ}
    (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have h2 : (2 ^ a * 3 ^ b).factorization 2
      = (2 ^ c * 3 ^ d).factorization 2 := by rw [h]
  have h3 : (2 ^ a * 3 ^ b).factorization 3
      = (2 ^ c * 3 ^ d).factorization 3 := by rw [h]
  have e22 : Nat.factorization 2 2 = 1 := by
    rw [Nat.Prime.factorization Nat.prime_two]; simp
  have e32 : Nat.factorization 3 2 = 0 := by
    rw [Nat.Prime.factorization (by norm_num)]; simp
  have e23 : Nat.factorization 2 3 = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two]; simp
  have e33 : Nat.factorization 3 3 = 1 := by
    rw [Nat.Prime.factorization (by norm_num)]; simp
  simp [Nat.factorization_mul, Nat.factorization_pow,
    e22, e32, e23, e33] at h2 h3
  exact ⟨h2, h3⟩

/-- Cross-multiplied slope equality of the two helper contacts:
slope ratio (4/3) * 3^(a_i - a_k) * 2^(k - i)
  = 3^(a_p - a_q) * 2^(q - p), cleared of denominators.
Conclusion: clock identity q + i = k + p + 2 and word-count
identity a_i + a_q = a_k + 1 + a_p. -/
theorem clock_of_slope {i k p q ai ak ap aq : ℕ}
    (h : 2 ^ (k + 2 + p) * 3 ^ (ai + aq)
      = 2 ^ (q + i) * 3 ^ (ak + 1 + ap)) :
    q + i = k + p + 2 ∧ ai + aq = ak + 1 + ap := by
  obtain ⟨h2, h3⟩ := pow_two_three_inj h
  constructor <;> omega

theorem iterate_shift {X : Type*} {T : X -> X} {f : ℕ -> X}
    (hf : ∀ n, f (n + 1) = T (f n)) (n d : ℕ) :
    f (n + d) = T^[d] (f n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : n + (d + 1) = (n + d) + 1 := by omega
    rw [h1, hf, ih]
    exact (Function.iterate_succ_apply' T d (f n)).symm

/-- Helper rigidity: contacts A i = H p, B k = H q with clock
identity q + i = k + p + 2 force the direct hit at
t = max k (i - 2), and t <= f given k <= f, i <= f + 2. -/
theorem helper_rigidity {X : Type*} {T : X -> X}
    {A B H : ℕ -> X} {i k p q f : ℕ}
    (hA : ∀ n, A (n + 1) = T (A n))
    (hB : ∀ n, B (n + 1) = T (B n))
    (hH : ∀ n, H (n + 1) = T (H n))
    (hAi : A i = H p) (hBk : B k = H q)
    (hclock : q + i = k + p + 2)
    (hkf : k <= f) (hif : i <= f + 2) :
    ∃ t : ℕ, t <= f ∧ t = max k (i - 2) ∧ A (t + 2) = B t := by
  by_cases hqp : p <= q
  · refine ⟨k, hkf, ?_, ?_⟩
    · have hi : i <= k + 2 := by omega
      omega
    · have hd : k + 2 = i + (q - p) := by omega
      have hq : q = p + (q - p) := by omega
      calc A (k + 2) = A (i + (q - p)) := by rw [hd]
        _ = T^[q - p] (A i) := iterate_shift hA i (q - p)
        _ = T^[q - p] (H p) := by rw [hAi]
        _ = H (p + (q - p)) := (iterate_shift hH p (q - p)).symm
        _ = H q := by rw [← hq]
        _ = B k := hBk.symm
  · push_neg at hqp
    refine ⟨i - 2, by omega, ?_, ?_⟩
    · have hk : k < i - 2 := by omega
      omega
    · have hi2 : i - 2 + 2 = i := by omega
      have hd : i - 2 = k + (p - q) := by omega
      have hp : p = q + (p - q) := by omega
      calc A (i - 2 + 2) = A i := by rw [hi2]
        _ = H p := hAi
        _ = H (q + (p - q)) := by rw [← hp]
        _ = T^[p - q] (H q) := iterate_shift hH q (p - q)
        _ = T^[p - q] (B k) := by rw [← hBk]
        _ = B (k + (p - q)) := (iterate_shift hB k (p - q)).symm
        _ = B (i - 2) := by rw [← hd]

/-- Converse: a direct hit is a helper (take H = A orbit). -/
theorem direct_hit_is_helper {X : Type*} {A B : ℕ -> X} {t : ℕ}
    (hhit : A (t + 2) = B t) :
    ∃ H : ℕ -> X, ∃ i k p q : ℕ,
      A i = H p ∧ B k = H q ∧ q + i = k + p + 2 := by
  exact ⟨A, t + 2, t, t + 2, t + 2, rfl, hhit.symm, by omega⟩

/-- Combined form: slope equality + contacts + clock bounds
give the direct hit. -/
theorem helper_rigidity_of_slope {X : Type*} {T : X -> X}
    {A B H : ℕ -> X} {i k p q f ai ak ap aq : ℕ}
    (hA : ∀ n, A (n + 1) = T (A n))
    (hB : ∀ n, B (n + 1) = T (B n))
    (hH : ∀ n, H (n + 1) = T (H n))
    (hAi : A i = H p) (hBk : B k = H q)
    (hslope : 2 ^ (k + 2 + p) * 3 ^ (ai + aq)
      = 2 ^ (q + i) * 3 ^ (ak + 1 + ap))
    (hkf : k <= f) (hif : i <= f + 2) :
    ∃ t : ℕ, t <= f ∧ t = max k (i - 2) ∧ A (t + 2) = B t :=
  helper_rigidity hA hB hH hAi hBk (clock_of_slope hslope).1 hkf hif

end HelperRigidity
