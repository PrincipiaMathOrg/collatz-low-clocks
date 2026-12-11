import Mathlib
import Collatz.Community.Ledger.TriplingGatesKernel

/-!
# The kernel alphabet has three exact inverse pairs (think-a4876e637bfb)

`CollatzConjecture.TriplingGatesKernel.stepForm` has six letters, written `D H O I G R` for the
op codes `0 1 2 3 4 5`.  They form three pairs of exact mutual inverses on forms:

* `D` is total and leaves both coordinates even, so `H` always applies and undoes it;
* the image of `O` automatically satisfies the guard of `I`, which undoes it;
* the image of `G` automatically satisfies both guards of `R`, and `R` tests affordability at the
  very form `G` started from, so `R` undoes `G` whenever `G` fired.

Consequently the checker accepts words of every even length whose endpoint is its own base
(`exists_identity_word`, `gPlain_dhPow`).  `no_expansion_constant` turns that into the decision
asked for by the thinking part: on such a word the `start` premise of
`ExpInverseLowerBound.no_affordable_endpoint` (with `Z = B`) and its `big` premise are
contradictory for every `lam`, so no expansion constant discharges the shadow-dynamics premises
for this alphabet.  Findings note of the part has the full per-letter table.
-/


namespace CollatzConjecture.TriplingGatesKernelInvolutions

open CollatzConjecture.TriplingGatesKernel

/-- `D` then `H` is the identity on every form, for every affordability test.
`D` has no guard and leaves both coordinates even, so `H` always applies. -/
theorem follow_DH (afford : Form → Bool) (x : Form) :
    follow afford x [0, 1] = some x := by
  obtain ⟨a, s⟩ := x
  have h1 : 2 * a % 2 = 0 := by omega
  have h2 : 2 * s % 2 = 0 := by omega
  have h3 : 2 * a / 2 = a := by omega
  have h4 : 2 * s / 2 = s := by omega
  simp [follow, stepForm, h1, h2, h3, h4]

/-- `O` then `I` is the identity on every form `O` accepts.  The guard of `I` is automatic
after `O`: `2 * ((3a+1)/2) = 3a+1 ≡ 1 [MOD 3]` forces `(3a+1)/2 ≡ 2 [MOD 3]`. -/
theorem follow_OI (afford : Form → Bool) (x : Form)
    (ha : x.1 % 2 = 1) (hs : x.2 % 2 = 0) :
    follow afford x [2, 3] = some x := by
  obtain ⟨a, s⟩ := x
  simp only at ha hs
  obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
  have c1 : (2 * m + 1) % 2 = 1 := by omega
  have c2 : 2 * t % 2 = 0 := by omega
  have e1 : (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 := by omega
  have e2 : 3 * (2 * t) / 2 = 3 * t := by omega
  have g1 : (3 * m + 2) % 3 = 2 := by omega
  have g2 : 3 * t % 3 = 0 := by omega
  have e3 : (2 * (3 * m + 2) - 1) / 3 = 2 * m + 1 := by omega
  have e4 : 2 * (3 * t) / 3 = 2 * t := by omega
  simp [follow, stepForm, c1, c2, e1, e2, g1, g2, e3, e4]

/-- `G` then `R` is the identity on every form `G` accepts.  Both guards of `R` and its
affordability test are automatic after `G`, because `R` tests affordability at the form `G`
started from. -/
theorem follow_GR (afford : Form → Bool) (x : Form)
    (ha : x.1 % 9 = 1) (hs : x.2 % 9 = 0) (haf : afford x = true) :
    follow afford x [4, 5] = some x := by
  obtain ⟨a, s⟩ := x
  simp only at ha hs haf
  obtain ⟨k, rfl⟩ : ∃ k, a = 9 * k + 1 := ⟨a / 9, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, s = 9 * u := ⟨s / 9, by omega⟩
  have c1 : (9 * k + 1) % 9 = 1 := by omega
  have c2 : 9 * u % 9 = 0 := by omega
  have e1 : 9 * (9 * k + 1) - 1 = 81 * k + 8 := by omega
  have e2 : 9 * (9 * u) = 81 * u := by omega
  have g1 : (81 * k + 8) % 81 = 8 := by omega
  have g2 : 81 * u % 81 = 0 := by omega
  have e3 : (81 * k + 8 + 1) / 9 = 9 * k + 1 := by omega
  have e4 : 81 * u / 9 = 9 * u := by omega
  simp [follow, stepForm, c1, c2, e1, e2, g1, g2, e3, e4, haf]

/-- Prefixing any word with `D H` changes nothing the checker sees. -/
theorem follow_DH_append (afford : Form → Bool) (x : Form) (w : List Nat) :
    follow afford x (0 :: 1 :: w) = follow afford x w := by
  obtain ⟨a, s⟩ := x
  have h1 : 2 * a % 2 = 0 := by omega
  have h2 : 2 * s % 2 = 0 := by omega
  have h3 : 2 * a / 2 = a := by omega
  have h4 : 2 * s / 2 = s := by omega
  simp [follow, stepForm, h1, h2, h3, h4]

theorem gPlain_nil (bl : List (Nat × Nat)) (a s F den : Nat) :
    gPlain bl a s F den [] = finish (F * a) (F * s) den (some (a, s)) := rfl

/-- `gPlain` cannot see the difference: a word and the same word with `D H` in front are
accepted or rejected together. -/
theorem gPlain_DH_append (bl : List (Nat × Nat)) (a s F den : Nat) (w : List Nat) :
    gPlain bl a s F den (0 :: 1 :: w) = gPlain bl a s F den w := by
  unfold gPlain
  rw [follow_DH_append]

/-- The identity word of length `2 * n`: `(D H)^n`. -/
def dhPow : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: 1 :: dhPow n

theorem dhPow_length (n : Nat) : (dhPow n).length = 2 * n := by
  induction n with
  | zero => simp [dhPow]
  | succ k ih => simp [dhPow, ih]; omega

/-- For every `n`, every affordability test and every form, the kernel word `(D H)^n` has
length `2 * n` and returns exactly to its starting form. -/
theorem follow_dhPow (afford : Form → Bool) (x : Form) (n : Nat) :
    follow afford x (dhPow n) = some x := by
  induction n with
  | zero => simp [dhPow, follow]
  | succ k ih => rw [dhPow, follow_DH_append]; exact ih

/-- For every `n`, `gPlain` accepts `(D H)^n` exactly when it accepts the empty word. -/
theorem gPlain_dhPow (bl : List (Nat × Nat)) (a s F den : Nat) (n : Nat) :
    gPlain bl a s F den (dhPow n) = gPlain bl a s F den [] := by
  rw [gPlain_nil]
  unfold gPlain
  rw [follow_dhPow]

/-- There are accepted kernel words of every even length whose endpoint is the base, so the
endpoint value `Z` can equal the base value `B` after arbitrarily many letters. -/
theorem exists_identity_word (afford : Form → Bool) (x : Form) (n : Nat) :
    ∃ w : List Nat, w.length = 2 * n ∧ follow afford x w = some x :=
  ⟨dhPow n, dhPow_length n, follow_dhPow afford x n⟩

/-- The analytic consequence: on an identity word the endpoint is the base, so
`ExpInverseLowerBound.no_affordable_endpoint`'s `start` premise (`lam ^ n * B / 2 < Z + 1`
with `Z = B`) and its `big` premise (`288 * (J + c + 1) ≤ lam ^ (2 * n)`) are contradictory
for every `lam`, every base `B ≥ 1` and every `n`.  So no expansion constant `lam` discharges
the shadow-dynamics premises for the kernel alphabet. -/
theorem no_expansion_constant {lam B : ℝ} {n J c : ℕ}
    (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (start : lam ^ n * B / 2 < B + 1)
    (big : 288 * ((J + c + 1 : ℕ) : ℝ) ≤ lam ^ (2 * n)) :
    False := by
  have hBpos : (0 : ℝ) < B := by linarith
  have hn : 0 ≤ lam ^ n := pow_nonneg hlam n
  have h4 : lam ^ n < 4 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hsq : lam ^ (2 * n) = (lam ^ n) ^ 2 := by rw [pow_mul']
  have h16 : lam ^ (2 * n) < 16 := by rw [hsq]; nlinarith
  have hone : (1 : ℝ) ≤ ((J + c + 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ J + c + 1 := by omega
    exact_mod_cast this
  nlinarith

end CollatzConjecture.TriplingGatesKernelInvolutions

#print axioms CollatzConjecture.TriplingGatesKernelInvolutions.follow_DH
#print axioms CollatzConjecture.TriplingGatesKernelInvolutions.follow_OI
#print axioms CollatzConjecture.TriplingGatesKernelInvolutions.follow_GR
#print axioms CollatzConjecture.TriplingGatesKernelInvolutions.exists_identity_word
#print axioms CollatzConjecture.TriplingGatesKernelInvolutions.gPlain_dhPow
#print axioms CollatzConjecture.TriplingGatesKernelInvolutions.no_expansion_constant
