import Mathlib

/-! Online-steering potential lemma (delegate lean-b41c43f7519a;
source n-e141cb0c12 sec. 2).

Pair-walk state `(k, par)` with `parEven : Bool` (`true` = even
parity, `false` = odd parity) and branch choice `p : Bool`.
`trip` is `1` exactly on tripling steps: even parity with `p`;
odd parity with `k > 2` and `p` (outward); odd parity with
`k < 2` and `not p` (outward); odd parity at `k = 2` (either
branch).  `knext` is `k` at even parity and `k + 1` / `k - 1`
for `p` / `not p` at odd parity (so `3` / `1` from `k = 2`).

Potential `Phi k parEven = -|k - 2| / 3 - (1/3 if parEven)`.
Adversary step: choosing the next parity odd always gives
`trip + Phi (knext) odd - Phi k parEven >= 1/3`.
Telescoping corollary: any finite choice sequence with odd
parity after the first step, starting at `(2, odd)`, has
total trips `>= s / 3`.  This is the deterministic core of
the online macro-steering obstruction `Gamma >= 2.120085`;
the cover-tree / slope argument is not formalized here. -/

namespace CollatzConjecture.OnlineSteeringPotential

/-- Tripling indicator of one pair-walk step, as a rational. -/
def trip (k : ℤ) (parEven p : Bool) : ℚ :=
  if parEven then (if p then 1 else 0)
  else if 2 < k then (if p then 1 else 0)
  else if k < 2 then (if p then 0 else 1)
  else 1

/-- Next `k` after one pair-walk step. -/
def knext (k : ℤ) (parEven p : Bool) : ℤ :=
  if parEven then k else if p then k + 1 else k - 1

/-- Online-steering potential. -/
def Phi (k : ℤ) (parEven : Bool) : ℚ :=
  -((|k - 2| : ℤ) : ℚ) / 3 - (if parEven then 1 / 3 else 0)

theorem knext_even (k : ℤ) (p : Bool) : knext k true p = k := rfl

theorem knext_odd_true (k : ℤ) : knext k false true = k + 1 := rfl

theorem knext_odd_false (k : ℤ) : knext k false false = k - 1 := rfl

theorem knext_two_odd_true : knext 2 false true = 3 := rfl

theorem knext_two_odd_false : knext 2 false false = 1 := rfl

theorem phi_two_odd : Phi 2 false = 0 := by
  norm_num [Phi]

theorem phi_le_zero (k : ℤ) (parEven : Bool) : Phi k parEven ≤ 0 := by
  have h : (0 : ℚ) ≤ ((|k - 2| : ℤ) : ℚ) := by exact_mod_cast abs_nonneg _
  cases parEven
  · show -((|k - 2| : ℤ) : ℚ) / 3 - 0 ≤ 0
    linarith
  · show -((|k - 2| : ℤ) : ℚ) / 3 - 1 / 3 ≤ 0
    linarith

/-- Adversary step bound: with next parity chosen odd, every
step gains at least `1 / 3` of trip plus potential. -/
theorem step_ge (k : ℤ) (parEven p : Bool) :
    1 / 3 ≤ trip k parEven p + Phi (knext k parEven p) false
      - Phi k parEven := by
  cases parEven with
  | true =>
    cases p
    · show (1 / 3 : ℚ) ≤ 0 + (-((|k - 2| : ℤ) : ℚ) / 3 - 0)
        - (-((|k - 2| : ℤ) : ℚ) / 3 - 1 / 3)
      linarith
    · show (1 / 3 : ℚ) ≤ 1 + (-((|k - 2| : ℤ) : ℚ) / 3 - 0)
        - (-((|k - 2| : ℤ) : ℚ) / 3 - 1 / 3)
      linarith
  | false =>
    cases p with
    | true =>
      by_cases hk : k < 2
      · have htrip : trip k false true = 0 := by
          simp [trip, hk, not_lt.mpr (le_of_lt hk)]
        have h1 : |k + 1 - 2| = -(k - 1) := by
          rw [abs_of_nonpos (by omega)]; ring
        have h2 : |k - 2| = -(k - 2) := abs_of_nonpos (by omega)
        rw [htrip, knext_odd_true]
        show (1 / 3 : ℚ) ≤ 0 + (-((|k + 1 - 2| : ℤ) : ℚ) / 3 - 0)
          - (-((|k - 2| : ℤ) : ℚ) / 3 - 0)
        rw [h1, h2]
        push_cast
        linarith
      · have htri : |k + 1 - 2| ≤ |k - 2| + 1 := by
          have h : k + 1 - 2 = (k - 2) + 1 := by ring
          rw [h]
          exact le_trans (abs_add_le _ _) (by simp)
        have htri' : ((|k + 1 - 2| : ℤ) : ℚ) ≤ ((|k - 2| : ℤ) : ℚ) + 1 := by
          exact_mod_cast htri
        by_cases hk2 : 2 < k
        · have htrip : trip k false true = 1 := by simp [trip, hk2]
          rw [htrip, knext_odd_true]
          show (1 / 3 : ℚ) ≤ 1 + (-((|k + 1 - 2| : ℤ) : ℚ) / 3 - 0)
            - (-((|k - 2| : ℤ) : ℚ) / 3 - 0)
          push_cast at htri' ⊢
          linarith
        · have hk2' : k = 2 := by omega
          subst hk2'
          norm_num [trip, knext, Phi]
    | false =>
      by_cases hk : 2 < k
      · have htrip : trip k false false = 0 := by simp [trip, hk]
        have h1 : |k - 1 - 2| = k - 3 := by
          rw [abs_of_nonneg (by omega)]; ring
        have h2 : |k - 2| = k - 2 := abs_of_nonneg (by omega)
        rw [htrip, knext_odd_false]
        show (1 / 3 : ℚ) ≤ 0 + (-((|k - 1 - 2| : ℤ) : ℚ) / 3 - 0)
          - (-((|k - 2| : ℤ) : ℚ) / 3 - 0)
        rw [h1, h2]
        push_cast
        linarith
      · have htri : |k - 1 - 2| ≤ |k - 2| + 1 := by
          have h : k - 1 - 2 = (k - 2) + (-1) := by ring
          rw [h]
          exact le_trans (abs_add_le _ _) (by simp)
        have htri' : ((|k - 1 - 2| : ℤ) : ℚ) ≤ ((|k - 2| : ℤ) : ℚ) + 1 := by
          exact_mod_cast htri
        by_cases hk2 : k < 2
        · have htrip : trip k false false = 1 := by simp [trip, hk, hk2]
          rw [htrip, knext_odd_false]
          show (1 / 3 : ℚ) ≤ 1 + (-((|k - 1 - 2| : ℤ) : ℚ) / 3 - 0)
            - (-((|k - 2| : ℤ) : ℚ) / 3 - 0)
          push_cast at htri' ⊢
          linarith
        · have hk2' : k = 2 := by omega
          subst hk2'
          norm_num [trip, knext, Phi]

/-- Existential form: some next parity (in fact odd) attains
the adversary step bound. -/
theorem exists_step_ge (k : ℤ) (parEven p : Bool) :
    ∃ par' : Bool, 1 / 3 ≤ trip k parEven p
      + Phi (knext k parEven p) par' - Phi k parEven :=
  ⟨false, step_ge k parEven p⟩

/-- Telescoping form over a finite choice sequence whose
parity is odd after the first step. -/
theorem sum_trip_ge (k : ℕ → ℤ) (parEven p : ℕ → Bool)
    (hk : ∀ i, k (i + 1) = knext (k i) (parEven i) (p i))
    (hpar : ∀ i, parEven (i + 1) = false) (s : ℕ) :
    (s : ℚ) / 3 ≤ (∑ i ∈ Finset.range s, trip (k i) (parEven i) (p i))
      + Phi (k s) (parEven s) - Phi (k 0) (parEven 0) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hstep := step_ge (k s) (parEven s) (p s)
    rw [← hk s, ← hpar s] at hstep
    push_cast
    linarith

/-- Corollary from `(2, odd)`: total trips over `s` steps is
at least `s / 3`, since the final potential is nonpositive. -/
theorem sum_trip_ge_of_two_odd (k : ℕ → ℤ) (parEven p : ℕ → Bool)
    (hk : ∀ i, k (i + 1) = knext (k i) (parEven i) (p i))
    (hpar : ∀ i, parEven (i + 1) = false)
    (hk0 : k 0 = 2) (hpar0 : parEven 0 = false) (s : ℕ) :
    (s : ℚ) / 3 ≤ ∑ i ∈ Finset.range s, trip (k i) (parEven i) (p i) := by
  have h := sum_trip_ge k parEven p hk hpar s
  rw [hk0, hpar0, phi_two_odd] at h
  have hphi := phi_le_zero (k s) (parEven s)
  linarith

#print axioms step_ge
#print axioms exists_step_ge
#print axioms sum_trip_ge
#print axioms sum_trip_ge_of_two_odd
#print axioms phi_le_zero

end CollatzConjecture.OnlineSteeringPotential
