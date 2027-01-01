import Collatz.Community.Ledger.AntiCashFamilyCore

/- Residue class density and anti-cash
   example, third slice (lean-fde10c1df16a).
   Critic steer disclosed: pointwise exact
   statements only; no density statement and
   no density-to-every-member claim. The
   anti-cash class `-1 mod 2^n` is exactly
   the family `(m+1) * 2^n - 1`; inside the
   window the orbit strictly increases at
   every step; and the endpoint parity is
   governed by the parity of `m`, with the
   first halving step after the window exact
   when `m` is even. Deep residue transfer
   and StepOnS remain explicit unproved
   inputs; remainder released. -/

namespace AntiCashWindowCore

open AntiCashResidueCore AntiCashFamilyCore

/-- The anti-cash class is exactly the
    family: `x % 2^n = 2^n - 1` iff
    `x = (m + 1) * 2^n - 1` for some `m`. -/
theorem class_iff {n x : Nat} (hn : 1 ≤ n) :
    x % 2 ^ n = 2 ^ n - 1 ↔
      ∃ m : Nat, x = (m + 1) * 2 ^ n - 1 := by
  have hpos : 0 < 2 ^ n := by positivity
  constructor
  · intro h
    refine ⟨x / 2 ^ n, ?_⟩
    have hdm := Nat.div_add_mod x (2 ^ n)
    rw [h] at hdm
    have h2 : (x / 2 ^ n + 1) * 2 ^ n
        = 2 ^ n * (x / 2 ^ n) + 2 ^ n := by ring
    omega
  · rintro ⟨m, rfl⟩
    have h2 : (m + 1) * 2 ^ n - 1
        = m * 2 ^ n + (2 ^ n - 1) := by
      have : 1 ≤ (m + 1) * 2 ^ n := by
        apply Nat.one_le_iff_ne_zero.mpr
        positivity
      have h3 : (m + 1) * 2 ^ n
          = m * 2 ^ n + 2 ^ n := by ring
      omega
    rw [h2, Nat.add_comm (m * 2 ^ n) (2 ^ n - 1),
      Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Strict increase at every step inside
    the window: for `k < n`, the `(k+1)`-st
    iterate exceeds the `k`-th. In
    particular no descent, return, or
    repeat occurs inside the window. -/
theorem window_strict {n m k : Nat}
    (hk : k < n) :
    T^[k] ((m + 1) * 2 ^ n - 1) <
      T^[k + 1] ((m + 1) * 2 ^ n - 1) := by
  rw [iterate_family n m k (by omega),
    iterate_family n m (k + 1) (by omega)]
  set X : Nat :=
    3 ^ k * (m + 1) * 2 ^ (n - k - 1) with hX
  have hXpos : 1 ≤ X := by
    rw [hX]
    apply Nat.one_le_iff_ne_zero.mpr
    positivity
  have e1 : 3 ^ k * (m + 1) * 2 ^ (n - k)
      = 2 * X := by
    have h4 : n - k = (n - k - 1) + 1 := by omega
    rw [h4, pow_succ, hX]
    ring
  have e2 : 3 ^ (k + 1) * (m + 1)
        * 2 ^ (n - (k + 1)) = 3 * X := by
    have h3 : n - (k + 1) = n - k - 1 := by omega
    rw [h3, pow_succ, hX]
    ring
  rw [e1, e2]
  omega

/-- No repeat inside the window: distinct
    iterates at depths `k < j ≤ n` are
    strictly ordered. -/
theorem window_lt_of_lt {n m k j : Nat}
    (hkj : k < j) (hjn : j ≤ n) :
    T^[k] ((m + 1) * 2 ^ n - 1) <
      T^[j] ((m + 1) * 2 ^ n - 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases hkj' : k < j
      · exact lt_trans (ih hkj' (by omega))
          (window_strict (by omega))
      · have : k = j := by omega
        subst this
        exact window_strict (by omega)

/-- Endpoint parity, even cofactor index:
    if `m` is even the endpoint
    `3^n * (m + 1) - 1` is even. -/
theorem endpoint_even {n m : Nat}
    (hm : m % 2 = 0) :
    (T^[n] ((m + 1) * 2 ^ n - 1)) % 2 = 0 := by
  rw [AntiCashFamilyCore.endpoint]
  have h3 : (3 ^ n) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have : (3 ^ n * (m + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, h3]
    omega
  omega

/-- Endpoint parity, odd cofactor index:
    if `m` is odd the endpoint is odd, so
    the odd run continues past the window. -/
theorem endpoint_odd {n m : Nat}
    (hm : m % 2 = 1) :
    (T^[n] ((m + 1) * 2 ^ n - 1)) % 2 = 1 := by
  rw [AntiCashFamilyCore.endpoint]
  have h3 : (3 ^ n) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hpos : 1 ≤ 3 ^ n * (m + 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    positivity
  have : (3 ^ n * (m + 1)) % 2 = 0 := by
    rw [Nat.mul_mod, h3]
    omega
  omega

/-- First halving after the window, even
    `m`: step `n + 1` is exactly the halving
    of the endpoint. -/
theorem first_halving {n m : Nat}
    (hm : m % 2 = 0) :
    T^[n + 1] ((m + 1) * 2 ^ n - 1)
      = (3 ^ n * (m + 1) - 1) / 2 := by
  rw [Function.iterate_succ_apply',
    AntiCashFamilyCore.endpoint]
  unfold T
  have hev : (3 ^ n * (m + 1) - 1) % 2 ≠ 1 := by
    have h := endpoint_even (n := n) (m := m) hm
    rw [AntiCashFamilyCore.endpoint] at h
    omega
  rw [if_neg hev]

/-- Package with transfer/StepOnS inputs
    explicit: class characterization,
    strict window increase, endpoint parity
    split. No density claim is made. -/
theorem package {n : Nat} (hn : 1 ≤ n)
    (transfer stepOnS : Prop)
    (ht : transfer) (hs : stepOnS) :
    transfer ∧ stepOnS ∧
      ∀ x : Nat, x % 2 ^ n = 2 ^ n - 1 ↔
        ∃ m : Nat, x = (m + 1) * 2 ^ n - 1 :=
  ⟨ht, hs, fun x => class_iff hn⟩

end AntiCashWindowCore
