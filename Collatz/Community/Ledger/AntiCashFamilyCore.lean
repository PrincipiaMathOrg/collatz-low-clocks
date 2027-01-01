import Collatz.Community.Ledger.AntiCashResidueCore

/- Residue class density and anti-cash example,
   second slice (lean-fde10c1df16a).
   Critic steer disclosed: pointwise general-depth
   family and exact one-per-block count only; no
   density-to-every-member claim. Deep residue
   transfer and StepOnS remain explicit unproved
   inputs; remainder released. -/

namespace AntiCashFamilyCore

open AntiCashResidueCore

/-- General anti-cash family: every member of the
    class `-1 mod 2^n`, written `(m+1) * 2^n - 1`,
    stays odd for the first `n` shortcut steps and
    `T^[k] ((m+1) * 2^n - 1)
       = 3^k * (m+1) * 2^(n-k) - 1` for `k ≤ n`. -/
theorem iterate_family (n m : Nat) :
    ∀ k : Nat, k ≤ n →
      T^[k] ((m + 1) * 2 ^ n - 1)
        = 3 ^ k * (m + 1) * 2 ^ (n - k) - 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [T]
  | succ k ih =>
    intro hk
    have hkn : k ≤ n := by omega
    have h := ih hkn
    rw [Function.iterate_succ_apply', h]
    have hklt : k < n := by omega
    set a : Nat := 3 ^ k * (m + 1) * 2 ^ (n - k - 1) with ha
    have hapos : 1 ≤ a := by
      rw [ha]
      apply Nat.one_le_iff_ne_zero.mpr
      positivity
    have hsplit : 3 ^ k * (m + 1) * 2 ^ (n - k) = 2 * a := by
      have h4 : n - k = (n - k - 1) + 1 := by omega
      rw [h4, pow_succ, ha]
      ring
    have hodd :
        (3 ^ k * (m + 1) * 2 ^ (n - k) - 1) % 2 = 1 := by
      rw [hsplit]; omega
    unfold T
    rw [if_pos hodd]
    have h3 : n - (k + 1) = n - k - 1 := by omega
    rw [h3]
    have hnext : 3 ^ (k + 1) * (m + 1) * 2 ^ (n - k - 1)
        = 3 * a := by
      rw [pow_succ, ha]; ring
    rw [hnext, hsplit]
    omega

/-- Endpoint of the family at depth `n`. -/
theorem endpoint (n m : Nat) :
    T^[n] ((m + 1) * 2 ^ n - 1)
      = 3 ^ n * (m + 1) - 1 := by
  have h := iterate_family n m n (le_refl n)
  simpa using h

/-- No descent within the window for any member
    of the class, at any depth `n ≥ k ≥ 1`. -/
theorem no_descent {n m k : Nat} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    (m + 1) * 2 ^ n - 1
      < T^[k] ((m + 1) * 2 ^ n - 1) := by
  rw [iterate_family n m k hkn]
  have h32 : 2 ^ k < 3 ^ k :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hsplit : (2 : Nat) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add]
    congr 1
    omega
  set X : Nat := (m + 1) * 2 ^ (n - k) with hX
  have hpos : 0 < X := by rw [hX]; positivity
  have hmul : 2 ^ k * X < 3 ^ k * X :=
    (Nat.mul_lt_mul_right hpos).mpr h32
  have e1 : (m + 1) * 2 ^ n = 2 ^ k * X := by
    rw [hX, hsplit]; ring
  have e2 : 3 ^ k * (m + 1) * 2 ^ (n - k)
      = 3 ^ k * X := by rw [hX]; ring
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hmul
  obtain ⟨A', hA'⟩ := Nat.exists_eq_add_of_lt
    (show 0 < 2 ^ k * X by positivity)
  rw [e1, e2, hd, hA']
  omega

/-- Exact count: precisely one residue in each
    complete block `range (2^n)` lies in the
    class `-1 mod 2^n` (for `n ≥ 1`), namely
    `2^n - 1`. This is a count, not a density
    transfer to every member of a sparse set. -/
theorem class_count {n : Nat} (hn : 1 ≤ n) :
    ((Finset.range (2 ^ n)).filter
      (fun x => x % 2 ^ n = 2 ^ n - 1)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨2 ^ n - 1, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hmod⟩
    have hpos : 0 < 2 ^ n := by positivity
    rw [Nat.mod_eq_of_lt hx] at hmod
    exact hmod
  · intro hx
    subst hx
    have hpos : 1 < 2 ^ n := by
      calc (1 : Nat) = 2 ^ 0 := by norm_num
        _ < 2 ^ n :=
          Nat.pow_lt_pow_right (by norm_num) hn
    constructor
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)]

/-- The count as an exact rational share of one
    complete block: `1 / 2^n`. -/
theorem class_share {n : Nat} (hn : 1 ≤ n) :
    (((Finset.range (2 ^ n)).filter
      (fun x => x % 2 ^ n = 2 ^ n - 1)).card : Rat)
      / (2 ^ n : Rat) = 1 / (2 ^ n : Rat) := by
  rw [class_count hn]
  norm_num

/-- Halving cash: a multiple of `2^n` sheds one
    factor of two per shortcut step for `n`
    steps, whatever the cofactor. -/
theorem halving (n y : Nat) :
    ∀ k : Nat, k ≤ n →
      T^[k] (2 ^ n * y) = 2 ^ (n - k) * y := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hkn : k ≤ n := by omega
    have h := ih hkn
    rw [Function.iterate_succ_apply', h]
    have hklt : k < n := by omega
    have hsplit : 2 ^ (n - k) * y
        = 2 * (2 ^ (n - k - 1) * y) := by
      have h4 : n - k = (n - k - 1) + 1 := by omega
      have hpow : (2 : Nat) ^ (n - k)
          = 2 * 2 ^ (n - k - 1) := by
        nth_rewrite 1 [h4]
        rw [pow_succ']
      rw [hpow]
      ring
    have heven : (2 ^ (n - k) * y) % 2 ≠ 1 := by
      rw [hsplit]; omega
    unfold T
    rw [if_neg heven, hsplit]
    have h3 : n - (k + 1) = n - k - 1 := by omega
    rw [h3]
    omega

/-- Depth-18 halving endpoint: `T^[18] (2^18 * y)
    = y` for every cofactor `y`. -/
theorem halving18 (y : Nat) :
    T^[18] (2 ^ 18 * y) = y := by
  have h := halving 18 y 18 (le_refl 18)
  simpa using h

/-- Assembly with transfer/StepOnS inputs
    explicit. -/
theorem package (n m : Nat)
    (transfer stepOnS : Prop)
    (ht : transfer) (hs : stepOnS) :
    transfer ∧ stepOnS ∧
      T^[n] ((m + 1) * 2 ^ n - 1)
        = 3 ^ n * (m + 1) - 1 :=
  ⟨ht, hs, endpoint n m⟩

end AntiCashFamilyCore
