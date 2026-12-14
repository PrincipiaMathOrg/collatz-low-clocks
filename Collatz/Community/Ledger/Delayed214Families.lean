/- Delayed 214 families (n-b28ed17d59), standalone.

Scaled-integer form: a rational value `x / D` (D odd) is represented by its
numerator `x`, and one shortcut Collatz step is
`step D x = x / 2` if `x` is even, `(3 * x + D) / 2` if `x` is odd.
The two families have centers `alpha` and perturbation
`c = alpha + (A / D) * 2 ^ (E + 26)`, so the numerator of `c` is
`alpha_num + A * 2 ^ (E + 26)` and the numerator of `9 * c - 1` is
`(9 * alpha_num - D) + (9 * A) * 2 ^ (E + 26)`.
Here `E = 2 * f` is even.  Dividing the numerator conclusions by `D`
gives the normalized formulas of n-b28ed17d59; the `_value` corollaries
state those divisions explicitly.  No callback is discharged here:
connecting `P (9 * c - 1)` to the selective-214 duty is external. -/

namespace Delayed214

def step (D x : Int) : Int :=
  if x % 2 = 0 then x / 2 else (3 * x + D) / 2

def iterD (D : Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => iterD D n (step D x)

def oddCount (D : Int) : Nat → Int → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount D n (step D x)

def stepNat (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iterNat : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterNat n (stepNat x)

theorem pow_add_int (a : Int) : ∀ m n : Nat, a ^ (m + n) = a ^ m * a ^ n := by
  intro m
  induction m with
  | zero => intro n; simp
  | succ m ih =>
      intro n
      rw [show m + 1 + n = (m + n) + 1 from by omega, Int.pow_succ, ih,
        Int.pow_succ, Int.mul_assoc, Int.mul_comm (a ^ n) a, ← Int.mul_assoc]

/-- Parity perturbation lemma: the perturbation `d * 2 ^ n` never changes
any parity seen in the first `n` steps, and is multiplied by `3` exactly
at the odd steps of the center orbit. -/
theorem iterD_add_mul_pow_two (D : Int) :
    ∀ (n : Nat) (a d : Int),
      iterD D n (a + d * 2 ^ n) = iterD D n a + 3 ^ (oddCount D n a) * d := by
  intro n
  induction n with
  | zero =>
      intro a d
      simp [iterD, oddCount]
  | succ n ih =>
      intro a d
      have hpar : (a + d * 2 ^ (n + 1)) % 2 = a % 2 := by
        have h : d * 2 ^ (n + 1) = (d * 2 ^ n) * 2 := by
          rw [Int.pow_succ, Int.mul_assoc]
        rw [h]
        omega
      by_cases ha : a % 2 = 0
      · have hstep : step D (a + d * 2 ^ (n + 1)) = step D a + d * 2 ^ n := by
          unfold step
          rw [ite_eq_left (by rw [hpar]; exact ha), ite_eq_left ha]
          have h : d * 2 ^ (n + 1) = (d * 2 ^ n) * 2 := by
            rw [Int.pow_succ, Int.mul_assoc]
          rw [h]
          omega
        calc iterD D (n + 1) (a + d * 2 ^ (n + 1))
            = iterD D n (step D a + d * 2 ^ n) := by
              show iterD D n (step D (a + d * 2 ^ (n + 1))) = _
              rw [hstep]
          _ = iterD D n (step D a) + 3 ^ (oddCount D n (step D a)) * d :=
              ih (step D a) d
          _ = iterD D (n + 1) a + 3 ^ (oddCount D (n + 1) a) * d := by
              show iterD D n (step D a) + _ =
                iterD D n (step D a) +
                  3 ^ ((if a % 2 = 0 then 0 else 1) +
                    oddCount D n (step D a)) * d
              rw [ite_eq_left ha]
              simp
      · have hstep :
            step D (a + d * 2 ^ (n + 1)) = step D a + (3 * d) * 2 ^ n := by
          unfold step
          rw [ite_eq_right (by rw [hpar]; exact ha), ite_eq_right ha]
          have h : d * 2 ^ (n + 1) = (d * 2 ^ n) * 2 := by
            rw [Int.pow_succ, Int.mul_assoc]
          rw [h]
          have h2 : (3 * (a + (d * 2 ^ n) * 2) + D) =
              (3 * a + D) + ((3 * d) * 2 ^ n) * 2 := by
            rw [Int.mul_assoc 3 d (2 ^ n)]
            omega
          rw [h2]
          omega
        calc iterD D (n + 1) (a + d * 2 ^ (n + 1))
            = iterD D n (step D a + (3 * d) * 2 ^ n) := by
              show iterD D n (step D (a + d * 2 ^ (n + 1))) = _
              rw [hstep]
          _ = iterD D n (step D a) +
                3 ^ (oddCount D n (step D a)) * (3 * d) :=
              ih (step D a) (3 * d)
          _ = iterD D (n + 1) a + 3 ^ (oddCount D (n + 1) a) * d := by
              show iterD D n (step D a) + _ =
                iterD D n (step D a) +
                  3 ^ ((if a % 2 = 0 then 0 else 1) +
                    oddCount D n (step D a)) * d
              rw [ite_eq_right ha]
              rw [Nat.add_comm 1 (oddCount D n (step D a)), Int.pow_succ,
                Int.mul_assoc]

theorem iterD_add (D : Int) :
    ∀ (m n : Nat) (x : Int),
      iterD D (m + n) x = iterD D n (iterD D m x) := by
  intro m
  induction m with
  | zero => intro n x; simp [iterD]
  | succ m ih =>
      intro n x
      rw [show m + 1 + n = (m + n) + 1 from by omega]
      show iterD D (m + n) (step D x) = iterD D n (iterD D m (step D x))
      exact ih n (step D x)

theorem oddCount_add (D : Int) :
    ∀ (m n : Nat) (x : Int),
      oddCount D (m + n) x =
        oddCount D m x + oddCount D n (iterD D m x) := by
  intro m
  induction m with
  | zero => intro n x; simp [oddCount, iterD]
  | succ m ih =>
      intro n x
      rw [show m + 1 + n = (m + n) + 1 from by omega]
      show (if x % 2 = 0 then 0 else 1) + oddCount D (m + n) (step D x) =
        ((if x % 2 = 0 then 0 else 1) + oddCount D m (step D x)) +
          oddCount D n (iterD D m (step D x))
      rw [ih n (step D x)]
      omega

theorem step_self (D : Int) (hD : D % 2 = 1) : step D D = 2 * D := by
  unfold step
  rw [ite_eq_right (by omega)]
  omega

theorem step_two_mul (D : Int) : step D (2 * D) = D := by
  unfold step
  rw [ite_eq_left (by omega)]
  omega

theorem iterD_two_mul_self (D : Int) (hD : D % 2 = 1) :
    ∀ m : Nat, iterD D (2 * m) D = D := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m from by omega, iterD_add]
      have h2 : iterD D 2 D = D := by
        show step D (step D D) = D
        rw [step_self D hD, step_two_mul]
      rw [h2]
      exact ih

theorem oddCount_two_mul_self (D : Int) (hD : D % 2 = 1) :
    ∀ m : Nat, oddCount D (2 * m) D = m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m from by omega, oddCount_add]
      have h2 : iterD D 2 D = D := by
        show step D (step D D) = D
        rw [step_self D hD, step_two_mul]
      have ho : oddCount D 2 D = 1 := by
        show (if D % 2 = 0 then 0 else 1) +
            ((if step D D % 2 = 0 then 0 else 1) + 0) = 1
        rw [step_self D hD, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h2, ho, ih]
      omega

theorem step_zero (D : Int) : step D 0 = 0 := by
  unfold step
  rw [ite_eq_left (by decide +kernel)]
  decide +kernel

theorem iterD_zero (D : Int) : ∀ n : Nat, iterD D n 0 = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show iterD D n (step D 0) = 0
      rw [step_zero]
      exact ih

theorem oddCount_zero (D : Int) : ∀ n : Nat, oddCount D n 0 = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show (if (0 : Int) % 2 = 0 then 0 else 1) +
          oddCount D n (step D 0) = 0
      rw [step_zero, ih]
      rfl

theorem step_neg_self (D : Int) (hD : D % 2 = 1) : step D (-D) = -D := by
  unfold step
  rw [ite_eq_right (by omega)]
  omega

theorem iterD_neg_self (D : Int) (hD : D % 2 = 1) :
    ∀ n : Nat, iterD D n (-D) = -D := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show iterD D n (step D (-D)) = -D
      rw [step_neg_self D hD]
      exact ih

theorem oddCount_neg_self (D : Int) (hD : D % 2 = 1) :
    ∀ n : Nat, oddCount D n (-D) = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show (if (-D) % 2 = 0 then 0 else 1) +
          oddCount D n (step D (-D)) = n + 1
      rw [step_neg_self D hD, ih, ite_eq_right (by omega)]
      omega

/-- Center computations, exact kernel evaluation. -/
theorem fam1_center : iterD 531441 32 (-973270) = 531441 := by decide +kernel
theorem fam1_center_odd : oddCount 531441 32 (-973270) = 12 := by decide +kernel
theorem fam1_upper_center : iterD 531441 21 (-9290871) = -531441 := by decide +kernel
theorem fam1_upper_center_odd :
    oddCount 531441 21 (-9290871) = 11 := by decide +kernel
theorem fam2_center : iterD 14348907 34 (-30472594) = 14348907 := by decide +kernel
theorem fam2_center_odd : oddCount 14348907 34 (-30472594) = 15 := by decide +kernel
theorem fam2_upper_center : iterD 14348907 25 (-288602253) = 0 := by decide +kernel
theorem fam2_upper_center_odd :
    oddCount 14348907 25 (-288602253) = 13 := by decide +kernel

/-- Fam1, `c` arm, `E = 2 * f`, `f ≥ 3`: numerator at clock `E + 26`.
Normalized value `1 + 6791821 * 3 ^ (f - 3)`. -/
theorem fam1_c (f : Nat) (hf : 3 ≤ f) :
    iterD 531441 (2 * f + 26) (-973270 + 6791821 * 2 ^ (2 * f + 26)) =
      531441 + 3 ^ (f + 9) * 6791821 := by
  rw [iterD_add_mul_pow_two]
  have hcenter : iterD 531441 (2 * f + 26) (-973270) = 531441 := by
    rw [show 2 * f + 26 = 32 + 2 * (f - 3) from by omega, iterD_add,
      fam1_center]
    exact iterD_two_mul_self 531441 (by decide +kernel) (f - 3)
  have hodd : oddCount 531441 (2 * f + 26) (-973270) = f + 9 := by
    rw [show 2 * f + 26 = 32 + 2 * (f - 3) from by omega, oddCount_add,
      fam1_center, fam1_center_odd,
      oddCount_two_mul_self 531441 (by decide +kernel) (f - 3)]
    omega
  rw [hcenter, hodd]

/-- Fam1, `9 * c - 1` arm: numerator at clock `E + 26`, growing like
`3 ^ (2 * f + 18)`; no bounded receiver.  Normalized value
`-1 + 6791821 * 3 ^ (2 * f + 6)`. -/
theorem fam1_upper (f : Nat) :
    iterD 531441 (2 * f + 26)
        (-9290871 + (9 * 6791821) * 2 ^ (2 * f + 26)) =
      -531441 + 3 ^ (2 * f + 18) * 6791821 := by
  rw [iterD_add_mul_pow_two]
  have hcenter : iterD 531441 (2 * f + 26) (-9290871) = -531441 := by
    rw [show 2 * f + 26 = 21 + (2 * f + 5) from by omega, iterD_add,
      fam1_upper_center]
    exact iterD_neg_self 531441 (by decide +kernel) (2 * f + 5)
  have hodd : oddCount 531441 (2 * f + 26) (-9290871) = 2 * f + 16 := by
    rw [show 2 * f + 26 = 21 + (2 * f + 5) from by omega, oddCount_add,
      fam1_upper_center, fam1_upper_center_odd,
      oddCount_neg_self 531441 (by decide +kernel) (2 * f + 5)]
    omega
  rw [hcenter, hodd]
  have hpow : (3 : Int) ^ (2 * f + 18) = 3 ^ (2 * f + 16) * 9 := by
    rw [show 2 * f + 18 = (2 * f + 16) + 2 from by omega, pow_add_int,
      show (3 : Int) ^ 2 = 9 from by decide +kernel]
  rw [hpow, Int.mul_assoc]

/-- Fam2, `c` arm, `E = 2 * f`, `f ≥ 4`: numerator at clock `E + 26`.
Normalized value `1 + 94595305 * 3 ^ (f - 4)`. -/
theorem fam2_c (f : Nat) (hf : 4 ≤ f) :
    iterD 14348907 (2 * f + 26) (-30472594 + 94595305 * 2 ^ (2 * f + 26)) =
      14348907 + 3 ^ (f + 11) * 94595305 := by
  rw [iterD_add_mul_pow_two]
  have hcenter : iterD 14348907 (2 * f + 26) (-30472594) = 14348907 := by
    rw [show 2 * f + 26 = 34 + 2 * (f - 4) from by omega, iterD_add,
      fam2_center]
    exact iterD_two_mul_self 14348907 (by decide +kernel) (f - 4)
  have hodd : oddCount 14348907 (2 * f + 26) (-30472594) = f + 11 := by
    rw [show 2 * f + 26 = 34 + 2 * (f - 4) from by omega, oddCount_add,
      fam2_center, fam2_center_odd,
      oddCount_two_mul_self 14348907 (by decide +kernel) (f - 4)]
    omega
  rw [hcenter, hodd]

/-- Fam2, `9 * c - 1` arm: numerator at clock `E + 26` is the constant
`14348907 * 94595305`, i.e. normalized value `94595305`, independent
of `E`. -/
theorem fam2_upper (f : Nat) :
    iterD 14348907 (2 * f + 26)
        (-288602253 + (9 * 94595305) * 2 ^ (2 * f + 26)) =
      14348907 * 94595305 := by
  rw [iterD_add_mul_pow_two]
  have hcenter : iterD 14348907 (2 * f + 26) (-288602253) = 0 := by
    rw [show 2 * f + 26 = 25 + (2 * f + 1) from by omega, iterD_add,
      fam2_upper_center]
    exact iterD_zero 14348907 (2 * f + 1)
  have hodd : oddCount 14348907 (2 * f + 26) (-288602253) = 13 := by
    rw [show 2 * f + 26 = 25 + (2 * f + 1) from by omega, oddCount_add,
      fam2_upper_center, fam2_upper_center_odd, oddCount_zero]
  rw [hcenter, hodd]
  decide +kernel

/-- Normalized-value corollaries (numerator divided by `D`). -/
theorem fam1_c_value (f : Nat) (hf : 3 ≤ f) :
    iterD 531441 (2 * f + 26) (-973270 + 6791821 * 2 ^ (2 * f + 26)) /
        531441 =
      1 + 3 ^ (f - 3) * 6791821 := by
  rw [fam1_c f hf]
  have hpow : (3 : Int) ^ (f + 9) = 531441 * 3 ^ (f - 3) := by
    rw [show f + 9 = 12 + (f - 3) from by omega, pow_add_int,
      show (3 : Int) ^ 12 = 531441 from by decide +kernel]
  rw [hpow]
  have h : (531441 : Int) + 531441 * 3 ^ (f - 3) * 6791821 =
      531441 * (1 + 3 ^ (f - 3) * 6791821) := by
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
  rw [h]
  exact Int.mul_ediv_cancel_left _ (by decide +kernel)

theorem fam1_upper_value (f : Nat) :
    iterD 531441 (2 * f + 26)
          (-9290871 + (9 * 6791821) * 2 ^ (2 * f + 26)) / 531441 =
        -1 + 3 ^ (2 * f + 6) * 6791821 := by
  rw [fam1_upper f]
  have hpow : (3 : Int) ^ (2 * f + 18) = 531441 * 3 ^ (2 * f + 6) := by
    rw [show 2 * f + 18 = 12 + (2 * f + 6) from by omega, pow_add_int,
      show (3 : Int) ^ 12 = 531441 from by decide +kernel]
  rw [hpow]
  have h : (-531441 : Int) + 531441 * 3 ^ (2 * f + 6) * 6791821 =
      531441 * (-1 + 3 ^ (2 * f + 6) * 6791821) := by
    rw [Int.mul_add, ← Int.mul_assoc]
    omega
  rw [h]
  exact Int.mul_ediv_cancel_left _ (by decide +kernel)

theorem fam2_c_value (f : Nat) (hf : 4 ≤ f) :
    iterD 14348907 (2 * f + 26) (-30472594 + 94595305 * 2 ^ (2 * f + 26)) /
        14348907 =
      1 + 3 ^ (f - 4) * 94595305 := by
  rw [fam2_c f hf]
  have hpow : (3 : Int) ^ (f + 11) = 14348907 * 3 ^ (f - 4) := by
    rw [show f + 11 = 15 + (f - 4) from by omega, pow_add_int,
      show (3 : Int) ^ 15 = 14348907 from by decide +kernel]
  rw [hpow]
  have h : (14348907 : Int) + 14348907 * 3 ^ (f - 4) * 94595305 =
      14348907 * (1 + 3 ^ (f - 4) * 94595305) := by
    calc (14348907 : Int) + 14348907 * 3 ^ (f - 4) * 94595305
        = 14348907 * 1 + 14348907 * (3 ^ (f - 4) * 94595305) := by
          rw [Int.mul_one, ← Int.mul_assoc]
      _ = 14348907 * (1 + 3 ^ (f - 4) * 94595305) :=
          (Int.mul_add 14348907 1 (3 ^ (f - 4) * 94595305)).symm
  rw [h]
  exact Int.mul_ediv_cancel_left _ (by decide +kernel)

theorem fam2_upper_value (f : Nat) :
    iterD 14348907 (2 * f + 26)
          (-288602253 + (9 * 94595305) * 2 ^ (2 * f + 26)) / 14348907 =
        94595305 := by
  rw [fam2_upper f]
  exact Int.mul_ediv_cancel_left _ (by decide +kernel)

/-- The fam2 terminal constant reaches `1` in 163 shortcut steps. -/
theorem terminal_orbit : iterNat 163 94595305 = 1 := by decide +kernel

theorem step_mul_nat (D : Int) (hD : D % 2 = 1) (x : Nat) :
    step D (D * (x : Int)) = D * (stepNat x : Int) := by
  by_cases hx : x % 2 = 0
  · obtain ⟨y, rfl⟩ : ∃ y : Nat, x = 2 * y := ⟨x / 2, by omega⟩
    have h1 : stepNat (2 * y) = y := by
      unfold stepNat
      rw [ite_eq_left (by omega)]
      omega
    rw [h1]
    unfold step
    rw [ite_eq_left (by
      have h : D * ((2 * y : Nat) : Int) = (D * (y : Int)) * 2 := by
        have hcast : ((2 * y : Nat) : Int) = 2 * (y : Int) := by omega
        rw [hcast, Int.mul_left_comm, Int.mul_comm]
      rw [h]
      omega)]
    have h : D * ((2 * y : Nat) : Int) = (D * (y : Int)) * 2 := by
      have hcast : ((2 * y : Nat) : Int) = 2 * (y : Int) := by omega
      rw [hcast, Int.mul_left_comm, Int.mul_comm]
    rw [h]
    exact Int.mul_ediv_cancel _ (by decide +kernel)
  · obtain ⟨y, rfl⟩ : ∃ y : Nat, x = 2 * y + 1 := ⟨x / 2, by omega⟩
    have h1 : stepNat (2 * y + 1) = 3 * y + 2 := by
      unfold stepNat
      rw [ite_eq_right (by omega)]
      omega
    rw [h1]
    unfold step
    rw [ite_eq_right (by
      have hpar : (D * ((2 * y + 1 : Nat) : Int)) % 2 = 1 := by
        have h : D * ((2 * y + 1 : Nat) : Int) =
            D + (D * (y : Int)) * 2 := by
          have hcast : ((2 * y + 1 : Nat) : Int) = 2 * (y : Int) + 1 := by
            omega
          rw [hcast, Int.mul_add, Int.mul_one, Int.mul_left_comm,
            Int.mul_comm, Int.add_comm]
        omega
      omega)]
    have h : 3 * (D * ((2 * y + 1 : Nat) : Int)) + D =
        (D * ((3 * y + 2 : Nat) : Int)) * 2 := by
      have hcast1 : ((2 * y + 1 : Nat) : Int) = 2 * (y : Int) + 1 := by omega
      have hcast2 : ((3 * y + 2 : Nat) : Int) = 3 * (y : Int) + 2 := by omega
      rw [hcast1, hcast2]
      have h1 : D * (2 * (y : Int) + 1) = D + (D * (y : Int)) * 2 := by
        rw [Int.mul_add, Int.mul_one, Int.mul_left_comm, Int.mul_comm, Int.add_comm]
      have h2 : D * (3 * (y : Int) + 2) = 3 * (D * (y : Int)) + 2 * D := by
        rw [Int.mul_add, Int.mul_left_comm]
        congr 1
        rw [Int.mul_comm]
      rw [h1, h2]
      omega
    rw [h]
    exact Int.mul_ediv_cancel _ (by decide +kernel)

theorem iterD_mul_nat (D : Int) (hD : D % 2 = 1) :
    ∀ (n : Nat) (x : Nat), iterD D n (D * (x : Int)) = D * (iterNat n x : Int) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      show iterD D n (step D (D * (x : Int))) =
        D * (iterNat n (stepNat x) : Int)
      rw [step_mul_nat D hD x]
      exact ih (stepNat x)

/-- Fam2 exit: after `E + 26 + 163` steps the `9 * c - 1` numerator is
`D` itself, i.e. normalized value `1`, for every even `E = 2 * f`. -/
theorem fam2_exit (f : Nat) :
    iterD 14348907 ((2 * f + 26) + 163)
        (-288602253 + (9 * 94595305) * 2 ^ (2 * f + 26)) =
      14348907 := by
  rw [iterD_add, fam2_upper f]
  have h : (14348907 : Int) * 94595305 =
      14348907 * ((94595305 : Nat) : Int) := by rfl
  rw [h, iterD_mul_nat 14348907 (by decide +kernel) 163 94595305, terminal_orbit,
    Int.ofNat_one, Int.mul_one]

end Delayed214

#print axioms Delayed214.fam1_c
#print axioms Delayed214.fam1_upper
#print axioms Delayed214.fam2_c
#print axioms Delayed214.fam2_upper
#print axioms Delayed214.fam2_exit
