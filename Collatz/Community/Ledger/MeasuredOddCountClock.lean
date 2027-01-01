/- Measured-odd-count F/D clock construction (part
   lean-3d2fddb69bce, triage classification n-0b16f3c3b0, source
   jackrichardson / ryansandford n-5181cf04bb).

   T is the shortcut Collatz step.  Contents:
   * affine bound: 2^H * iter H x = 3^(oddCount H x) * x + cst H x
     with cst H x < 2^H * 3^(oddCount H x);
   * reference odd-count bounds: the integer reference 3 and the
     rational reference 25/81 (numerator parity, fixed odd
     denominator 81) have oddCount h <= (h+1)/2 + 1 for h >= 7
     (the bound is in fact proved for all h), and an all-odd
     prefix has oddCount = h;
   * clock algebra: clock M a is the least i with
     M * 13 * 3^a < 2^i, F = max h (clock M a),
     D = max F (clock M (b + F - h)), with the threshold and
     minimality properties, and the base values at M = 2^2131,
     a = (h+1)/2 + 1, b = h: (h,F,D) = (10400,10400,18619) and
     (10401,10401,18620);
   * payment: if x <= 12*B, 2^H <= B, oddCount H x <= a and
     M * 13 * 3^a < 2^H then M * iter H x < B; applied at F and D.

   Explicit hypotheses, not proved here: that actual lifts satisfy
   x <= 12*B (the C1 = 12 arm bound), B >= 2^D (upper-half bit),
   and the forced-even suffixes giving oddCount F x <= a and
   oddCount D y <= b + F - h at actual buyers; M = 196609 *
   actualRate is a symbolic input.  This pays no buyer by itself,
   discharges neither callback, and does not prove Collatz. -/

namespace MeasuredOddCountClock

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + oddCount n (T x)

/-- Affine constant of the iterate. -/
def cst : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x =>
      if x % 2 = 0 then 2 * cst n (T x)
      else 3 ^ oddCount n (T x) + 2 * cst n (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter n (iter m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h]
      show iter (m + n) (T x) = iter n (iter m (T x))
      exact ih (T x)

theorem oddCount_add (m n x : Nat) :
    oddCount (m + n) x = oddCount m x + oddCount n (iter m x) := by
  induction m generalizing x with
  | zero => simp [oddCount, iter]
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h]
      show x % 2 + oddCount (m + n) (T x)
          = (x % 2 + oddCount m (T x)) + oddCount n (iter m (T x))
      rw [ih (T x)]
      omega

/-- The affine bound: `2^H * T^H x = 3^o * x + C_H` with
    `C_H < 2^H * 3^o`, where `o` is the odd count. -/
theorem affine_bound (H x : Nat) :
    2 ^ H * iter H x = 3 ^ oddCount H x * x + cst H x ∧
    cst H x < 2 ^ H * 3 ^ oddCount H x := by
  induction H generalizing x with
  | zero => simp [iter, oddCount, cst]
  | succ H ih =>
      have heq := (ih (T x)).1
      have hlt := (ih (T x)).2
      by_cases hx : x % 2 = 0
      · have hT : 2 * T x = x := by
          unfold T; rw [ite_eq_left hx]; omega
        have hoc : oddCount (H + 1) x = oddCount H (T x) := by
          show x % 2 + oddCount H (T x) = _; rw [hx]; simp
        constructor
        · show 2 ^ (H + 1) * iter H (T x)
              = 3 ^ oddCount (H + 1) x * x + cst (H + 1) x
          rw [hoc]
          simp only [cst, hx, ite_true]
          calc 2 ^ (H + 1) * iter H (T x)
              = 2 * (3 ^ oddCount H (T x) * T x + cst H (T x)) := by
                rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, heq]
            _ = 3 ^ oddCount H (T x) * x + 2 * cst H (T x) := by
                have h2 : 2 * (3 ^ oddCount H (T x) * T x)
                    = 3 ^ oddCount H (T x) * x := by
                  rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ oddCount H (T x)),
                    Nat.mul_assoc, hT]
                omega
        · show cst (H + 1) x < 2 ^ (H + 1) * 3 ^ oddCount (H + 1) x
          rw [hoc]
          simp only [cst, hx, ite_true]
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ H) 2, Nat.mul_assoc]
          omega
      · have hx1 : x % 2 = 1 := by omega
        have hT : 2 * T x = 3 * x + 1 := by
          unfold T; rw [ite_eq_right hx]; omega
        have hoc : oddCount (H + 1) x = 1 + oddCount H (T x) := by
          show x % 2 + oddCount H (T x) = _; rw [hx1]
        constructor
        · show 2 ^ (H + 1) * iter H (T x)
              = 3 ^ oddCount (H + 1) x * x + cst (H + 1) x
          rw [hoc, Nat.pow_add]
          simp only [cst, hx, ite_false]
          calc 2 ^ (H + 1) * iter H (T x)
              = 2 * (3 ^ oddCount H (T x) * T x + cst H (T x)) := by
                rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, heq]
            _ = 3 ^ 1 * 3 ^ oddCount H (T x) * x
                + (3 ^ oddCount H (T x) + 2 * cst H (T x)) := by
                have h2 : 2 * (3 ^ oddCount H (T x) * T x)
                    = 3 ^ oddCount H (T x) * (3 * x + 1) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ oddCount H (T x)),
                    Nat.mul_assoc, hT]
                simp only [Nat.pow_one]
                have h3 : 3 * 3 ^ oddCount H (T x) * x
                    = 3 ^ oddCount H (T x) * (3 * x) := by
                  rw [Nat.mul_comm 3 (3 ^ oddCount H (T x)),
                    Nat.mul_assoc (3 ^ oddCount H (T x)) 3 x]
                rw [Nat.mul_add, Nat.mul_one] at h2
                omega
            _ = 3 ^ (1 + oddCount H (T x)) * x
                + (3 ^ oddCount H (T x) + 2 * cst H (T x)) := by
                rw [Nat.pow_add]
        · show cst (H + 1) x < 2 ^ (H + 1) * 3 ^ oddCount (H + 1) x
          rw [hoc]
          simp only [cst, hx, ite_false]
          have hR : 2 ^ (H + 1) * 3 ^ (1 + oddCount H (T x))
              = 6 * (2 ^ H * 3 ^ oddCount H (T x)) := by
            rw [Nat.pow_succ, Nat.pow_add, Nat.pow_one,
              Nat.mul_comm (2 ^ H) 2, Nat.mul_assoc 2 (2 ^ H) (3 * 3 ^ oddCount H (T x)),
              ← Nat.mul_assoc (2 ^ H) 3 (3 ^ oddCount H (T x)),
              Nat.mul_comm (2 ^ H) 3, Nat.mul_assoc 3 (2 ^ H) (3 ^ oddCount H (T x)),
              ← Nat.mul_assoc 2 3 (2 ^ H * 3 ^ oddCount H (T x))]
          rw [hR]
          have hle : 3 ^ oddCount H (T x) ≤ 2 ^ H * 3 ^ oddCount H (T x) := by
            have h1 : 1 ≤ 2 ^ H := Nat.one_le_pow H 2 (by omega)
            calc 3 ^ oddCount H (T x) = 1 * 3 ^ oddCount H (T x) := by
                    rw [Nat.one_mul]
              _ ≤ 2 ^ H * 3 ^ oddCount H (T x) :=
                    Nat.mul_le_mul_right _ h1
          omega

/-- An all-odd prefix has odd count equal to its length. -/
theorem oddCount_eq_of_all_odd {H x : Nat}
    (h : ∀ i < H, (iter i x) % 2 = 1) : oddCount H x = H := by
  induction H generalizing x with
  | zero => rfl
  | succ H ih =>
      have h0 : x % 2 = 1 := h 0 (by omega)
      have hrest : ∀ i < H, (iter i (T x)) % 2 = 1 := by
        intro i hi
        have := h (i + 1) (by omega)
        rwa [show i + 1 = 1 + i by omega, iter_add] at this
        -- iter 1 x = T x definitionally
      show x % 2 + oddCount H (T x) = H + 1
      rw [h0, ih hrest]
      omega

/-- Two-cycle odd counts: starting at 2 (resp. 81 with denominator
    81 below) the parities alternate even/odd.  Here the integer
    cycle 2 -> 1 -> 2. -/
theorem oddCount_two_le (r : Nat) : oddCount r 2 ≤ r / 2 := by
  have key : ∀ r, oddCount r 2 ≤ r / 2 ∧ oddCount r 1 ≤ (r + 1) / 2 := by
    intro r
    induction r with
    | zero => simp [oddCount]
    | succ r ih =>
        constructor
        · show (2 : Nat) % 2 + oddCount r (T 2) ≤ (r + 1) / 2
          have hT : T 2 = 1 := by decide
          rw [hT]
          simp only [Nat.reduceMod, Nat.zero_add]
          exact ih.2
        · show (1 : Nat) % 2 + oddCount r (T 1) ≤ (r + 1 + 1) / 2
          have hT : T 1 = 2 := by decide
          rw [hT]
          have := ih.1
          omega
  exact (key r).1

/-- Integer reference 3: odd count at most `ceil(h/2) + 1`. -/
theorem oddCount_three_le (h : Nat) :
    oddCount h 3 ≤ (h + 1) / 2 + 1 := by
  cases Nat.lt_or_ge h 6 with
  | inl hh =>
      have hsmall : ∀ k < 6, oddCount k 3 ≤ (k + 1) / 2 + 1 := by decide
      exact hsmall h hh
  | inr hh =>
    rw [show h = 6 + (h - 6) by omega, oddCount_add]
    have hpre : oddCount 6 3 = 3 := by decide
    have hiter : iter 6 3 = 2 := by decide
    rw [hpre, hiter]
    have := oddCount_two_le (h - 6)
    omega

/-- Rational reference with fixed odd denominator `q`: numerator
    step, parity of the numerator is the trajectory parity. -/
def refStep (q p : Nat) : Nat :=
  if p % 2 = 0 then p / 2 else (3 * p + q) / 2

def refIter (q : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => refIter q n (refStep q p)

def refOddCount (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => p % 2 + refOddCount q n (refStep q p)

theorem refOddCount_add (q m n p : Nat) :
    refOddCount q (m + n) p
      = refOddCount q m p + refOddCount q n (refIter q m p) := by
  induction m generalizing p with
  | zero => simp [refOddCount, refIter]
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h]
      show p % 2 + refOddCount q (m + n) (refStep q p)
          = (p % 2 + refOddCount q m (refStep q p))
            + refOddCount q n (refIter q m (refStep q p))
      rw [ih (refStep q p)]
      omega

theorem refOddCount_81_81_le (r : Nat) :
    refOddCount 81 r 81 ≤ (r + 1) / 2 := by
  have key : ∀ r, refOddCount 81 r 81 ≤ (r + 1) / 2 ∧
      refOddCount 81 r 162 ≤ r / 2 := by
    intro r
    induction r with
    | zero => simp [refOddCount]
    | succ r ih =>
        constructor
        · show (81 : Nat) % 2 + refOddCount 81 r (refStep 81 81)
              ≤ (r + 1 + 1) / 2
          have hT : refStep 81 81 = 162 := by decide
          rw [hT]
          have := ih.2
          omega
        · show (162 : Nat) % 2 + refOddCount 81 r (refStep 81 162)
              ≤ (r + 1) / 2
          have hT : refStep 81 162 = 81 := by decide
          rw [hT]
          simp only [Nat.reduceMod, Nat.zero_add]
          exact ih.1
  exact (key r).1

/-- Rational reference 25/81: odd count at most `ceil(h/2) + 1`. -/
theorem refOddCount_25_81_le (h : Nat) :
    refOddCount 81 h 25 ≤ (h + 1) / 2 + 1 := by
  cases Nat.lt_or_ge h 7 with
  | inl hh =>
      have hsmall : ∀ k < 7, refOddCount 81 k 25 ≤ (k + 1) / 2 + 1 := by decide
      exact hsmall h hh
  | inr hh =>
    rw [show h = 7 + (h - 7) by omega, refOddCount_add]
    have hpre : refOddCount 81 7 25 = 4 := by decide
    have hiter : refIter 81 7 25 = 81 := by decide
    rw [hpre, hiter]
    have := refOddCount_81_81_le (h - 7)
    omega

theorem pow_two_gt (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega

/-- Bounded search for the least clock. -/
def clockAux (M a : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
      if M * 13 * 3 ^ a < 2 ^ i then i else clockAux M a fuel (i + 1)

theorem clockAux_spec (M a : Nat) :
    ∀ fuel i, M * 13 * 3 ^ a < 2 ^ (i + fuel) →
      M * 13 * 3 ^ a < 2 ^ clockAux M a fuel i ∧
      ∀ j, i ≤ j → M * 13 * 3 ^ a < 2 ^ j → clockAux M a fuel i ≤ j := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hi
      simp only [Nat.add_zero] at hi
      exact ⟨hi, fun j hij _ => hij⟩
  | succ fuel ih =>
      intro i hi
      by_cases hthr : M * 13 * 3 ^ a < 2 ^ i
      · rw [clockAux, ite_eq_left hthr]
        exact ⟨hthr, fun j hij _ => hij⟩
      · rw [clockAux, ite_eq_right hthr]
        have hi' : M * 13 * 3 ^ a < 2 ^ (i + 1 + fuel) := by
          have h : i + 1 + fuel = i + (fuel + 1) := by omega
          rw [h]; exact hi
        have hspec := ih (i + 1) hi'
        refine ⟨hspec.1, fun j hij hj => ?_⟩
        apply hspec.2 j _ hj
        by_cases hji : j = i
        · subst hji; exact absurd hj hthr
        · omega

/-- Least clock `i` with `M * 13 * 3^a < 2^i`. -/
def clock (M a : Nat) : Nat :=
  clockAux M a (M * 13 * 3 ^ a + 1) 0

theorem clock_spec (M a : Nat) :
    M * 13 * 3 ^ a < 2 ^ clock M a ∧
    ∀ j, M * 13 * 3 ^ a < 2 ^ j → clock M a ≤ j := by
  have hlt : M * 13 * 3 ^ a < 2 ^ (0 + (M * 13 * 3 ^ a + 1)) := by
    have h1 := pow_two_gt (M * 13 * 3 ^ a)
    have h2 : 2 ^ (M * 13 * 3 ^ a) ≤ 2 ^ (0 + (M * 13 * 3 ^ a + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hspec := clockAux_spec M a (M * 13 * 3 ^ a + 1) 0 hlt
  exact ⟨hspec.1, fun j hj => hspec.2 j (Nat.zero_le j) hj⟩

theorem clock_threshold (M a : Nat) :
    M * 13 * 3 ^ a < 2 ^ clock M a :=
  (clock_spec M a).1

theorem clock_le_of {M a i : Nat} (h : M * 13 * 3 ^ a < 2 ^ i) :
    clock M a ≤ i :=
  (clock_spec M a).2 i h

theorem clock_eq_of {M a i : Nat}
    (hi : M * 13 * 3 ^ a < 2 ^ i)
    (hprev : ¬ M * 13 * 3 ^ a < 2 ^ (i - 1)) : clock M a = i := by
  cases Nat.eq_zero_or_pos i with
  | inl hi0 =>
      subst hi0
      exact Nat.le_antisymm (clock_le_of hi) (Nat.zero_le _)
  | inr hi_pos =>
    apply Nat.le_antisymm (clock_le_of hi)
    apply Classical.byContradiction
    intro hlt
    have hlt : clock M a < i := Nat.lt_of_not_le hlt
    have hle : clock M a ≤ i - 1 := by omega
    have hmono : 2 ^ clock M a ≤ 2 ^ (i - 1) :=
      Nat.pow_le_pow_right (by omega) hle
    exact hprev (Nat.lt_of_lt_of_le (clock_threshold M a) hmono)

/-- First forced-even clock. -/
def Fclock (h M a : Nat) : Nat := max h (clock M a)

/-- Second forced-even clock. -/
def Dclock (h M a b : Nat) : Nat :=
  max (Fclock h M a) (clock M (b + Fclock h M a - h))

theorem h_le_Fclock (h M a : Nat) : h ≤ Fclock h M a :=
  Nat.le_max_left _ _

theorem Fclock_le_Dclock (h M a b : Nat) :
    Fclock h M a ≤ Dclock h M a b :=
  Nat.le_max_left _ _

theorem Fclock_threshold (h M a : Nat) :
    M * 13 * 3 ^ a < 2 ^ Fclock h M a :=
  Nat.lt_of_lt_of_le (clock_threshold M a)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))

theorem Dclock_threshold (h M a b : Nat) :
    M * 13 * 3 ^ (b + Fclock h M a - h) < 2 ^ Dclock h M a b :=
  Nat.lt_of_lt_of_le (clock_threshold M (b + Fclock h M a - h))
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))

theorem Fclock_le_of {h M a i : Nat} (hh : h ≤ i)
    (hi : M * 13 * 3 ^ a < 2 ^ i) : Fclock h M a ≤ i :=
  (Nat.max_le).mpr ⟨hh, clock_le_of hi⟩

theorem Dclock_le_of {h M a b i : Nat} (hF : Fclock h M a ≤ i)
    (hi : M * 13 * 3 ^ (b + Fclock h M a - h) < 2 ^ i) :
    Dclock h M a b ≤ i :=
  (Nat.max_le).mpr ⟨hF, clock_le_of hi⟩

/-- Payment at one measured clock.  Explicit inputs: arm bound
    `x ≤ 12*B`, buyer size `2^H ≤ B`, measured odd count
    `oddCount H x ≤ a`, and the clock threshold. -/
theorem payment_of_clock {M B x H a : Nat} (hB : 0 < B)
    (hx : x ≤ 12 * B) (hH : 2 ^ H ≤ B)
    (ho : oddCount H x ≤ a)
    (hthr : M * 13 * 3 ^ a < 2 ^ H) :
    M * iter H x < B := by
  have heq := (affine_bound H x).1
  have hlt := (affine_bound H x).2
  have h3 : 3 ^ oddCount H x ≤ 3 ^ a :=
    Nat.pow_le_pow_right (by omega) ho
  have hstep : 2 ^ H * iter H x < 13 * 3 ^ a * B := by
    have h1 : 3 ^ oddCount H x * x + cst H x
        < 3 ^ a * (12 * B) + 2 ^ H * 3 ^ a := by
      have h2 : 3 ^ oddCount H x * x ≤ 3 ^ a * (12 * B) :=
        Nat.mul_le_mul h3 hx
      have h3' : cst H x < 2 ^ H * 3 ^ a :=
        Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ h3)
      omega
    rw [heq]
    calc 3 ^ oddCount H x * x + cst H x
        < 3 ^ a * (12 * B) + 2 ^ H * 3 ^ a := h1
      _ ≤ 3 ^ a * (12 * B) + B * 3 ^ a :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hH) _
      _ = 13 * 3 ^ a * B := by
          rw [Nat.mul_comm B (3 ^ a), ← Nat.left_distrib]
          have h13 : 12 * B + B = 13 * B := by omega
          rw [h13, ← Nat.mul_assoc (3 ^ a) 13 B, Nat.mul_comm (3 ^ a) 13]
  apply Classical.byContradiction
  intro hcon
  have hcon : B ≤ M * iter H x := Nat.le_of_not_lt hcon
  have hA : 0 < 2 ^ H := Nat.pow_pos (by omega)
  have h4 : 2 ^ H * B ≤ M * (2 ^ H * iter H x) := by
    calc 2 ^ H * B ≤ 2 ^ H * (M * iter H x) :=
          Nat.mul_le_mul_left _ hcon
      _ = M * (2 ^ H * iter H x) := Nat.mul_left_comm _ _ _
  have h5 : M * (2 ^ H * iter H x) < M * (13 * 3 ^ a * B) := by
    cases Nat.eq_zero_or_pos M with
    | inl hM0 =>
        subst hM0
        simp at h4
        omega
    | inr hM => exact (Nat.mul_lt_mul_left hM).mpr hstep
  have h6 : M * (13 * 3 ^ a * B) < 2 ^ H * B := by
    calc M * (13 * 3 ^ a * B) = (M * 13 * 3 ^ a) * B := by
          rw [← Nat.mul_assoc M (13 * 3 ^ a) B, ← Nat.mul_assoc M 13 (3 ^ a)]
      _ < 2 ^ H * B := (Nat.mul_lt_mul_right hB).mpr hthr
  omega

/-- Payment at both F/D clocks, given the explicit lift inputs:
    arm bounds `x, y ≤ 12*B`, buyer size `2^D ≤ B`, and the
    forced-even odd-count bounds at F and D. -/
theorem payment_FD {h M a b B x y : Nat} (hB : 0 < B)
    (hx : x ≤ 12 * B) (hy : y ≤ 12 * B)
    (hD : 2 ^ Dclock h M a b ≤ B)
    (hox : oddCount (Fclock h M a) x ≤ a)
    (hoy : oddCount (Dclock h M a b) y ≤ b + Fclock h M a - h) :
    M * iter (Fclock h M a) x < B ∧
    M * iter (Dclock h M a b) y < B := by
  constructor
  · apply payment_of_clock hB hx _ hox (Fclock_threshold h M a)
    exact Nat.le_trans
      (Nat.pow_le_pow_right (by omega) (Fclock_le_Dclock h M a b)) hD
  · exact payment_of_clock hB hy hD hoy (Dclock_threshold h M a b)

/-- Raw-clock form: payment at `j0 + F` and `j0 + D` for arms
    normalized at raw clock `j0`. -/
theorem payment_raw {h M a b B X Y j0 : Nat} (hB : 0 < B)
    (hx : iter j0 X ≤ 12 * B) (hy : iter j0 Y ≤ 12 * B)
    (hD : 2 ^ Dclock h M a b ≤ B)
    (hox : oddCount (Fclock h M a) (iter j0 X) ≤ a)
    (hoy : oddCount (Dclock h M a b) (iter j0 Y)
      ≤ b + Fclock h M a - h) :
    M * iter (j0 + Fclock h M a) X < B ∧
    M * iter (j0 + Dclock h M a b) Y < B := by
  rw [iter_add, iter_add]
  exact payment_FD hB hx hy hD hox hoy

set_option exponentiation.threshold 20000

/-- Base clock values at `M = 2^2131`, `a = (h+1)/2 + 1`, `b = h`. -/
theorem base_clocks_10400 :
    Fclock 10400 (2 ^ 2131) ((10400 + 1) / 2 + 1) = 10400 ∧
    Dclock 10400 (2 ^ 2131) ((10400 + 1) / 2 + 1) 10400 = 18619 := by
  have hF : Fclock 10400 (2 ^ 2131) ((10400 + 1) / 2 + 1) = 10400 := by
    apply Nat.le_antisymm _ (h_le_Fclock _ _ _)
    apply Fclock_le_of (Nat.le_refl _)
    decide +kernel
  refine ⟨hF, ?_⟩
  unfold Dclock
  rw [hF]
  have hclock : clock (2 ^ 2131) (10400 + 10400 - 10400) = 18619 := by
    apply clock_eq_of <;> decide +kernel
  rw [hclock]
  decide +kernel

theorem base_clocks_10401 :
    Fclock 10401 (2 ^ 2131) ((10401 + 1) / 2 + 1) = 10401 ∧
    Dclock 10401 (2 ^ 2131) ((10401 + 1) / 2 + 1) 10401 = 18620 := by
  have hF : Fclock 10401 (2 ^ 2131) ((10401 + 1) / 2 + 1) = 10401 := by
    apply Nat.le_antisymm _ (h_le_Fclock _ _ _)
    apply Fclock_le_of (Nat.le_refl _)
    decide +kernel
  refine ⟨hF, ?_⟩
  unfold Dclock
  rw [hF]
  have hclock : clock (2 ^ 2131) (10401 + 10401 - 10401) = 18620 := by
    apply clock_eq_of <;> decide +kernel
  rw [hclock]
  decide +kernel

#print axioms affine_bound
#print axioms oddCount_three_le
#print axioms refOddCount_25_81_le
#print axioms payment_FD
#print axioms base_clocks_10400
#print axioms base_clocks_10401

end MeasuredOddCountClock
