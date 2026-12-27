/-! Relaxed sparse gate compatibility density arithmetic + gate2351
(lean-7a5a51a34df2), after think-5e130889ccbc (findings
n-cf7594c2c0), building on tcejvan19's sparse gates /
n-829e86e892 criterion and n-7927576d42 density bound.

Plain significance: verification/formalization, not a new mechanism.
Dropping the A-odd / v3(A)>=r hypotheses raises exact H=6 covered
density only 6.31e-6 -> 7.04e-6 in l0 (+12%); total <= 7.4e-6 vs
exact v3=6 class density 2/3.  New A-even gate2351 (A=784) exact
instance formalized: contacts T^19 Z = 9B-1 for all l, bridge
T^11 (9c-1) = Z at q=7, l=13111 (l%3=1), 81c<78B.  Note w is
even here, so the bridge lemma is stated for arbitrary w.
Enumeration counts (9,940 exact-H6 gates, density 7.037e-6,
tail <= 2.95e-7) enter only as explicit hypotheses of
`census_of_enumeration`.  No callback discharged alone. -/

namespace RelaxedSparseGate2351

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem iter_succ (n x : Nat) : iter (n + 1) x = iter n (T x) := rfl

def buyer (k : Nat) : Nat := 10 + 144 * k
def tower (v : Nat) : Nat := 17 + 243 * v

/-- Gate2351: Z0=2351, n=19, o=9, r=0, S=2^23*3, A=(2351+1)/3=784
(even: the relaxed criterion drops A odd). -/
def Z2351 (l : Nat) : Nat := 2351 + 25165824 * l

structure Gate2351 (l q w v : Nat) : Prop where
  hq : 7 ≤ q
  hl : 3 ^ (q + 1) * w = 784 + 8388608 * l
  hv : 2 ^ q * w = tower v

theorem iter19_Z2351 (l : Nat) :
    iter 19 (Z2351 l) = 9 * buyer (729 * l) - 1 := by
  have s0 : T (2351 + 25165824 * l) = 3527 + 37748736 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s1 : T (3527 + 37748736 * l) = 5291 + 56623104 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s2 : T (5291 + 56623104 * l) = 7937 + 84934656 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s3 : T (7937 + 84934656 * l) = 11906 + 127401984 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s4 : T (11906 + 127401984 * l) = 5953 + 63700992 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s5 : T (5953 + 63700992 * l) = 8930 + 95551488 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s6 : T (8930 + 95551488 * l) = 4465 + 47775744 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s7 : T (4465 + 47775744 * l) = 6698 + 71663616 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s8 : T (6698 + 71663616 * l) = 3349 + 35831808 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s9 : T (3349 + 35831808 * l) = 5024 + 53747712 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s10 : T (5024 + 53747712 * l) = 2512 + 26873856 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s11 : T (2512 + 26873856 * l) = 1256 + 13436928 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s12 : T (1256 + 13436928 * l) = 628 + 6718464 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s13 : T (628 + 6718464 * l) = 314 + 3359232 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s14 : T (314 + 3359232 * l) = 157 + 1679616 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s15 : T (157 + 1679616 * l) = 236 + 2519424 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s16 : T (236 + 2519424 * l) = 118 + 1259712 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s17 : T (118 + 1259712 * l) = 59 + 629856 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s18 : T (59 + 629856 * l) = 89 + 944784 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  unfold Z2351
  rw [show (19 : Nat) = 18 + 1 from rfl, iter_succ, s0]
  rw [show (18 : Nat) = 17 + 1 from rfl, iter_succ, s1]
  rw [show (17 : Nat) = 16 + 1 from rfl, iter_succ, s2]
  rw [show (16 : Nat) = 15 + 1 from rfl, iter_succ, s3]
  rw [show (15 : Nat) = 14 + 1 from rfl, iter_succ, s4]
  rw [show (14 : Nat) = 13 + 1 from rfl, iter_succ, s5]
  rw [show (13 : Nat) = 12 + 1 from rfl, iter_succ, s6]
  rw [show (12 : Nat) = 11 + 1 from rfl, iter_succ, s7]
  rw [show (11 : Nat) = 10 + 1 from rfl, iter_succ, s8]
  rw [show (10 : Nat) = 9 + 1 from rfl, iter_succ, s9]
  rw [show (9 : Nat) = 8 + 1 from rfl, iter_succ, s10]
  rw [show (8 : Nat) = 7 + 1 from rfl, iter_succ, s11]
  rw [show (7 : Nat) = 6 + 1 from rfl, iter_succ, s12]
  rw [show (6 : Nat) = 5 + 1 from rfl, iter_succ, s13]
  rw [show (5 : Nat) = 4 + 1 from rfl, iter_succ, s14]
  rw [show (4 : Nat) = 3 + 1 from rfl, iter_succ, s15]
  rw [show (3 : Nat) = 2 + 1 from rfl, iter_succ, s16]
  rw [show (2 : Nat) = 1 + 1 from rfl, iter_succ, s17]
  rw [show (1 : Nat) = 0 + 1 from rfl, iter_succ, s18]
  show 89 + 944784 * l = 9 * buyer (729 * l) - 1
  unfold buyer
  omega

/-- Odd-run identity for arbitrary w (no parity hypothesis: the
point 2^n*w-1 is odd for every w).  This is what lets the bridge
work for the even w of gate2351. -/
theorem odd_run : ∀ (n w : Nat),
    iter n (2 ^ n * w - 1) = 3 ^ n * w - 1 := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    cases w with
    | zero =>
      show iter (n + 1) 0 = 0
      rw [iter_succ]
      show iter n 0 = 0
      have h := ih 0
      simpa using h
    | succ w =>
    have hwpos : 0 < w + 1 := by omega
    have hstep : T (2 ^ (n + 1) * (w + 1) - 1) = 2 ^ n * (3 * (w + 1)) - 1 := by
      unfold T
      rw [ite_eq_right (by
        have he : 2 ^ (n + 1) * (w + 1) = 2 * (2 ^ n * (w + 1)) := by
          rw [Nat.pow_succ', Nat.mul_assoc]
        have hpos : 0 < 2 ^ n * (w + 1) :=
          Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 2)) hwpos
        omega : ¬ (2 ^ (n + 1) * (w + 1) - 1) % 2 = 0)]
      have e3 : 2 ^ n * (3 * (w + 1)) = 3 * (2 ^ n * (w + 1)) := Nat.mul_left_comm ..
      have he : 2 ^ (n + 1) * (w + 1) = 2 * (2 ^ n * (w + 1)) := by
        rw [Nat.pow_succ', Nat.mul_assoc]
      have hpos : 0 < 2 ^ n * (w + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 2)) hwpos
      generalize 2 ^ n * (w + 1) = a at e3 he hpos ⊢
      omega
    rw [iter_succ, hstep, ih (3 * (w + 1))]
    congr 1
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm]

theorem bridge2351 {l q w v : Nat} (g : Gate2351 l q w v) :
    iter (q + 4) (9 * buyer v - 1) = Z2351 l := by
  have hZ : 3 ^ (q + 2) * w = Z2351 l + 1 := by
    have h := g.hl
    unfold Z2351
    have e : 3 ^ (q + 2) * w = 3 * (3 ^ (q + 1) * w) := by
      rw [show q + 2 = (q + 1) + 1 from by omega, Nat.pow_succ', Nat.mul_assoc]
    omega
  have hx : 3 * (9 * buyer v - 1) + 1 = 16 * (2 ^ q * w) - 4 := by
    have h := g.hv
    unfold buyer tower at *
    omega
  have h1 : T (9 * buyer v - 1) = 8 * (2 ^ q * w) - 2 := by
    unfold T
    rw [ite_eq_right (by unfold buyer; omega : ¬ (9 * buyer v - 1) % 2 = 0)]
    omega
  have h2 : T (8 * (2 ^ q * w) - 2) = 2 ^ (q + 2) * w - 1 := by
    unfold T
    rw [ite_eq_left (by omega : (8 * (2 ^ q * w) - 2) % 2 = 0)]
    have e : 2 ^ (q + 2) * w = 4 * (2 ^ q * w) := by
      rw [show q + 2 = 2 + q from by omega, Nat.pow_add,
        show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_assoc]
    omega
  have hsplit : iter (q + 4) (9 * buyer v - 1)
      = iter (q + 2) (2 ^ (q + 2) * w - 1) := by
    show iter (q + 2 + 1 + 1) _ = _
    rw [iter_succ, h1, iter_succ, h2]
  rw [hsplit, odd_run (q + 2) w]
  omega

/-- Inhabited q=7 instance: l=13111 (l%3=1), w=16763152 (even),
v=8829973.  Density of the class is 3^-13 in l
(1594323 = 3^13), matching 3^-(q+6-min(r,q+6)) at r=0, q=7. -/
theorem inhabited2351 : Gate2351 13111 7 16763152 8829973 := by
  constructor <;> decide

theorem inhabited2351_contacts :
    iter 19 (Z2351 13111) = 9 * buyer (729 * 13111) - 1 ∧
    iter 11 (9 * buyer 8829973 - 1) = Z2351 13111 ∧
    81 * buyer 8829973 < 78 * buyer (729 * 13111) ∧
    13111 % 3 = 1 ∧ 16763152 % 2 = 0 ∧ (3 : Nat) ^ 13 = 1594323 :=
  ⟨iter19_Z2351 _, bridge2351 inhabited2351, by decide, by decide,
   by decide, by decide⟩

/-- Compatibility period: for Bc = 2^(n+4) * 3^r with r ≤ q+6, the
congruence A + Bc*l ≡ rhs (mod 3^(q+6)) is invariant under
l ↦ l + 3^(q+6-r), so a solvable class has density exactly
3^-(q+6-r) = 3^-(q+6-min(r,q+6)) in l (cross-multiplied form:
Bc * 3^(q+6-r) is a multiple of the modulus 3^(q+6)). -/
theorem compat_period (n q r : Nat) (hr : r ≤ q + 6) :
    3 ^ (q + 6) ∣ (2 ^ (n + 4) * 3 ^ r) * 3 ^ (q + 6 - r) := by
  refine ⟨2 ^ (n + 4), ?_⟩
  have e : 3 ^ r * 3 ^ (q + 6 - r) = 3 ^ (q + 6) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  calc (2 ^ (n + 4) * 3 ^ r) * 3 ^ (q + 6 - r)
      = 2 ^ (n + 4) * (3 ^ r * 3 ^ (q + 6 - r)) := by
        rw [Nat.mul_assoc]
    _ = 3 ^ (q + 6) * 2 ^ (n + 4) := by rw [e, Nat.mul_comm]

theorem compat_exponent (q r : Nat) (hr : r ≤ q + 6) :
    q + 6 - min r (q + 6) = q + 6 - r := by
  rw [show min r (q + 6) = r from by omega]

/-- Slope-Small forces q large: 81*2^(n+q+4) < 78*3^(q+o+3) with
o ≤ 9 implies 5n < 3q + 100 (fifth-power argument, 3^5 < 2^8).
Same bound as the unrelaxed criterion: it uses only slope. -/
theorem slope_q_bound (n q o : Nat) (ho : o ≤ 9)
    (hslope : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) :
    5 * n < 3 * q + 100 := by
  have h1 : 2 ^ (n + q + 4) < 3 ^ (q + 12) := by
    have hle : 3 ^ (q + o + 3) ≤ 3 ^ (q + 12) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  cases Nat.lt_or_ge (5 * n) (3 * q + 100) with
  | inl h => exact h
  | inr hcon2 =>
    have h5 : (2 ^ (n + q + 4)) ^ 5 < (3 ^ (q + 12)) ^ 5 :=
      Nat.pow_lt_pow_left h1 (by decide)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h5
    have h3 : (3 : Nat) ^ ((q + 12) * 5) < 2 ^ (8 * (q + 12)) := by
      have e1 : (q + 12) * 5 = 5 * (q + 12) := by clear h1 h5 hslope; omega
      rw [e1, Nat.pow_mul, Nat.pow_mul]
      have hlt : (3 : Nat) ^ 5 < 2 ^ 8 := by decide
      have hpos : q + 12 ≠ 0 := by clear h1 h5 hslope; omega
      exact Nat.pow_lt_pow_left hlt hpos
    have hexp2 : 8 * (q + 12) ≤ (n + q + 4) * 5 := by clear h1 h5 h3 hslope; omega
    have h2 : (2 : Nat) ^ (8 * (q + 12)) ≤ 2 ^ ((n + q + 4) * 5) :=
      Nat.pow_le_pow_right (by decide) hexp2
    exact absurd (Nat.lt_of_le_of_lt h2 (Nat.lt_trans h5 h3)) (Nat.lt_irrefl _)

/-- Census packaging, cross-multiplied by 10^8: enumerated exact
H=6 density ≤ 704/10^8 (7.04e-6, 9,940 gates, n ≤ 36) and tail
≤ 30/10^8 (2.95e-7) are explicit hypotheses; conclusion total
≤ 74/10^7 = 7.4e-6, complement within the exact v3=6 class
(density 2/3) at least 2/3 - 74/10^7.  Gain over the unrelaxed
6.31e-6 is a factor < 1.13 (704 < 631*113/100). -/
theorem census_of_enumeration (E T : Nat)
    (hE : E ≤ 704) (hT : T ≤ 30) :
    E + T ≤ 734 ∧ E + T < 740 ∧ 704 * 100 < 631 * 113 ∧
    2 * 10000000 - 3 * 740 < 2 * 10000000 := by
  omega

end RelaxedSparseGate2351
