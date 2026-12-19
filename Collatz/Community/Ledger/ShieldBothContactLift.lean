import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Shield both-contact: tree/lift recurrence and intercept merge criterion

Formalization of the explicit recurrence core of jackrichardson's
findings note `n-124644f39b` (building on `n-dbc0e61a4b`,
`n-e1604fdbd5`, `n-e8dd6162fb`). This is verification/formalization of
someone else's argument, not a new mechanism. Neither row-314 callback
is discharged; Collatz is not proved. The density values, tail
behaviour and Monte Carlo absorption evidence in the source note are
**not** formalized here and no density claim is made.

Setup: Shield donor `C(a) = 424 + 576 * k * a`, buyer
`B(a) = B0 + 288 * s * a`, upper arms `9 * C(a) - 1 = 3815 + 5184 * k * a`
and `9 * B(a) - 1`, at clocks `p = 6 + v2(k) + L`, `q = 5 + v2(s) + L`
for a class `a` at level `L`, where `k = 2 ^ v2(k) * odd(k)` and
`s = 2 ^ v2(s) * odd(s)`. `step` is the shortcut map on integers.

Proved here:

* word invariance under a full-period shift:
  `step^[p] (n + 2^p * m) = step^[p] n + 3 ^ oddCount p n * m` and
  `oddCount p (n + 2^p * m) = oddCount p n`;
* the four lift formulas for the child class `a + 2^L`:
  `x += 9 * odd(k) * 3^op`, `y += 9 * odd(s) * 3^oq`,
  `xu += 81 * odd(k) * 3^orr`, `yu += 81 * odd(s) * 3^ou`,
  with all four odd counts unchanged;
* the zero child `a` at level `L + 1` is `advanceState` (one shortcut
  step on all four arms, odd counts incremented by the parity bits),
  and likewise at every higher level by iteration;
* merge persistence: a lower/upper/both merge (arm equality plus
  odd-count difference `d`) persists under `advanceState`, hence to
  all higher levels, and persists to the lift child when the lift
  increments agree (`odd(k) * 3^op = odd(s) * 3^oq`, similarly upper);
* the intercept criterion: with coefficients
  `9 * odd(k) * 3^op / 2^L` and `9 * odd(s) * 3^oq / 2^L` (upper:
  `81 * ...`), intercepts `x - coeff * a` are invariant under the
  lift `a ↦ a + 2^L`, and when the coefficients agree, arm equality
  holds iff the intercepts are equal. Both-merge is therefore
  equivalent to the two intercept equalities plus the two odd-count
  differences.

Explicit remaining links (not proved here): identification of `step`
with the canonical ledger `shortcutStep` and of `v2(k)`, `odd(k)`,
`d` (with `odd(s) / odd(k) = 3^d`) with the source definitions;
identification of the intercept with the word-constant formula
`(3^op * 424 + c_u) / 2^p`; any density, absorption or tail bound;
composition toward `Q(B)`/`Remaining` and both callbacks.
-/

namespace ShieldBothContactLift

/-- The shortcut step on integers. -/
def step (n : ℤ) : ℤ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Parity bit: `1` on odd inputs, `0` on even inputs. -/
def bit (n : ℤ) : ℕ := if Odd n then 1 else 0

/-- Number of odd letters in the first `p` shortcut steps from `n`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | p + 1, n => bit n + oddCount p (step n)

theorem not_odd_of_even {n : ℤ} (h : Even n) : ¬ Odd n := by
  rintro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := h
  omega

theorem odd_of_not_even {n : ℤ} (h : ¬ Even n) : Odd n := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact absurd ⟨k, by ring⟩ h
  · exact ⟨k, rfl⟩

theorem bit_of_even {n : ℤ} (h : Even n) : bit n = 0 := by
  simp [bit, not_odd_of_even h]

theorem bit_of_not_even {n : ℤ} (h : ¬ Even n) : bit n = 1 := by
  simp [bit, odd_of_not_even h]

theorem step_of_even {n : ℤ} (h : Even n) : step n = n / 2 := by
  simp [step, h]

theorem step_of_not_even {n : ℤ} (h : ¬ Even n) : step n = (3 * n + 1) / 2 := by
  simp [step, h]

/-- One shortcut step after a full-period shift: parity is unchanged and
the shift is divided out, acquiring a factor `3` exactly on odd letters. -/
theorem step_add_pow_two_succ_mul (p : ℕ) (n m : ℤ) :
    step (n + 2 ^ (p + 1) * m)
      = step n + 2 ^ p * (if Even n then m else 3 * m) := by
  have hpow : (2 : ℤ) ^ (p + 1) * m = 2 * (2 ^ p * m) := by
    rw [pow_succ]; ring
  have heven : Even (n + 2 ^ (p + 1) * m) ↔ Even n := by
    rw [hpow]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k - 2 ^ p * m, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 2 ^ p * m, by omega⟩
  by_cases h : Even n
  · rw [step_of_even (heven.mpr h), step_of_even h]
    simp only [h, ite_true]
    rw [hpow, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  · rw [step_of_not_even (fun hh => h (heven.mp hh)), step_of_not_even h]
    simp only [h, ite_false]
    have hnum : 3 * (n + 2 ^ (p + 1) * m) + 1
        = (3 * n + 1) + 2 * (2 ^ p * (3 * m)) := by
      rw [hpow]; ring
    rw [hnum, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- Full-period shift invariance: the parity word of length `p` is
unchanged by `n ↦ n + 2^p * m`, and the endpoint shifts by
`3 ^ oddCount p n * m`. -/
theorem iterate_add_pow_two_mul (p : ℕ) (n m : ℤ) :
    oddCount p (n + 2 ^ p * m) = oddCount p n
      ∧ step^[p] (n + 2 ^ p * m) = step^[p] n + 3 ^ oddCount p n * m := by
  induction p generalizing n m with
  | zero => simp [oddCount]
  | succ p ih =>
    have hbit : bit (n + 2 ^ (p + 1) * m) = bit n := by
      have hpow : (2 : ℤ) ^ (p + 1) * m = 2 * (2 ^ p * m) := by
        rw [pow_succ]; ring
      by_cases h : Even n
      · rw [bit_of_even h, bit_of_even]
        obtain ⟨k, hk⟩ := h
        exact ⟨k + 2 ^ p * m, by rw [hpow]; omega⟩
      · rw [bit_of_not_even h, bit_of_not_even]
        rintro ⟨k, hk⟩
        apply h
        exact ⟨k - 2 ^ p * m, by rw [hpow] at hk; omega⟩
    by_cases h : Even n
    · have hstep : step (n + 2 ^ (p + 1) * m) = step n + 2 ^ p * m := by
        rw [step_add_pow_two_succ_mul]; simp [h]
      obtain ⟨hoc, hit⟩ := ih (step n) m
      constructor
      · show bit (n + 2 ^ (p + 1) * m) + oddCount p (step (n + 2 ^ (p + 1) * m))
            = bit n + oddCount p (step n)
        rw [hbit, hstep, hoc]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, hit]
        show step^[p] (step n) + 3 ^ oddCount p (step n) * m
            = step^[p] (step n) + 3 ^ (bit n + oddCount p (step n)) * m
        rw [bit_of_even h]; simp
    · have hstep : step (n + 2 ^ (p + 1) * m) = step n + 2 ^ p * (3 * m) := by
        rw [step_add_pow_two_succ_mul]; simp [h]
      obtain ⟨hoc, hit⟩ := ih (step n) (3 * m)
      constructor
      · show bit (n + 2 ^ (p + 1) * m) + oddCount p (step (n + 2 ^ (p + 1) * m))
            = bit n + oddCount p (step n)
        rw [hbit, hstep, hoc]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, hit]
        show step^[p] (step n) + 3 ^ oddCount p (step n) * (3 * m)
            = step^[p] (step n) + 3 ^ (bit n + oddCount p (step n)) * m
        rw [bit_of_not_even h, pow_add]; norm_num; ring

theorem oddCount_add_pow_two_mul (p : ℕ) (n m : ℤ) :
    oddCount p (n + 2 ^ p * m) = oddCount p n :=
  (iterate_add_pow_two_mul p n m).1

theorem step_iterate_add_pow_two_mul (p : ℕ) (n m : ℤ) :
    step^[p] (n + 2 ^ p * m) = step^[p] n + 3 ^ oddCount p n * m :=
  (iterate_add_pow_two_mul p n m).2

/-- Odd count, last-step form: appending one more step adds the parity
bit of the current endpoint. -/
theorem oddCount_succ_last (p : ℕ) (n : ℤ) :
    oddCount (p + 1) n = oddCount p n + bit (step^[p] n) := by
  induction p generalizing n with
  | zero => simp [oddCount]
  | succ p ih =>
    show bit n + oddCount (p + 1) (step n)
        = (bit n + oddCount p (step n)) + bit (step^[p + 1] n)
    rw [ih (step n), Function.iterate_succ_apply]
    omega

/-- The four-arm state at a class: lower arms `x, y`, upper arms
`xu, yu`, and their odd counts. -/
structure State where
  x : ℤ
  y : ℤ
  xu : ℤ
  yu : ℤ
  op : ℕ
  oq : ℕ
  orr : ℕ
  ou : ℕ
deriving DecidableEq

/-- Zero child: one shortcut step on all four arms. -/
def advanceState (st : State) : State where
  x := step st.x
  y := step st.y
  xu := step st.xu
  yu := step st.yu
  op := st.op + bit st.x
  oq := st.oq + bit st.y
  orr := st.orr + bit st.xu
  ou := st.ou + bit st.yu

/-- Lift child at the same level: `a ↦ a + 2^L` increments, odd counts
unchanged. `ok = odd(k)`, `os = odd(s)`. -/
def liftState (ok os : ℤ) (st : State) : State where
  x := st.x + 9 * ok * 3 ^ st.op
  y := st.y + 9 * os * 3 ^ st.oq
  xu := st.xu + 81 * ok * 3 ^ st.orr
  yu := st.yu + 81 * os * 3 ^ st.ou
  op := st.op
  oq := st.oq
  orr := st.orr
  ou := st.ou

/-- Lower merge at odd-count difference `d`. -/
def LowerMerge (d : ℤ) (st : State) : Prop :=
  st.x = st.y ∧ (st.op : ℤ) - st.oq = d

/-- Upper merge at odd-count difference `d`. -/
def UpperMerge (d : ℤ) (st : State) : Prop :=
  st.xu = st.yu ∧ (st.orr : ℤ) - st.ou = d

/-- Both-contact merge. -/
def BothMerge (d : ℤ) (st : State) : Prop :=
  LowerMerge d st ∧ UpperMerge d st

theorem lowerMerge_advance {d : ℤ} {st : State} (h : LowerMerge d st) :
    LowerMerge d (advanceState st) := by
  obtain ⟨hxy, hd⟩ := h
  refine ⟨by simp [advanceState, hxy], ?_⟩
  simp only [advanceState]
  have hbit : bit st.x = bit st.y := by rw [hxy]
  omega

theorem upperMerge_advance {d : ℤ} {st : State} (h : UpperMerge d st) :
    UpperMerge d (advanceState st) := by
  obtain ⟨hxy, hd⟩ := h
  refine ⟨by simp [advanceState, hxy], ?_⟩
  simp only [advanceState]
  have hbit : bit st.xu = bit st.yu := by rw [hxy]
  omega

theorem bothMerge_advance {d : ℤ} {st : State} (h : BothMerge d st) :
    BothMerge d (advanceState st) :=
  ⟨lowerMerge_advance h.1, upperMerge_advance h.2⟩

/-- Merge persistence to every higher level. -/
theorem bothMerge_advance_iterate {d : ℤ} {st : State} (h : BothMerge d st)
    (n : ℕ) : BothMerge d (advanceState^[n] st) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact bothMerge_advance ih

/-- Merge persistence to the lift child, when the lift increments
agree on both arms. -/
theorem bothMerge_lift {d : ℤ} {ok os : ℤ} {st : State}
    (h : BothMerge d st)
    (hL : ok * 3 ^ st.op = os * 3 ^ st.oq)
    (hU : ok * 3 ^ st.orr = os * 3 ^ st.ou) :
    BothMerge d (liftState ok os st) := by
  obtain ⟨⟨hxy, hd⟩, ⟨hxyu, hdu⟩⟩ := h
  constructor
  · refine ⟨?_, by simp [liftState, hd]⟩
    simp only [liftState]
    have : 9 * ok * 3 ^ st.op = 9 * os * 3 ^ st.oq := by
      have := congrArg (fun t : ℤ => 9 * t) hL
      convert this using 1 <;> ring
    omega
  · refine ⟨?_, by simp [liftState, hdu]⟩
    simp only [liftState]
    have : 81 * ok * 3 ^ st.orr = 81 * os * 3 ^ st.ou := by
      have := congrArg (fun t : ℤ => 81 * t) hU
      convert this using 1 <;> ring
    omega

theorem bothMerge_advance_lift {d : ℤ} {ok os : ℤ} {st : State}
    (h : BothMerge d st)
    (hL : ok * 3 ^ st.op = os * 3 ^ st.oq)
    (hU : ok * 3 ^ st.orr = os * 3 ^ st.ou) :
    BothMerge d (advanceState (liftState ok os st)) :=
  bothMerge_advance (bothMerge_lift h hL hU)

/-- The actual four-arm state of class `a` at level `L`. -/
def stateOf (k s B0 a : ℤ) (L vk vs : ℕ) : State where
  x := step^[6 + vk + L] (424 + 576 * k * a)
  y := step^[5 + vs + L] (B0 + 288 * s * a)
  xu := step^[6 + vk + L] (3815 + 5184 * k * a)
  yu := step^[5 + vs + L] ((9 * B0 - 1) + 2592 * s * a)
  op := oddCount (6 + vk + L) (424 + 576 * k * a)
  oq := oddCount (5 + vs + L) (B0 + 288 * s * a)
  orr := oddCount (6 + vk + L) (3815 + 5184 * k * a)
  ou := oddCount (5 + vs + L) ((9 * B0 - 1) + 2592 * s * a)

/-- Zero child: level `L + 1` at the same class is one advance. -/
theorem stateOf_succ (k s B0 a : ℤ) (L vk vs : ℕ) :
    stateOf k s B0 a (L + 1) vk vs = advanceState (stateOf k s B0 a L vk vs) := by
  have hp : 6 + vk + (L + 1) = (6 + vk + L) + 1 := by ring
  have hq : 5 + vs + (L + 1) = (5 + vs + L) + 1 := by ring
  simp only [stateOf, advanceState, hp, hq, Function.iterate_succ_apply',
    oddCount_succ_last]

/-- Higher levels are iterated advances. -/
theorem stateOf_add (k s B0 a : ℤ) (L vk vs n : ℕ) :
    stateOf k s B0 a (L + n) vk vs = advanceState^[n] (stateOf k s B0 a L vk vs) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : L + (n + 1) = (L + n) + 1 := by ring
    rw [hL, stateOf_succ, ih, Function.iterate_succ_apply']

/-- Lift child: class `a + 2^L` at level `L` is the lift of class `a`,
given `k = 2^vk * ok`, `s = 2^vs * os`. This is the four lift formulas
with odd counts unchanged. -/
theorem stateOf_lift {k s B0 a ok os : ℤ} {L vk vs : ℕ}
    (hk : k = 2 ^ vk * ok) (hs : s = 2 ^ vs * os) :
    stateOf k s B0 (a + 2 ^ L) L vk vs
      = liftState ok os (stateOf k s B0 a L vk vs) := by
  have hpowp : (2 : ℤ) ^ (6 + vk + L) = 64 * 2 ^ vk * 2 ^ L := by
    rw [pow_add, pow_add]; norm_num
  have hpowq : (2 : ℤ) ^ (5 + vs + L) = 32 * 2 ^ vs * 2 ^ L := by
    rw [pow_add, pow_add]; norm_num
  have hx : 424 + 576 * k * (a + 2 ^ L)
      = (424 + 576 * k * a) + 2 ^ (6 + vk + L) * (9 * ok) := by
    rw [hk, hpowp]; ring
  have hy : B0 + 288 * s * (a + 2 ^ L)
      = (B0 + 288 * s * a) + 2 ^ (5 + vs + L) * (9 * os) := by
    rw [hs, hpowq]; ring
  have hxu : 3815 + 5184 * k * (a + 2 ^ L)
      = (3815 + 5184 * k * a) + 2 ^ (6 + vk + L) * (81 * ok) := by
    rw [hk, hpowp]; ring
  have hyu : (9 * B0 - 1) + 2592 * s * (a + 2 ^ L)
      = ((9 * B0 - 1) + 2592 * s * a) + 2 ^ (5 + vs + L) * (81 * os) := by
    rw [hs, hpowq]; ring
  simp only [stateOf, liftState, hx, hy, hxu, hyu,
    step_iterate_add_pow_two_mul, oddCount_add_pow_two_mul]
  congr 1 <;> ring

/-- Lower-arm coefficient of `a` at level `L`. -/
def coeff (c : ℚ) (o L : ℕ) : ℚ := 9 * c * 3 ^ o / 2 ^ L

/-- Upper-arm coefficient of `a` at level `L`. -/
def coeffUpper (c : ℚ) (o L : ℕ) : ℚ := 81 * c * 3 ^ o / 2 ^ L

/-- Lower intercept `f = x - coeff * a`. -/
def lowerIntercept (ok : ℚ) (st : State) (a : ℤ) (L : ℕ) : ℚ :=
  st.x - coeff ok st.op L * a

/-- Buyer lower intercept `g = y - coeff * a`. -/
def lowerInterceptBuyer (os : ℚ) (st : State) (a : ℤ) (L : ℕ) : ℚ :=
  st.y - coeff os st.oq L * a

/-- Upper intercept. -/
def upperIntercept (ok : ℚ) (st : State) (a : ℤ) (L : ℕ) : ℚ :=
  st.xu - coeffUpper ok st.orr L * a

/-- Buyer upper intercept. -/
def upperInterceptBuyer (os : ℚ) (st : State) (a : ℤ) (L : ℕ) : ℚ :=
  st.yu - coeffUpper os st.ou L * a

/-- Intercepts are invariant under the lift `a ↦ a + 2^L`. -/
theorem lowerIntercept_lift (ok os : ℤ) (st : State) (a : ℤ) (L : ℕ) :
    lowerIntercept ok (liftState ok os st) (a + 2 ^ L) L
      = lowerIntercept ok st a L := by
  have h2 : (2 : ℚ) ^ L ≠ 0 := by positivity
  simp only [lowerIntercept, liftState, coeff]
  push_cast
  field_simp
  ring

theorem lowerInterceptBuyer_lift (ok os : ℤ) (st : State) (a : ℤ) (L : ℕ) :
    lowerInterceptBuyer os (liftState ok os st) (a + 2 ^ L) L
      = lowerInterceptBuyer os st a L := by
  have h2 : (2 : ℚ) ^ L ≠ 0 := by positivity
  simp only [lowerInterceptBuyer, liftState, coeff]
  push_cast
  field_simp
  ring

theorem upperIntercept_lift (ok os : ℤ) (st : State) (a : ℤ) (L : ℕ) :
    upperIntercept ok (liftState ok os st) (a + 2 ^ L) L
      = upperIntercept ok st a L := by
  have h2 : (2 : ℚ) ^ L ≠ 0 := by positivity
  simp only [upperIntercept, liftState, coeffUpper]
  push_cast
  field_simp
  ring

theorem upperInterceptBuyer_lift (ok os : ℤ) (st : State) (a : ℤ) (L : ℕ) :
    upperInterceptBuyer os (liftState ok os st) (a + 2 ^ L) L
      = upperInterceptBuyer os st a L := by
  have h2 : (2 : ℚ) ^ L ≠ 0 := by positivity
  simp only [upperInterceptBuyer, liftState, coeffUpper]
  push_cast
  field_simp
  ring

/-- Intercept merge criterion, lower arm: when the coefficients agree
(`ok * 3^op = os * 3^oq`), arm equality iff intercept equality. -/
theorem lower_eq_iff_intercept {ok os : ℤ} {st : State} {a : ℤ} {L : ℕ}
    (hL : ok * 3 ^ st.op = os * 3 ^ st.oq) :
    st.x = st.y
      ↔ lowerIntercept ok st a L = lowerInterceptBuyer os st a L := by
  have hcoeff : coeff ok st.op L = coeff os st.oq L := by
    simp only [coeff]
    have hcast : (ok : ℚ) * 3 ^ st.op = os * 3 ^ st.oq := by
      exact_mod_cast hL
    rw [show (9 : ℚ) * ok * 3 ^ st.op = 9 * ((ok : ℚ) * 3 ^ st.op) by ring,
      show (9 : ℚ) * os * 3 ^ st.oq = 9 * ((os : ℚ) * 3 ^ st.oq) by ring, hcast]
  constructor
  · intro h
    simp [lowerIntercept, lowerInterceptBuyer, h, hcoeff]
  · intro h
    have hq : (st.x : ℚ) = st.y := by
      simp only [lowerIntercept, lowerInterceptBuyer, hcoeff] at h
      linarith
    exact_mod_cast hq

/-- Intercept merge criterion, upper arm. -/
theorem upper_eq_iff_intercept {ok os : ℤ} {st : State} {a : ℤ} {L : ℕ}
    (hU : ok * 3 ^ st.orr = os * 3 ^ st.ou) :
    st.xu = st.yu
      ↔ upperIntercept ok st a L = upperInterceptBuyer os st a L := by
  have hcoeff : coeffUpper ok st.orr L = coeffUpper os st.ou L := by
    simp only [coeffUpper]
    have hcast : (ok : ℚ) * 3 ^ st.orr = os * 3 ^ st.ou := by
      exact_mod_cast hU
    rw [show (81 : ℚ) * ok * 3 ^ st.orr = 81 * ((ok : ℚ) * 3 ^ st.orr) by ring,
      show (81 : ℚ) * os * 3 ^ st.ou = 81 * ((os : ℚ) * 3 ^ st.ou) by ring, hcast]
  constructor
  · intro h
    simp [upperIntercept, upperInterceptBuyer, h, hcoeff]
  · intro h
    have hq : (st.xu : ℚ) = st.yu := by
      simp only [upperIntercept, upperInterceptBuyer, hcoeff] at h
      linarith
    exact_mod_cast hq

/-- Both-merge iff the two intercept equalities and the two odd-count
differences, when both coefficients agree. -/
theorem bothMerge_iff_intercepts {d : ℤ} {ok os : ℤ} {st : State}
    {a : ℤ} {L : ℕ}
    (hL : ok * 3 ^ st.op = os * 3 ^ st.oq)
    (hU : ok * 3 ^ st.orr = os * 3 ^ st.ou) :
    BothMerge d st
      ↔ lowerIntercept ok st a L = lowerInterceptBuyer os st a L
        ∧ upperIntercept ok st a L = upperInterceptBuyer os st a L
        ∧ (st.op : ℤ) - st.oq = d
        ∧ (st.orr : ℤ) - st.ou = d := by
  constructor
  · intro h
    exact ⟨(lower_eq_iff_intercept hL).mp h.1.1,
      (upper_eq_iff_intercept hU).mp h.2.1, h.1.2, h.2.2⟩
  · intro h
    exact ⟨⟨(lower_eq_iff_intercept hL).mpr h.1, h.2.2.1⟩,
      ⟨(upper_eq_iff_intercept hU).mpr h.2.1, h.2.2.2⟩⟩

/-- Actual both-merge persistence: a both-merge at level `L` persists
at every higher level `L + n` for the same class. -/
theorem bothMerge_stateOf_add {d : ℤ} {k s B0 a : ℤ} {L vk vs n : ℕ}
    (h : BothMerge d (stateOf k s B0 a L vk vs)) :
    BothMerge d (stateOf k s B0 a (L + n) vk vs) := by
  rw [stateOf_add]
  exact bothMerge_advance_iterate h n

#print axioms iterate_add_pow_two_mul
#print axioms stateOf_lift
#print axioms stateOf_succ
#print axioms bothMerge_advance_iterate
#print axioms bothMerge_lift
#print axioms lowerIntercept_lift
#print axioms bothMerge_iff_intercepts
#print axioms bothMerge_stateOf_add

end ShieldBothContactLift
