import Mathlib

/-!
# Consecutive changes of inverse Collatz words

At the window starting at position i and ending at i+L, let r count the
inverse odd letters strictly before it.  Write d = M-r and E = H+L+i.
For a pair of words agreeing outside this window, z is the signed difference
of their local affine constants and t is the signed difference of their
lifts divided by 3^r.  All powers below live in the integers.
-/

namespace CollatzConjecture.FitsWindowDeterminant

/-- Arithmetic data of a nontrivial change, with d trits left before
the original cutoff and h additional odd steps. -/
structure Window (E L h d : ℕ) (z t : ℤ) : Prop where
  changed : z ≠ 0
  smallZ : |z| < 3 ^ L
  smallT : |t| < 3 ^ d
  congr : (3 : ℤ) ^ (d + h) ∣ 2 ^ E * t - z

private theorem vanish {a b : ℤ} (hd : a ∣ b) (hs : |b| < a) : b = 0 :=
  abs_eq_zero.mp <| Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hs
    ((dvd_abs _ _).mpr hd)

theorem Window.nonzero {E L h d : ℕ} {z t : ℤ}
    (w : Window E L h d z t) (gap : L ≤ h) : t ≠ 0 := by
  intro ht
  have hd := w.congr
  rw [ht, mul_zero, zero_sub, dvd_neg] at hd
  exact w.changed (vanish hd (w.smallZ.trans_le
    (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 3) (by omega))))

/-- The adjacent determinant is divisible by a larger number than its
absolute value.  The previous d can exceed the next one by at most one. -/
theorem adjacent {E L h d e : ℕ} {z t u v : ℤ} (gap : L + 2 ≤ h)
    (step : e ≤ d ∧ d ≤ e + 1) (a : Window E L h d z t)
    (b : Window (E+1) L h e u v) : 2 * z * v = u * t := by
  have ha : (3 : ℤ) ^ (e+h) ∣ 2 ^ E * t - z :=
    (pow_dvd_pow _ (Nat.add_le_add_right step.1 h)).trans a.congr
  have hd : (3 : ℤ) ^ (e+h) ∣ 2 * z * v - u * t := by
    rw [show 2 * z * v - u * t =
      (2 ^ (E+1) * v - u) * t - (2 ^ E * t - z) * (2 * v) by
        rw [pow_succ]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left b.congr _) (dvd_mul_of_dvd_left ha _)
  apply sub_eq_zero.mp
  apply vanish hd
  have ht : |t| < 3 ^ e * 3 := by
    rw [← pow_succ]
    exact a.smallT.trans_le (pow_le_pow_right₀ (by decide) step.2)
  calc
    _ ≤ |2 * z * v| + |u * t| := abs_sub _ _
    _ < 2 * 3 ^ L * 3 ^ e + 3 ^ L * (3 ^ e * 3) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
      exact add_lt_add
        (mul_lt_mul_of_nonneg_of_pos (mul_lt_mul_of_pos_left a.smallZ (by decide))
          b.smallT.le (by positivity) (by positivity))
        (mul_lt_mul_of_nonneg_of_pos b.smallZ ht.le (abs_nonneg _) (by positivity))
    _ = 3 ^ e * 3 ^ L * 5 := by ring
    _ ≤ 3 ^ (e + (L + 2)) := by
      rw [pow_add, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by decide : (5 : ℤ) ≤ 3 ^ 2) (by positivity)
    _ ≤ 3 ^ (e + h) := pow_le_pow_right₀ (by decide) (by omega)

/-- The endpoint identity follows by cancellation of the intermediate
signed lift differences. No division in a finite ring is needed. -/
theorem propagate {E L h : ℕ} {d : ℕ → ℕ} {z t : ℕ → ℤ}
    (gap : L + 2 ≤ h) (n : ℕ)
    (step : ∀ i < n, d (i+1) ≤ d i ∧ d i ≤ d (i+1) + 1)
    (w : ∀ i ≤ n, Window (E+i) L h (d i) (z i) (t i)) :
    z n * t 0 = 2 ^ n * z 0 * t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq := ih (fun i hi => step i (by omega)) (fun i hi => w i (by omega))
    have last := adjacent gap (step n (by omega)) (w n (by omega)) (w (n+1) (by omega))
    apply mul_right_cancel₀ ((w n (by omega)).nonzero (by omega))
    calc
      _ = (z (n+1) * t n) * t 0 := by ring
      _ = 2 * (z n * t 0) * t (n+1) := by rw [← last]; ring
      _ = _ := by rw [eq, pow_succ]; ring

/-- Move the possible binary factors of z to the other side using only
the upper bound y on their multiplicity. -/
private theorem shift {k y : ℕ} {z t : ℤ} (hy : ¬ (2 : ℤ) ^ y ∣ z)
    (hd : (2 : ℤ) ^ k ∣ z * t) : (2 : ℤ) ^ k ∣ 2 ^ y * t := by
  induction y generalizing z t with
  | zero => simp at hy
  | succ y ih =>
    by_cases he : (2 : ℤ) ∣ z
    · obtain ⟨u, rfl⟩ := he
      rw [pow_succ, mul_assoc]
      apply ih (z := u)
      · intro hu
        apply hy
        rw [pow_succ']
        exact mul_dvd_mul_left _ hu
      · rwa [mul_left_comm, ← mul_assoc]
    · exact dvd_mul_of_dvd_right (Int.prime_two.pow_dvd_of_dvd_mul_left _ he hd) _

/-- If both end windows can be changed using just x and y letters, then
the loss of x+y binary digits must compensate the size of the lift.
Here Q = n+L and the result is the logarithm-free strict inequality
Q - M log₂(3) < x+y. -/
theorem endBound {E L h M n x y : ℕ} {d : ℕ → ℕ} {z t : ℕ → ℤ}
    (gap : L + 2 ≤ h) (start : d 0 = M)
    (step : ∀ i < n, d (i+1) ≤ d i ∧ d i ≤ d (i+1) + 1)
    (w : ∀ i ≤ n, Window (E+i) L h (d i) (z i) (t i))
    (left : (2 : ℤ) ^ (L-x) ∣ z 0) (right : ¬ (2 : ℤ) ^ y ∣ z n) :
    (2 : ℤ) ^ (n+L) < 2 ^ (x+y) * 3 ^ M := by
  have hd : (2 : ℤ) ^ (n + (L-x)) ∣ z n * t 0 := by
    rw [propagate gap n step w, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ left) _
  have hb : (2 : ℤ) ^ (n+L) ∣ 2 ^ (x+y) * t 0 := by
    rw [pow_add 2 x y, mul_assoc]
    refine (pow_dvd_pow (2 : ℤ) (show n+L ≤ x + (n + (L-x)) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (shift right hd)
  have first := w 0 (Nat.zero_le _)
  have ht := first.smallT
  rw [start] at ht
  have hn : t 0 ≠ 0 := first.nonzero (by omega)
  calc
    _ ≤ |2 ^ (x+y) * t 0| := Int.le_of_dvd
      (abs_pos.mpr (mul_ne_zero (by positivity) hn)) ((dvd_abs _ _).mpr hb)
    _ = 2 ^ (x+y) * |t 0| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (x+y))]
    _ < _ := mul_lt_mul_of_pos_left ht (by positivity)


/-! ## Affine constants and pairs of inverse words -/

/-- Read from the target in inverse order, with false = D and true = I.
The action is (2^length · input - offset)/3^(count true). -/
def offset : List Bool → ℤ
  | [] => 0
  | false :: w => offset w
  | true :: w => 2 ^ w.length + 3 * offset w

theorem offset_append (p q : List Bool) :
    offset (p ++ q) = 2 ^ q.length * offset p + 3 ^ p.count true * offset q := by
  induction p with
  | nil => simp [offset]
  | cons a p ih =>
    cases a
    · simp [offset, ih]
    · simp [offset, ih, pow_succ, pow_add]
      ring

theorem offset_bounds (w : List Bool) :
    0 ≤ offset w ∧ offset w + 2 ^ w.length ≤ 3 ^ w.length := by
  induction w with
  | nil => simp [offset]
  | cons a w ih =>
    cases a <;> simp only [offset, List.length_cons, pow_succ]
    · exact ⟨ih.1, by linarith [ih.1, ih.2, show (0 : ℤ) ≤ 2 ^ w.length by positivity]⟩
    · exact ⟨by linarith [ih.1, show (0 : ℤ) ≤ 2 ^ w.length by positivity],
        by linarith [ih.2]⟩

private theorem odd_three_pow (n : ℕ) : ¬ (2 : ℤ) ∣ 3 ^ n :=
  fun h => (by decide : ¬ (2 : ℤ) ∣ 3) (Int.prime_two.dvd_of_dvd_pow h)

/-- The last letter of a nonempty word is detected by the parity of
the affine constant. -/
private theorem last_letter (p : List Bool) (b : Bool) :
    (2 : ℤ) ∣ offset (p ++ [b]) ↔ b = false := by
  cases b
  · simp [offset_append, offset]
  · simp only [offset_append, offset, List.length_singleton, pow_one, List.length_nil,
      pow_zero, mul_zero, add_zero, mul_one]
    rw [dvd_add_right (dvd_mul_right _ _)]
    simp [odd_three_pow]

/-- At fixed length and fixed number of odd letters, the affine constant
modulo 2^length determines the word. -/
theorem offset_unique {p q : List Bool}
    (leq : p.length = q.length) (ceq : p.count true = q.count true)
    (hd : (2 : ℤ) ^ p.length ∣ offset p - offset q) : p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil => simpa using leq.symm
  | append_singleton p a ih =>
    cases q using List.reverseRecOn with
    | nil => simp at leq
    | append_singleton q b =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at leq
      rw [List.length_append, List.length_singleton, pow_succ'] at hd
      have hd2 := (dvd_mul_right _ _).trans hd
      have same : a = b := by
        have iff : a = false ↔ b = false := by
          rw [← last_letter p, ← last_letter q]
          exact ⟨fun h => (dvd_sub_right h).mp hd2, fun h => (dvd_sub_left h).mp hd2⟩
        cases a <;> cases b <;> simp_all
      subst b
      simp only [List.count_append, Nat.add_right_cancel_iff] at ceq
      rw [offset_append, offset_append, ceq, List.length_singleton, pow_one,
          add_sub_add_right_eq_sub, ← mul_sub] at hd
      have eq := ih leq ceq ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hd)
      rw [eq]

private theorem left_factors {p q : List Bool} {x : ℕ}
    (ceq : p.count true = q.count true) (tail : p.drop x = q.drop x) :
    (2 : ℤ) ^ (p.length - x) ∣ offset p - offset q := by
  have cp := congrArg (List.count true) (List.take_append_drop x p)
  have cq := congrArg (List.count true) (List.take_append_drop x q)
  rw [List.count_append, tail] at cp
  rw [List.count_append] at cq
  have ct : (p.take x).count true = (q.take x).count true := by omega
  have ep := congrArg offset (List.take_append_drop x p)
  have eq := congrArg offset (List.take_append_drop x q)
  rw [offset_append] at ep eq
  rw [← ep, ← eq, ct, ← tail, add_sub_add_right_eq_sub, ← mul_sub, List.length_drop]
  exact dvd_mul_right _ _

private theorem right_factors {p q : List Bool} {y : ℕ}
    (leq : p.length = q.length) (ceq : p.count true = q.count true)
    (diff : p ≠ q) (head : p.take (p.length-y) = q.take (p.length-y)) :
    ¬ (2 : ℤ) ^ y ∣ offset p - offset q := by
  let k := p.length - y
  have cp := congrArg (List.count true) (List.take_append_drop k p)
  have cq := congrArg (List.count true) (List.take_append_drop k q)
  change p.take k = q.take k at head
  rw [List.count_append, head] at cp
  rw [List.count_append] at cq
  have ct : (p.drop k).count true = (q.drop k).count true := by omega
  have lt : (p.drop k).length = (q.drop k).length := by simp [leq]
  have ep := congrArg offset (List.take_append_drop k p)
  have eq := congrArg offset (List.take_append_drop k q)
  rw [offset_append] at ep eq
  intro hd
  rw [← ep, ← eq, head, lt, add_sub_add_left_eq_sub, ← mul_sub] at hd
  have hd' := Int.prime_two.pow_dvd_of_dvd_mul_left _ (odd_three_pow _) hd
  have eqtail := offset_unique lt ct ((pow_dvd_pow _
    (show (p.drop k).length ≤ y by rw [List.length_drop]; unfold k; omega)).trans hd')
  apply diff
  calc
    p = p.take k ++ p.drop k := (List.take_append_drop _ _).symm
    _ = q := by rw [head, eqtail, List.take_append_drop]

/-- The whole-word divisibility test on an actual bounded lift.
For a retained word there are M+h inverse odd letters. -/
def Allowed (H M h : ℕ) (w : List Bool) : Prop :=
  ∃ u : ℤ, 0 < u ∧ u < 3 ^ M ∧
    (3 : ℤ) ^ (M+h) ∣ 2 ^ w.length * (2 ^ H * u - 1) - offset w

private theorem cancelTwos {a b : ℕ} {u : ℤ}
    (hd : (3 : ℤ) ^ a ∣ 2 ^ b * u) : (3 : ℤ) ^ a ∣ u :=
  Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) hd

/-- Read a legal inverse path from x to y. D doubles, I takes (2x-1)/3
only when the result is integral. -/
inductive Runs : List Bool → ℤ → ℤ → Prop
  | nil (x) : Runs [] x x
  | double {w x y} : Runs w (2*x) y → Runs (false :: w) x y
  | inverseOdd {w x u y} : 2*x - 1 = 3*u → Runs w u y → Runs (true :: w) x y

theorem Runs.formula {w : List Bool} {x y : ℤ} (path : Runs w x y) :
    2 ^ w.length * x - offset w = 3 ^ w.count true * y := by
  induction path with
  | nil => simp [offset]
  | double _ ih =>
    simp only [List.length_cons, List.count_cons, offset, pow_succ]
    simp
    linear_combination ih
  | @inverseOdd w x u y edge _ ih =>
    simp only [List.length_cons, List.count_cons_self, offset, pow_succ]
    linear_combination 2 ^ w.length * edge + 3 * ih

/-- Every legal path with M+h inverse odd steps from an actual bounded
lift satisfies the whole-word test. -/
theorem Runs.allowed {H M h : ℕ} {w : List Bool} {u y : ℤ}
    (path : Runs w (2 ^ H * u - 1) y) (hc : w.count true = M+h)
    (hu : 0 < u) (hu' : u < 3 ^ M) : Allowed H M h w := by
  refine ⟨u, hu, hu', y, ?_⟩
  rw [← hc]
  exact path.formula

private theorem prefix_divides {p q : List Bool} {x y : ℤ} (path : Runs (p ++ q) x y) :
    (3 : ℤ) ^ p.count true ∣ 2 ^ p.length * x - offset p := by
  apply cancelTwos (b := q.length)
  have h := path.formula
  rw [List.length_append, List.count_append, offset_append, pow_add, pow_add] at h
  refine ⟨offset q + 3 ^ q.count true * y, ?_⟩
  linear_combination h

/-- The prefix through the M-th odd step determines a lift uniquely,
even if the subsequent paths differ. -/
theorem lift_unique {H M : ℕ} {p q r : List Bool} {u v y z : ℤ}
    (hc : M ≤ p.count true)
    (hu : 0 < u) (hu' : u < 3 ^ M) (hv : 0 < v) (hv' : v < 3 ^ M)
    (a : Runs (p ++ q) (2 ^ H * u - 1) y) (b : Runs (p ++ r) (2 ^ H * v - 1) z) :
    u = v := by
  apply sub_eq_zero.mp
  apply vanish (a := (3 : ℤ) ^ M) _ (by rw [abs_lt]; omega)
  apply (pow_dvd_pow (3 : ℤ) hc).trans
  apply cancelTwos (b := H+p.length)
  have hd := dvd_sub (prefix_divides a) (prefix_divides b)
  convert hd using 1
  rw [pow_add]
  ring

private theorem scale {M h E r L : ℕ} {z v : ℤ}
    (hr : r ≤ M) (hz : z ≠ 0) (hs : |z| < 3 ^ L) (hv : |v| < 3 ^ M)
    (hd : (3 : ℤ) ^ (M+h) ∣ 2 ^ E * v - 3 ^ r * z) :
    ∃ t, Window E L h (M-r) z t := by
  have dv : (3 : ℤ) ^ r ∣ v := by
    apply cancelTwos (b := E)
    exact (dvd_sub_left (dvd_mul_right _ z)).mp
      ((pow_dvd_pow _ (show r ≤ M+h by omega)).trans hd)
  obtain ⟨t, rfl⟩ := dv
  refine ⟨t, hz, hs, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ r)] at hv
    apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℤ) ≤ 3 ^ r)
    rwa [← pow_add, Nat.add_sub_of_le hr]
  · rw [mul_left_comm, ← mul_sub] at hd
    apply (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ r ≠ 0)).mp
    rwa [← pow_add, show r + (M-r+h) = M+h by omega]

/-- One change in a word yields a signed window. The exterior may have
arbitrary length. All the lift information comes from Allowed. -/
theorem change_window {H M h : ℕ} {p m a s : List Bool}
    (hr : p.count true ≤ M)
    (base : Allowed H M h (p ++ m ++ s))
    (alt : Allowed H M h (p ++ a ++ s))
    (leq : m.length = a.length) (ceq : m.count true = a.count true)
    (diff : m ≠ a) :
    ∃ t, Window (H + p.length + m.length) m.length h (M - p.count true)
      (offset m - offset a) t := by
  obtain ⟨u, hu, hu', du⟩ := base
  obtain ⟨v, hv, hv', dv⟩ := alt
  apply scale (v := u-v) hr
  · intro hz
    exact diff (offset_unique leq ceq (hz.symm ▸ dvd_zero _))
  · have ma := offset_bounds m
    have aa := offset_bounds a
    rw [← leq] at aa
    have pos := show (0 : ℤ) < 2 ^ m.length by positivity
    rw [abs_lt]
    constructor <;> linarith [ma.1, ma.2, aa.1, aa.2]
  · rw [abs_lt]
    omega
  · apply cancelTwos (b := s.length)
    have hd := dvd_sub du dv
    simp only [List.length_append, offset_append, List.count_append, ← leq, ← ceq,
      pow_add] at hd ⊢
    convert hd using 1
    ring

/-- The L successive letters starting at position i. -/
def block (w : List Bool) (i L : ℕ) := (w.drop i).take L

/-- A distinct block of the same length and odd count can replace the
indicated window while preserving the whole-word test. -/
structure Change (H M h L : ℕ) (w : List Bool) (i : ℕ) (a : List Bool) : Prop where
  len : (block w i L).length = a.length
  count : (block w i L).count true = a.count true
  diff : block w i L ≠ a
  alt : Allowed H M h (w.take i ++ a ++ (w.drop i).drop L)

/-- A whole-word form of the endpoint obstruction, with no input
congruences or size bounds on differences. Slide the L-letter window
from 0 through n, so the prefix ends at Q = n+L.  The two end changes
are confined to the first x and last y letters of that prefix. -/
theorem wordBound {H M h L n x y : ℕ} {w : List Bool} {a : ℕ → List Bool}
    (gap : L + 2 ≤ h) (len : n + L ≤ w.length)
    (count : (w.take (n+L)).count true ≤ M)
    (base : Allowed H M h w)
    (changes : ∀ i ≤ n, Change H M h L w i (a i))
    (left : (block w 0 L).drop x = (a 0).drop x)
    (right : (block w n L).take (L-y) = (a n).take (L-y)) :
    (2 : ℤ) ^ (n+L) < 2 ^ (x+y) * 3 ^ M := by
  let d := fun i => M - (w.take i).count true
  let z := fun i => offset (block w i L) - offset (a i)
  have bl : ∀ i ≤ n, (block w i L).length = L := by
    intro i hi
    rw [block, List.length_take, List.length_drop, min_eq_left (by omega)]
  have ws : ∀ i ≤ n, ∃ t, Window (H+L+i) L h (d i) (z i) t := by
    intro i hi
    have c := changes i hi
    have hr : (w.take i).count true ≤ M := by
      have ct := count
      rw [show n+L = i + (n+L-i) by omega, List.take_add, List.count_append] at ct
      omega
    have hb : Allowed H M h (w.take i ++ block w i L ++ (w.drop i).drop L) := by
      rw [block, List.append_assoc, List.take_append_drop, List.take_append_drop]
      exact base
    have hw := change_window hr hb c.alt c.len c.count c.diff
    rw [bl i hi, List.length_take, min_eq_left (by omega : i ≤ w.length),
      show H + i + L = H + L + i by omega] at hw
    exact hw
  choose! t ht using ws
  apply endBound (n := n) (d := d) (t := t) (z := z) gap (by simp [d]) _ ht
  · have first := changes 0 (Nat.zero_le _)
    simpa only [bl 0 (Nat.zero_le _)] using left_factors first.count left
  · have last := changes n (le_refl _)
    apply right_factors last.len last.count last.diff
    rwa [bl n (le_refl _)]
  · intro i hi
    unfold d
    rw [List.take_succ_eq_append_getElem (by omega : i < w.length), List.count_append,
      List.count_singleton]
    split <;> omega

#print axioms endBound
#print axioms wordBound
#print axioms Runs.allowed
#print axioms lift_unique

end CollatzConjecture.FitsWindowDeterminant
