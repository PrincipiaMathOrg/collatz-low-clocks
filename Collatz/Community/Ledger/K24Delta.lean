import Collatz.Community.Ledger.NativeUpperPathAPI
import Mathlib

/-! Exact rational displacement of a shortcut port. All filters are
one-sided rejections and require a certified interval for the other port. -/
namespace CollatzConjecture.K24Delta
open Function Finset
open NativeUpperPathAPI (Form value Match)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false

def bit (x : ℕ) := if Even x then 0 else 1
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1,x => bit x + odds d (shortcutStep x)

theorem slope (d x : ℕ) : shortcutSlope d x=3^odds d x := by
  induction d generalizing x with
  | zero => simp [shortcutSlope,odds]
  | succ d ih =>
    rw [shortcutSlope,odds,pow_add,ih]
    by_cases h : Even x <;> simp [bit,h]

theorem step (x : ℕ) :
    (2:ℚ)*shortcutStep x=3^bit x*x+bit x := by
  have h : 2*shortcutStep x=3^bit x*x+bit x := by
    by_cases hx : Even x
    · simp [bit,shortcutStep,hx]
      rw [Nat.even_iff] at hx
      omega
    · simp [bit,shortcutStep,hx]
      rw [Nat.even_iff] at hx
      omega
  exact_mod_cast h

/-- Zero-based time t, one-based odd count through step t. -/
def delta (d x : ℕ) : ℚ :=
  ∑ t ∈ range d, (2:ℚ)^t * bit (shortcutStep^[t] x) / 3^odds (t+1) x

theorem recurrence (d x : ℕ) :
    delta (d+1) x = ((bit x:ℚ)+2*delta d (shortcutStep x))/3^bit x := by
  unfold delta
  rw [sum_range_succ']
  simp only [iterate_zero_apply,pow_zero,one_mul,show odds 1 x=bit x by rw [odds,odds,add_zero]]
  rw [add_div,add_comm,mul_sum,sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [iterate_succ_apply,odds,pow_add,pow_succ]
  ring

theorem normalized (d x : ℕ) :
    (2:ℚ)^d * (shortcutStep^[d] x : ℚ) / 3^odds d x = (x:ℚ) + delta d x := by
  induction d generalizing x with
  | zero => simp [delta,odds]
  | succ d ih =>
    rw [iterate_succ_apply,odds,pow_add,pow_succ,recurrence]
    have h := ih (shortcutStep x)
    calc
      _ = 2*((2:ℚ)^d * (shortcutStep^[d] (shortcutStep x):ℚ) /
            3^odds d (shortcutStep x))/3^bit x := by ring
      _ = _ := by rw [h,mul_add,step];field_simp;ring

theorem nonnegative (d x : ℕ) : 0≤delta d x :=
  sum_nonneg fun _ _ => by positivity

theorem tail_bound (d x : ℕ) : delta d x ≤ (2:ℚ)^d/6 := by
  induction d generalizing x with
  | zero => simp [delta]
  | succ d ih =>
    have h := ih (shortcutStep x)
    rw [recurrence,pow_succ]
    by_cases b : Even x
    · simp [bit,b]
      linarith
    · cases d with
      | zero => norm_num [delta,bit,b]
      | succ d =>
        simp only [bit,b,ite_false,Nat.cast_one,pow_one]
        have two : (2:ℚ) ≤ 2^(d+1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
        linarith

theorem tail_sharp (d : ℕ) : delta (d+1) (2^d) = (2:ℚ)^(d+1)/6 := by
  induction d with
  | zero => norm_num [delta,bit,Nat.even_iff,odds]
  | succ d ih =>
    rw [recurrence,show (2:ℕ)^(d+1)=2*2^d by rw [pow_succ']]
    have e : Even (2*2^d:ℕ) := even_two_mul _
    have t : shortcutStep (2*2^d)=2^d := by simp [shortcutStep]
    rw [t,ih,bit,ite_eq_left e]
    push_cast
    ring


/-- Adding an exact multiple of the dyadic period keeps the slope. -/
theorem slope_shift (p a t : ℕ) :
    shortcutSlope p (a+2^p*t)=shortcutSlope p a := by
  have e:=shortcutIterate_add_pow p a (t+1)
  rw [mul_add,←add_assoc,shortcutIterate_add_pow p (a+2^p*t) 1,mul_one] at e
  rw [shortcutIterate_add_pow p a t,mul_add,mul_one] at e
  omega

theorem slope_add (p d a : ℕ) :
    shortcutSlope (p+d) a = shortcutSlope p a * shortcutSlope d (shortcutStep^[p] a) := by
  induction p generalizing a with
  | zero => simp [shortcutSlope]
  | succ p ih =>
    rw [Nat.succ_add,shortcutSlope,ih,shortcutSlope,iterate_succ_apply,mul_assoc]

def k0 (p q a : ℕ) := q+odds p a
def seed (p q a r : ℕ) := shortcutStep^[p] a+3^k0 p q a*r
def grade (p q a r d : ℕ) := k0 p q a+odds d (seed p q a r)

theorem root_value {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r : ℕ) :
    shortcutStep^[f.e] (value f r) = seed f.e q f.a r := by
  rw [value,hs,mul_assoc,shortcutIterate_add_pow,slope,seed,k0,pow_add]
  ring

theorem root_slope {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r : ℕ) :
    shortcutSlope f.e (value f r) = 3^odds f.e f.a := by
  rw [value,hs,mul_assoc,slope_shift,slope]

def intercept (r d : ℕ) (f : Form) := shortcutStep^[f.e+d] (value f r)
def coeff (r d : ℕ) (f : Form) :=
  shortcutSlope (f.e+d) (value f r) * (f.s*2^d/2^(f.e+d))

theorem intercept_eq {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r d : ℕ) :
    intercept r d f=shortcutStep^[d] (seed f.e q f.a r) := by
  rw [intercept,add_comm f.e d,iterate_add_apply,root_value hs]

theorem coeff_eq {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r d : ℕ) :
    coeff r d f=3^grade f.e q f.a r d := by
  have w : f.s*2^d=2^(f.e+d)*3^q := by rw [hs,pow_add];ring
  rw [coeff,w,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),slope_add,root_slope hs,
    root_value hs,slope,grade,k0,pow_add,pow_add]
  ring

def C (base : ℚ) (r d : ℕ) (f : Form) : ℚ :=
  2^d * (intercept r d f : ℚ) / coeff r d f - r - base

theorem same {r d : ℕ} {f g : Form} (h : Match r d f g) (base : ℚ) :
    C base r d f=C base r d g := by
  have u : intercept r d f=intercept r d g := h.2.2.1
  have v : coeff r d f=coeff r d g := h.2.2.2
  rw [C,C,u,v]

def dev (base : ℚ) (f : Form) : ℚ := (f.a:ℚ)/f.s - base
def first (f : Form) : ℚ := delta f.e f.a/f.s
def rest (f : Form) (q r d : ℕ) : ℚ :=
  delta d (seed f.e q f.a r)/3^k0 f.e q f.a
def radius (k d : ℕ) : ℚ := 2^d/(6*3^k)

theorem first_eq {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) :
    (shortcutStep^[f.e] f.a:ℚ)/3^k0 f.e q f.a = (f.a:ℚ)/f.s + first f := by
  rw [first,←add_div,←normalized,hs,k0,pow_add]
  push_cast
  field_simp

theorem displacement {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q)
    (base : ℚ) (r d : ℕ) :
    C base r d f=dev base f + first f + rest f q r d := by
  rw [C,intercept_eq hs,coeff_eq hs,grade]
  push_cast
  rw [pow_add,mul_comm ((3:ℚ)^k0 f.e q f.a),←div_div]
  rw [normalized,rest,dev,add_div]
  have h : (seed f.e q f.a r:ℚ)/3^k0 f.e q f.a =
      (f.a:ℚ)/f.s+first f+r := by
    rw [←first_eq hs,seed]
    push_cast
    field_simp
  rw [h]
  ring


theorem width {d : ℕ} (hd : 0<d) (k : ℕ) :
    radius k d = (2:ℚ)^(d-1)/3^(k+1) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [radius,pow_succ,Nat.succ_sub_one,pow_succ]
    ring

theorem interval {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q)
    (base : ℚ) (r d : ℕ) :
    dev base f + first f ≤ C base r d f ∧
    C base r d f ≤ dev base f + first f + radius (k0 f.e q f.a) d := by
  rw [displacement hs]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (nonnegative _ _) (by positivity))
  · apply add_le_add_right
    rw [rest,radius,←div_div]
    exact div_le_div_of_nonneg_right (tail_bound _ _) (by positivity)

theorem reject_high {f h : Form} {q r d : ℕ} {base hi : ℚ}
    (hs : f.s=2^f.e*3^q) (upper : C base r d h≤hi)
    (cut : hi<dev base f + first f) : ¬Match r d f h := by
  intro m
  have low := (interval hs base r d).1
  rw [same m base] at low
  exact (not_lt_of_ge (low.trans upper)) cut

theorem reject_low {f h : Form} {q r d : ℕ} {base lo : ℚ}
    (hs : f.s=2^f.e*3^q) (hd : 0<d) (lower : lo≤C base r d h)
    (cut : dev base f + first f + (2:ℚ)^(d-1)/3^(k0 f.e q f.a+1)<lo) :
    ¬Match r d f h := by
  intro m
  have high := (interval hs base r d).2
  rw [same m base,width hd] at high
  exact (not_lt_of_ge (lower.trans high)) cut


/-- The unsplit word uses the same exponent convention, with the
numerator term at the zero-based location of each odd update. -/
theorem word_formula {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q)
    (base : ℚ) (r d : ℕ) :
    C base r d f=dev base f + delta (f.e+d) (value f r)/f.s := by
  have w : f.s*2^d=2^(f.e+d)*3^q := by rw [hs,pow_add];ring
  have e : coeff r d f = 3^odds (f.e+d) (value f r) * 3^q := by
    rw [coeff,w,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),slope]
  rw [C,e,intercept,dev]
  have h := normalized (f.e+d) (value f r)
  rw [show delta (f.e+d) (value f r) =
    (2:ℚ)^(f.e+d) * (shortcutStep^[f.e+d] (value f r):ℚ) /
      3^odds (f.e+d) (value f r) - value f r by rw [h];ring]
  unfold value
  rw [hs]
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem split_word {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r d : ℕ) :
    delta (f.e+d) (value f r)/f.s = first f + rest f q r d := by
  have e := word_formula hs 0 r d
  rw [displacement hs,add_assoc] at e
  exact (add_left_cancel e).symm

/-- Re-use the interval at any intermediate clock. The starting point
here is the actual value on the chosen address, with no residue hypothesis. -/
theorem narrowed {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q)
    (base : ℚ) (r h t : ℕ) :
    C base r h f ≤ C base r (h+t) f ∧
    C base r (h+t) f ≤ C base r h f +
      (2:ℚ)^h * radius (q+odds (f.e+h) (value f r)) t := by
  let a := value f r
  let p := f.e+h
  let z := shortcutStep^[p] a
  let k := q+odds p a
  have scale : (f.s:ℚ)=(2:ℚ)^f.e * (3:ℚ)^q := by exact_mod_cast hs
  have part (j : ℕ) :
      C base r j f = ((2:ℚ)^(f.e+j) * (shortcutStep^[f.e+j] a:ℚ) /
        3^odds (f.e+j) a)/f.s-r-base := by
    rw [word_formula hs,normalized,dev,add_div]
    have pos : (f.s:ℚ)≠0 := by rw [scale]; positivity
    unfold a value
    push_cast
    field_simp
    ring
  have axes : C base r h f=(2:ℚ)^h * z/3^k - r - base := by
    rw [part,scale]
    unfold k z p
    rw [pow_add,pow_add (3:ℚ) q]
    field_simp
  have combine : C base r (h+t) f =
      C base r h f + (2:ℚ)^h*(delta t z/3^k) := by
    rw [part,axes,scale]
    have s : (3:ℚ)^odds (f.e+(h+t)) a =
        3^odds p a * 3^odds t z := by
      have eq := slope_add p t a
      rw [slope,slope,slope] at eq
      rw [←add_assoc]
      exact_mod_cast eq
    rw [s,←add_assoc f.e h t,add_comm (f.e+h) t,iterate_add_apply]
    change 2^(t+p) * (shortcutStep^[t] z:ℚ) / _ / _ - _ - _ = _
    have norm := normalized t z
    rw [show delta t z = (2:ℚ)^t * (shortcutStep^[t] z:ℚ)/3^odds t z - z
      by rw [norm];ring]
    unfold k p
    rw [pow_add,pow_add (2:ℚ) f.e,pow_add (3:ℚ) q]
    field_simp
    ring
  rw [combine]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (div_nonneg (nonnegative _ _) (by positivity)))
  · apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [radius,←div_div]
    exact div_le_div_of_nonneg_right (tail_bound _ _) (by positivity)


/-- The centre computed at h uses only the low h bits, including when
the final address r is larger than that residue. -/
theorem periodic {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q)
    (base : ℚ) (r h v : ℕ) :
    C base (r+2^h*v) h f=C base r h f ∧
    coeff (r+2^h*v) h f=coeff r h f := by
  have w : f.s*2^h=2^(f.e+h)*3^q := by rw [hs,pow_add];ring
  have val : value f (r+2^h*v)=value f r + 2^(f.e+h)*(3^q*v) := by
    rw [value,value,hs,pow_add];ring
  have e : coeff (r+2^h*v) h f=coeff r h f := by
    rw [coeff,coeff,val,slope_shift]
  have tr : intercept (r+2^h*v) h f=intercept r h f + coeff r h f*v := by
    rw [intercept,intercept,coeff,val,shortcutIterate_add_pow,w,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),mul_assoc]
  refine ⟨?_,e⟩
  have pos : (coeff r h f:ℚ)≠0 := by rw [coeff_eq hs];positivity
  rw [C,C,tr,e]
  push_cast
  field_simp
  ring

theorem prefix_filter {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q)
    (base : ℚ) (r h t : ℕ) :
    C base (r%2^h) h f ≤ C base r (h+t) f ∧
    C base r (h+t) f ≤ C base (r%2^h) h f +
      (2:ℚ)^(h+t)/(6*coeff (r%2^h) h f) := by
  have e:=periodic hs base (r%2^h) h (r/2^h)
  rw [Nat.mod_add_div] at e
  have a : coeff r h f=3^(q+odds (f.e+h) (value f r)) := by
    have w : f.s*2^h=2^(f.e+h)*3^q := by rw [hs,pow_add];ring
    rw [coeff,w,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),slope,pow_add,mul_comm]
  rw [←e.1,←e.2,a,pow_add (2:ℚ) h]
  push_cast
  simpa only [radius,←mul_div_assoc] using narrowed hs base r h t

#print axioms word_formula
#print axioms split_word
#print axioms tail_sharp
#print axioms reject_high
#print axioms reject_low
#print axioms prefix_filter
end CollatzConjecture.K24Delta
