import Collatz.Ledger.ATGExcursionEdges

/-!
# Actual crossing price of the adaptive ternary resolution

The two integer estimates below keep the additive part of a shortcut
trajectory. The cheaper of two signed paths then achieves the exact
upper envelope used by the excursion calculation.
-/

namespace CollatzConjecture.ATGExcursionPrice

open ATGExcursionEdges

theorem trajectory (t x : ℕ) :
    let p := shortcutOddCount t x
    let y := shortcutStep^[t] x
    3^p*x ≤ 2^t*y ∧ 2^t*(y+1) ≤ 3^p*(x+2^(t-p)) := by
  induction t generalizing x with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    let z := shortcutStep x
    let p := shortcutOddCount t z
    let y := shortcutStep^[t] z
    obtain ⟨hl,hu⟩ := ih z
    have hp : p ≤ t := shortcutOddCount_le _ _
    change 3^p*z ≤ 2^t*y at hl
    change 2^t*(y+1) ≤ 3^p*(z+2^(t-p)) at hu
    simp only [Function.iterate_succ_apply, shortcutOddCount]
    by_cases he : Even x
    · have hz : 2*z = x := by
        unfold z
        rw [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      rw [ite_eq_left he, Nat.add_zero]
      change 3^p*x ≤ 2^(t+1)*y ∧ 2^(t+1)*(y+1) ≤ 3^p*(x+2^(t+1-p))
      rw [show t+1-p = t-p+1 by omega, pow_succ, pow_succ]
      constructor
      · calc
          _ = 2*(3^p*z) := by rw [← hz]; ring
          _ ≤ 2*(2^t*y) := Nat.mul_le_mul_left _ hl
          _ = _ := by ring
      · calc
          _ = 2*(2^t*(y+1)) := by ring
          _ ≤ 2*(3^p*(z+2^(t-p))) := Nat.mul_le_mul_left _ hu
          _ = _ := by rw [← hz]; ring
    · have hz : 2*z = 3*x+1 := by
        unfold z
        rw [shortcutStep, ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      rw [ite_eq_right he]
      change 3^(p+1)*x ≤ 2^(t+1)*y ∧ 2^(t+1)*(y+1) ≤ 3^(p+1)*(x+2^(t+1-(p+1)))
      rw [Nat.add_sub_add_right, pow_succ, pow_succ]
      constructor
      · calc
          _ = 3^p*(3*x) := by ring
          _ ≤ 3^p*(2*z) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*(3^p*z) := by ring
          _ ≤ 2*(2^t*y) := Nat.mul_le_mul_left _ hl
          _ = _ := by ring
      · calc
          _ = 2*(2^t*(y+1)) := by ring
          _ ≤ 2*(3^p*(z+2^(t-p))) := Nat.mul_le_mul_left _ hu
          _ = 3^p*(2*z+2*2^(t-p)) := by ring
          _ ≤ 3^p*(3*(x+2^(t-p))) := by
            have h : 0 < (2:ℕ)^(t-p) := by positivity
            exact Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring

theorem half_grade (p : ℕ) : 2*3^p ≤ 2^p*3*3^(p/2) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    match p with
    | 0 => decide
    | 1 => decide
    | p+2 =>
      have h := ih p (by omega)
      rw [show (p+2)/2 = p/2+1 by omega, pow_add, pow_add, pow_succ]
      calc
        _ = 9*(2*3^p) := by ring
        _ ≤ 9*(2^p*3*3^(p/2)) := Nat.mul_le_mul_left _ h
        _ ≤ 12*(2^p*3*3^(p/2)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

theorem slack {p t : ℕ} (hp : p ≤ t) :
    3^p*(1+2^(t-p)) ≤ 2^t * (3*3^(p/2)) := by
  have h : 0 < (2:ℕ)^(t-p) := by positivity
  calc
    _ ≤ 3^p*(2*2^(t-p)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*3^p)*2^(t-p) := by ring
    _ ≤ (2^p*3*3^(p/2))*2^(t-p) := Nat.mul_le_mul_right _ (half_grade _)
    _ = (2^p*2^(t-p))*(3*3^(p/2)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hp]

theorem gap {t x y p q : ℕ} (h1 : x ≤ y+1) (h2 : y ≤ x+1)
    (hx : shortcutOddCount t x = p) (hy : shortcutOddCount t y = p+q) :
    let a := shortcutStep^[t] x
    let b := shortcutStep^[t] y
    b ≤ 3^q*(a+3*3^(p/2)) ∧ 3^q*a ≤ b+3^q*(3*3^(p/2)) := by
  let a := shortcutStep^[t] x
  let b := shortcutStep^[t] y
  obtain ⟨ax,au⟩ := trajectory t x
  obtain ⟨bx,bu⟩ := trajectory t y
  rw [hx] at ax au
  rw [hy] at bx bu
  have hp := shortcutOddCount_le t x
  rw [hx] at hp
  have hpow : (2:ℕ)^(t-(p+q)) ≤ 2^(t-p) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^t := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      2^t*b ≤ 2^t*(b+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 3^(p+q)*(y+2^(t-(p+q))) := bu
      _ ≤ 3^(p+q)*(x+(1+2^(t-p))) := Nat.mul_le_mul_left _ (by omega)
      _ = 3^q*(3^p*x+3^p*(1+2^(t-p))) := by rw [pow_add]; ring
      _ ≤ 3^q*(2^t*a+2^t*(3*3^(p/2))) := Nat.mul_le_mul_left _ (Nat.add_le_add ax (slack hp))
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      2^t*(3^q*a) = 3^q*(2^t*a) := by ring
      _ ≤ 3^q*(2^t*(a+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 3^q*(3^p*(x+2^(t-p))) := Nat.mul_le_mul_left _ au
      _ ≤ 3^q*(3^p*(y+(1+2^(t-p)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 3^(p+q)*y+3^q*(3^p*(1+2^(t-p))) := by rw [pow_add]; ring
      _ ≤ 2^t*b+3^q*(2^t*(3*3^(p/2))) := Nat.add_le_add bx (Nat.mul_le_mul_left _ (slack hp))
      _ = _ := by ring

theorem slide_three {p q a b : ℕ}
    (hb : b ≤ 3^q*(a+3*3^(p/2))) (ha : 3^q*a ≤ b+3^q*(3*3^(p/2))) :
    (b/3^(p/2+q)-a/3^(p/2))+(a/3^(p/2)-b/3^(p/2+q)) ≤ 3 := by
  have pp : 0 < (3:ℕ)^(p/2) := by positivity
  have pq : 0 < (3:ℕ)^q := by positivity
  rw [pow_add, Nat.mul_comm (3^(p/2)), ← Nat.div_div_eq_div_mul]
  have h1 : b/3^q ≤ a+3*3^(p/2) := by
    exact (Nat.div_le_div_right hb).trans (by rw [Nat.mul_div_cancel_left _ pq])
  have h2 : a ≤ b/3^q+3*3^(p/2) := by
    have h := Nat.div_le_div_right (c := 3^q) ha
    rw [Nat.mul_div_cancel_left _ pq, Nat.add_mul_div_left _ _ pq] at h
    exact h
  have t1 := Nat.div_le_div_right (c := 3^(p/2)) h1
  have t2 := Nat.div_le_div_right (c := 3^(p/2)) h2
  rw [Nat.add_mul_div_right _ _ pp] at t1 t2
  omega

/-- Charge the high arm for each drop and an extra edge at a zero trit. -/
def trits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q+1, b => (1 + if b%3 = 0 then 1 else 0) + trits q (b/3)

def ladder (q a b : ℕ) : ℕ := trits q b + ((b/3^q - a) + (a - b/3^q))

def price (p q a b : ℕ) : ℕ := min (ladder q a b) (2*(p+q)+3)

def drops (p q a b : ℕ) : ℕ :=
  if ladder q a b ≤ 2*(p+q)+3 then 0 else p/2

def edges (p q a b : ℕ) : List Edge :=
  let d := drops p q a b
  resolve (p-d) d (d+q) a b

theorem trit_count (g q b : ℕ) : (descend g q b).length = trits q b := by
  induction q generalizing b with
  | zero => rfl
  | succ q ih => rw [descend, List.length_append, drop_length, ih, trits]

theorem price_bound {p q a b : ℕ}
    (hb : b ≤ 3^q*(a+3*3^(p/2))) (ha : 3^q*a ≤ b+3^q*(3*3^(p/2))) :
    (edges p q a b).length ≤ price p q a b := by
  by_cases h : ladder q a b ≤ 2*(p+q)+3
  · simp only [edges, drops, ite_eq_left h, Nat.sub_zero, Nat.zero_add,
      price, min_eq_left h, resolve, List.length_append, List.length_map, slide_length,
      trit_count, trits, pow_zero, Nat.div_one]
    unfold ladder
    omega
  · simp only [edges, drops, ite_eq_right h, price, min_eq_right (le_of_not_ge h)]
    have hgap := slide_three hb ha
    exact (resolve_bound _ _ _ _ _).trans (by omega)

theorem drops_le (p q a b : ℕ) : drops p q a b ≤ p := by
  unfold drops
  split <;> omega

theorem price_on_pair {t x y p q : ℕ} (h1 : x ≤ y+1) (h2 : y ≤ x+1)
    (hx : shortcutOddCount t x = p) (hy : shortcutOddCount t y = p+q) :
    let a := shortcutStep^[t] x
    let b := shortcutStep^[t] y
    (edges p q a b).length ≤ price p q a b ∧ price p q a b ≤ 2*t+3 := by
  obtain ⟨hb,ha⟩ := gap h1 h2 hx hy
  refine ⟨price_bound hb ha, ?_⟩
  have h := shortcutOddCount_le t y
  rw [hy] at h
  exact (min_le_right _ _).trans (by omega)

theorem bill_on_pair (f : ℕ → ℤ) (t x y p q u : ℕ)
    (hx : shortcutOddCount t x = p) (hy : shortcutOddCount t y = p+q)
    (ha : let d := drops p q (shortcutStep^[t] x) (shortcutStep^[t] y)
          Fits f (p-d) u d (shortcutStep^[t] x))
    (hb : let d := drops p q (shortcutStep^[t] x) (shortcutStep^[t] y)
          Fits f (p-d) u (d+q) (shortcutStep^[t] y)) :
    bill f u (edges p q (shortcutStep^[t] x) (shortcutStep^[t] y)) =
      f (shortcutStep^[t] (y+2^t*u)) - f (shortcutStep^[t] (x+2^t*u)) := by
  let a := shortcutStep^[t] x
  let b := shortcutStep^[t] y
  let d := drops p q a b
  have h : d ≤ p := drops_le _ _ _ _
  have he := resolve_bill f (p-d) d (d+q) a b u ha hb
  rw [← Nat.add_assoc, Nat.sub_add_cancel h] at he
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, shortcutSlope_eq_three_pow,
    shortcutSlope_eq_three_pow, hx, hy]
  exact he

theorem capped_pair (query : ATGSeries.Query) (t x y p q u L : ℕ)
    (hx : shortcutOddCount t x = p) (hy : shortcutOddCount t y = p+q)
    (ha : 2*shortcutStep^[t] (x+2^t*u)+2 ≤ L)
    (hb : 2*shortcutStep^[t] (y+2^t*u)+2 ≤ L) :
    bill (ATGSeries.label query L) u (edges p q (shortcutStep^[t] x) (shortcutStep^[t] y)) =
      ATGSeries.label query L (shortcutStep^[t] (y+2^t*u)) -
      ATGSeries.label query L (shortcutStep^[t] (x+2^t*u)) := by
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow, hx] at ha
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow, hy] at hb
  apply bill_on_pair _ _ _ _ _ _ _ hx hy
  · apply descend_fits
    rw [Nat.sub_add_cancel (drops_le _ _ _ _)]
    exact ha
  · apply descend_fits
    rw [← Nat.add_assoc, Nat.sub_add_cancel (drops_le _ _ _ _)]
    exact hb

end CollatzConjecture.ATGExcursionPrice

#print axioms CollatzConjecture.ATGExcursionPrice.trajectory
#print axioms CollatzConjecture.ATGExcursionPrice.half_grade
#print axioms CollatzConjecture.ATGExcursionPrice.slack
#print axioms CollatzConjecture.ATGExcursionPrice.gap
#print axioms CollatzConjecture.ATGExcursionPrice.slide_three
#print axioms CollatzConjecture.ATGExcursionPrice.trit_count
#print axioms CollatzConjecture.ATGExcursionPrice.price_bound
#print axioms CollatzConjecture.ATGExcursionPrice.drops_le
#print axioms CollatzConjecture.ATGExcursionPrice.price_on_pair
#print axioms CollatzConjecture.ATGExcursionPrice.bill_on_pair
#print axioms CollatzConjecture.ATGExcursionPrice.capped_pair
