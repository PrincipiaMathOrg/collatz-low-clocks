import Collatz.Community.Ledger.RiseSpacing
import Collatz.Community.Ledger.FitsWindowDeterminant

/-!
# Quantitative projection across the whole rise through 1.11 M

RiseFlexUnion bounds all high-excess contacts with a translated
determinant. RiseFlexCombine treats a positive remaining height.
RiseStopMass charges a branch at the first affordable prefix.
RiseFlexDensity combines the counts for distinct addresses, giving
an explicit upper bound of one in 20000 at near-full depth.
-/

namespace CollatzConjecture.RiseOffset
open FitsWindowDeterminant

private theorem vanish {a b : ℤ} (hd : a ∣ b) (hs : |b| < a) : b = 0 :=
  abs_eq_zero.mp <| Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hs
    ((dvd_abs _ _).mpr hd)

def Eligible (D H M h : ℕ) (w : List Bool) : Prop :=
  ∃ u : ℤ, 0 < u ∧ u < 3 ^ M ∧
    (3 : ℤ) ^ (M+h) ∣ 2 ^ w.length * (2 ^ H * u - 1 - D) - offset w

private theorem cancelTwos {a b : ℕ} {u : ℤ}
    (hd : (3 : ℤ) ^ a ∣ 2 ^ b * u) : (3 : ℤ) ^ a ∣ u :=
  Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) hd

private theorem prefix_divides {p q : List Bool} {x y : ℤ} (path : Runs (p ++ q) x y) :
    (3 : ℤ) ^ p.count true ∣ 2 ^ p.length * x - offset p := by
  apply cancelTwos (b := q.length)
  have h := path.formula
  rw [List.length_append, List.count_append, offset_append, pow_add, pow_add] at h
  refine ⟨offset q + 3 ^ q.count true * y, ?_⟩
  linear_combination h

theorem unique_lift {D H M : ℕ} {p q r : List Bool} {u v y z : ℤ}
    (hc : M ≤ p.count true)
    (hu : 0 < u) (hu' : u < 3 ^ M) (hv : 0 < v) (hv' : v < 3 ^ M)
    (a : Runs (p ++ q) (2 ^ H * u - 1 - D) y) (b : Runs (p ++ r) (2 ^ H * v - 1 - D) z) :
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

theorem replace_window {D H M h : ℕ} {p m a s : List Bool}
    (hr : p.count true ≤ M)
    (base : Eligible D H M h (p ++ m ++ s))
    (alt : Eligible D H M h (p ++ a ++ s))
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

structure Replacement (D H M h L : ℕ) (w : List Bool) (i : ℕ) (a : List Bool) : Prop where
  len : (block w i L).length = a.length
  count : (block w i L).count true = a.count true
  diff : block w i L ≠ a
  alt : Eligible D H M h (w.take i ++ a ++ (w.drop i).drop L)

end CollatzConjecture.RiseOffset

namespace CollatzConjecture.RiseBlocks
open Finset
def Fixed (F : Finset (List Bool)) (w : List Bool) (i l : ℕ) : Prop :=
  ∀ v ∈ F, v.take i = w.take i → v.drop (i+l) = w.drop (i+l) → v = w

def wt (a b : ℝ) (w : List Bool) : ℝ := a ^ w.count true * b ^ w.count false

theorem cover_two {α β γ : Type} {F : Finset α} {I : Finset β} {J : Finset γ}
    {f : α → ℝ} (nn : ∀ a, 0 ≤ f a)
    (p : β → α → Prop) (q : γ → α → Prop)
    [∀ i, DecidablePred (p i)] [∀ j, DecidablePred (q j)]
    (cov : ∀ a ∈ F, (∃ i ∈ I, p i a) ∨ (∃ j ∈ J, q j a)) :
    ∑ a ∈ F, f a ≤ (∑ i ∈ I, ∑ a ∈ F with p i a, f a) +
      ∑ j ∈ J, ∑ a ∈ F with q j a, f a := by
  simp only [sum_filter]
  rw [sum_comm (s := I), sum_comm (s := J), ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have pos {δ : Type} (r : δ → α → Prop) [∀ i, DecidablePred (r i)]
      (D : Finset δ) (i) (_ : i ∈ D) : 0 ≤ if r i a then f a else 0 :=
    by split <;> simp [nn]
  rcases cov a ha with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg (pos q J))
    simpa only [ite_eq_left h] using single_le_sum (pos p I) hi
  · refine le_add_of_nonneg_of_le (sum_nonneg (pos p I)) ?_
    simpa only [ite_eq_left h] using single_le_sum (pos q J) hj

end CollatzConjecture.RiseBlocks


namespace CollatzConjecture.RiseFlexSlide

open FitsWindowDeterminant

theorem envelope (w : List Bool) :
    offset w + 2^w.length ≤ 3^w.count true * 2^w.count false := by
  induction w with
  | nil => simp [offset]
  | cons a w ih =>
    cases a <;> simp [offset, pow_succ] <;> linarith only [ih, (offset_bounds w).1]

theorem offset_bound (w : List Bool) :
    0 ≤ offset w ∧ offset w < 3^w.count true * 2^w.count false :=
  ⟨(offset_bounds w).1, lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (envelope w)⟩

set_option exponentiation.threshold 1024 in
theorem budget {u b m : ℕ} (cost : 1000*u + 631*b ≤ 1000*m) :
    (3:ℤ)^u * 2^b ≤ 3^m := by
  have pay : (2:ℕ)^1000 ≤ 3^631 := by decide +kernel
  have cmp : ((3:ℕ)^u * 2^b)^1000 ≤ (3^m)^1000 := by
    calc
      _ = (3^1000)^u * (2^1000)^b := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm u, mul_comm b]
      _ ≤ (3^1000)^u * (3^631)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pay _)
      _ = 3^(1000*u + 631*b) := by rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ 3^(1000*m) := Nat.pow_le_pow_right (by decide) cost
      _ = _ := by rw [← pow_mul, mul_comm m]
  have e : (3:ℕ)^u * 2^b ≤ 3^m :=
    le_of_not_gt fun bad => cmp.not_gt (Nat.pow_lt_pow_left bad (by decide))
  exact_mod_cast e

def cost (w : List Bool) : ℕ := 1000*w.count true + 631*w.count false

theorem weighted {w : List Bool} {h : ℕ} (fit : cost w ≤ 1000*(h-2)) :
    0 ≤ offset w ∧ offset w < 3^(h-2) :=
  ⟨(offset_bound w).1,(offset_bound w).2.trans_le (budget fit)⟩

private theorem vanish {a b : ℤ} (hd : a ∣ b) (hs : |b| < a) : b = 0 :=
  abs_eq_zero.mp <| Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hs
    ((dvd_abs _ _).mpr hd)

theorem adjacent {E D h d e : ℕ} {z t u v : ℤ} (hh : 2 ≤ h)
    (move : E ≤ D ∧ D ≤ E+2) (step : e ≤ d ∧ d ≤ e+1)
    (a : Window E (h-2) h d z t) (b : Window D (h-2) h e u v) :
    (2:ℤ)^(D-E)*z*v = u*t := by
  have fac : (2:ℤ)^D = 2^E*2^(D-E) := by rw [← pow_add, Nat.add_sub_of_le move.1]
  have ha : (3:ℤ)^(e+h) ∣ 2^E*t-z :=
    (pow_dvd_pow _ (Nat.add_le_add_right step.1 h)).trans a.congr
  have hd : (3:ℤ)^(e+h) ∣ 2^(D-E)*z*v-u*t := by
    rw [show 2^(D-E)*z*v-u*t = (2^D*v-u)*t - (2^E*t-z)*(2^(D-E)*v) by rw [fac]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left b.congr _) (dvd_mul_of_dvd_left ha _)
  apply sub_eq_zero.mp
  apply vanish hd
  have fp : (2:ℤ)^(D-E) ≤ 4 :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : D-E ≤ 2)
  have ht : |t| < 3^e*3 := by
    rw [← pow_succ]
    exact a.smallT.trans_le (pow_le_pow_right₀ (by decide) step.2)
  calc
    _ ≤ |2^(D-E)*z*v| + |u*t| := abs_sub _ _
    _ < 4*3^(h-2)*3^e + 3^(h-2)*(3^e*3) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(D-E))]
      have hz := (mul_le_mul_of_nonneg_right fp (abs_nonneg z)).trans_lt
        (mul_lt_mul_of_pos_left a.smallZ (by decide))
      exact add_lt_add (mul_lt_mul_of_nonneg_of_pos hz b.smallT.le (by positivity) (by positivity))
        (mul_lt_mul_of_nonneg_of_pos b.smallZ ht.le (abs_nonneg _) (by positivity))
    _ = 3^e*3^(h-2)*7 := by ring
    _ ≤ 3^e*3^(h-2)*3^2 := mul_le_mul_of_nonneg_left (by decide) (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add, show e+(h-2)+2=e+h by omega]

theorem propagate {H h : ℕ} {E d : ℕ → ℕ} {z t : ℕ → ℤ}
    (hh : 2 ≤ h) (n : ℕ)
    (move : ∀ i < n, E i ≤ E (i+1) ∧ E (i+1) ≤ E i+2)
    (step : ∀ i < n, d (i+1) ≤ d i ∧ d i ≤ d (i+1)+1)
    (w : ∀ i ≤ n, Window (H+E i) (h-2) h (d i) (z i) (t i)) :
    z n*t 0 = 2^(E n-E 0)*z 0*t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq := ih (fun i hi => move i (by omega)) (fun i hi => step i (by omega))
      (fun i hi => w i (by omega))
    have forward (j : ℕ) (hj : j ≤ n) : E 0 ≤ E j := by
      induction j with
      | zero => exact le_rfl
      | succ j hprev => exact (hprev (by omega)).trans (move j (by omega)).1
    have mn := move n (by omega)
    have last := RiseFlexSlide.adjacent hh (E := H+E n) (D := H+E (n+1))
      ⟨by omega,by omega⟩ (step n (by omega)) (w n (by omega)) (w (n+1) le_rfl)
    rw [Nat.add_sub_add_left] at last
    have ex : E (n+1)-E 0 = (E (n+1)-E n)+(E n-E 0) := by
      have := forward n le_rfl
      omega
    apply mul_right_cancel₀ ((w n (by omega)).nonzero (by omega))
    calc
      _ = (z (n+1)*t n)*t 0 := by ring
      _ = 2^(E (n+1)-E n)*(z n*t 0)*t (n+1) := by rw [← last]; ring
      _ = _ := by rw [eq, ex, pow_add]; ring

private theorem shift {k y : ℕ} {z t : ℤ} (hy : ¬ (2:ℤ)^y ∣ z)
    (hd : (2:ℤ)^k ∣ z*t) : (2:ℤ)^k ∣ 2^y*t := by
  induction y generalizing z t with
  | zero => simp at hy
  | succ y ih =>
    by_cases he : (2:ℤ) ∣ z
    · obtain ⟨u,rfl⟩ := he
      rw [pow_succ, mul_assoc]
      apply ih (z := u)
      · intro hu
        apply hy
        rw [pow_succ']
        exact mul_dvd_mul_left _ hu
      · rwa [mul_left_comm, ← mul_assoc]
    · exact dvd_mul_of_dvd_right (Int.prime_two.pow_dvd_of_dvd_mul_left _ he hd) _

theorem endBound {H h M n x l₀ lₙ : ℕ} {E d : ℕ → ℕ} {z t : ℕ → ℤ}
    (hh : 2 ≤ h) (start : d 0 = M) (first : E 0 = l₀) (last : E n = n+lₙ)
    (move : ∀ i < n, E i ≤ E (i+1) ∧ E (i+1) ≤ E i+2)
    (step : ∀ i < n, d (i+1) ≤ d i ∧ d i ≤ d (i+1)+1)
    (w : ∀ i ≤ n, Window (H+E i) (h-2) h (d i) (z i) (t i))
    (left : (2:ℤ)^(l₀-x) ∣ z 0) (right : ¬ (2:ℤ)^lₙ ∣ z n) :
    (2:ℤ)^n < 2^x*3^M := by
  have hd : (2:ℤ)^(E n-E 0+(l₀-x)) ∣ z n*t 0 := by
    rw [RiseFlexSlide.propagate hh n move step w, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ left) _
  have hb : (2:ℤ)^(n+lₙ) ∣ 2^(x+lₙ)*t 0 := by
    rw [pow_add 2 x lₙ, mul_assoc]
    refine (pow_dvd_pow (2:ℤ) (show n+lₙ ≤ x+(E n-E 0+(l₀-x)) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (shift right hd)
  have ht := (w 0 (Nat.zero_le _)).smallT
  rw [start] at ht
  have hn : t 0 ≠ 0 := (w 0 (Nat.zero_le _)).nonzero (by omega)
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ) ≤ 2^lₙ)
  calc
    _ = (2:ℤ)^(n+lₙ) := (pow_add ..).symm
    _ ≤ |2^(x+lₙ)*t 0| := Int.le_of_dvd
      (abs_pos.mpr (mul_ne_zero (by positivity) hn)) ((dvd_abs _ _).mpr hb)
    _ = 2^(x+lₙ)*|t 0| := by rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(x+lₙ))]
    _ < 2^(x+lₙ)*3^M := mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by rw [pow_add, mul_right_comm]

theorem change {D H M h : ℕ} {p m a s : List Bool}
    (hr : p.count true ≤ M) (fit : cost m ≤ 1000*(h-2))
    (base : RiseOffset.Eligible D H M h (p ++ m ++ s))
    (alt : RiseOffset.Eligible D H M h (p ++ a ++ s))
    (len : m.length = a.length) (cnt : m.count true = a.count true) (diff : m ≠ a) :
    ∃ t, Window (H+p.length+m.length) (h-2) h (M-p.count true)
      (offset m-offset a) t := by
  obtain ⟨t,wt⟩ := RiseOffset.replace_window hr base alt len cnt diff
  refine ⟨t,wt.changed,?_,wt.smallT,wt.congr⟩
  have eq : m.count false = a.count false := by
    have := List.count_true_add_count_false m
    have := List.count_true_add_count_false a
    omega
  have fit' : cost a ≤ 1000*(h-2) := by
    unfold cost at fit ⊢
    rwa [cnt,eq] at fit
  obtain ⟨m0,m1⟩ := weighted fit
  obtain ⟨a0,a1⟩ := weighted fit'
  rw [abs_lt]
  omega

private theorem left_factors {p q : List Bool} {x : ℕ}
    (ceq : p.count true = q.count true) (tail : p.drop x = q.drop x) :
    (2:ℤ)^(p.length-x) ∣ offset p - offset q := by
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

theorem slide {D H M h n x : ℕ} {l : ℕ → ℕ} {w : List Bool} {a : ℕ → List Bool}
    (hh : 2 ≤ h) (len : ∀ i ≤ n, i+l i ≤ w.length)
    (move : ∀ i < n, i+l i ≤ i+1+l (i+1) ∧ i+1+l (i+1) ≤ i+l i+2)
    (fit : ∀ i ≤ n, cost (block w i (l i)) ≤ 1000*(h-2))
    (count : (w.take n).count true ≤ M) (base : RiseOffset.Eligible D H M h w)
    (changes : ∀ i ≤ n, RiseOffset.Replacement D H M h (l i) w i (a i))
    (left : (block w 0 (l 0)).drop x = (a 0).drop x) :
    (2:ℤ)^n < 2^x*3^M := by
  let d := fun i => M - (w.take i).count true
  let z := fun i => offset (block w i (l i)) - offset (a i)
  let E := fun i => i + l i
  have bl : ∀ i ≤ n, (block w i (l i)).length = l i := by
    intro i hi
    have := len i hi
    rw [block, List.length_take, List.length_drop, min_eq_left (by omega)]
  have ws : ∀ i ≤ n, ∃ t, Window (H+E i) (h-2) h (d i) (z i) t := by
    intro i hi
    have c := changes i hi
    have hr : (w.take i).count true ≤ M := by
      have ct := count
      rw [show n = i + (n-i) by omega, List.take_add, List.count_append] at ct
      omega
    have hb : RiseOffset.Eligible D H M h (w.take i ++ block w i (l i) ++ (w.drop i).drop (l i)) := by
      rw [block, List.append_assoc, List.take_append_drop, List.take_append_drop]
      exact base
    have hw := RiseFlexSlide.change hr (fit i hi) hb c.alt c.len c.count c.diff
    have := len i hi
    rw [bl i hi, List.length_take, min_eq_left (by omega : i ≤ w.length), Nat.add_assoc] at hw
    exact hw
  choose! t ht using ws
  apply RiseFlexSlide.endBound (n := n) (x := x) (l₀ := l 0) (lₙ := l n)
    (E := E) (d := d) (t := t) (z := z) hh (by simp [d]) (by simp [E]) rfl move _ ht
  · have first := changes 0 (Nat.zero_le _)
    simpa only [bl 0 (Nat.zero_le _)] using left_factors first.count left
  · have last := changes n le_rfl
    intro bad
    apply last.diff
    apply offset_unique last.len last.count
    rw [bl n le_rfl]
    exact bad
  · intro i hi
    have := len n le_rfl
    unfold d
    rw [List.take_succ_eq_append_getElem (by omega : i < w.length), List.count_append,
      List.count_singleton]
    split <;> omega

end CollatzConjecture.RiseFlexSlide


namespace CollatzConjecture.RiseFlexWidth

open FitsWindowDeterminant RiseFlexSlide

private def acc (w : List Bool) (i : ℕ) := cost (w.take i)

private theorem piece (w : List Bool) (i l : ℕ) :
    acc w (i+l) = acc w i + cost (block w i l) := by
  simp only [acc, block, List.take_add, cost, List.count_append]
  omega

private theorem change {w : List Bool} {i j : ℕ} (le : i ≤ j) (len : j ≤ w.length) :
    acc w i + 631*(j-i) ≤ acc w j ∧ acc w j ≤ acc w i + 1000*(j-i) := by
  have len' : (block w i (j-i)).length = j-i := by
    rw [block, List.length_take, List.length_drop]
    omega
  have cnt := List.count_true_add_count_false (block w i (j-i))
  have sum := piece w i (j-i)
  rw [Nat.add_sub_of_le le] at sum
  unfold cost at sum
  omega

theorem widths {Q h : ℕ} {w : List Bool} (hh : 3 ≤ h) (len : Q ≤ w.length)
    (suffix : h ≤ (w.drop Q).count true) :
    ∃ l : ℕ → ℕ,
      (∀ i ≤ Q, h-2 ≤ l i ∧ l i ≤ 2*h ∧ i+l i ≤ w.length ∧
        cost (block w i (l i)) ≤ 1000*(h-2) ∧
        1000*h ≤ cost (block w i (l i)) + 3000) ∧
      (∀ i < Q, i+l i ≤ i+1+l (i+1) ∧ i+1+l (i+1) ≤ i+l i+2) := by
  classical
  have large : acc w Q + 1000*h ≤ acc w w.length := by
    unfold acc cost
    rw [List.take_length]
    have h1 := List.count_append (a := true) (l₁ := w.take Q) (l₂ := w.drop Q)
    have h2 := List.count_append (a := false) (l₁ := w.take Q) (l₂ := w.drop Q)
    rw [List.take_append_drop] at h1 h2
    omega
  have ex (i) (hi : i ≤ Q) : ∃ j, acc w i + 1000*(h-2) < acc w j := by
    have inc := change hi len
    exact ⟨w.length, by omega⟩
  choose! e he using (show ∀ i, i ≤ Q → ∃ j, j ≤ w.length ∧
      acc w i + 1000*(h-2) < acc w j ∧
      ∀ k < j, ¬ acc w i + 1000*(h-2) < acc w k from by
    intro i hi
    have inc := change hi len
    exact ⟨Nat.find (ex i hi), Nat.find_min' (ex i hi) (by omega),
      Nat.find_spec (ex i hi), fun k hk => Nat.find_min (ex i hi) hk⟩)
  have gt (i) (hi : i ≤ Q) : i < e i := by
    by_contra! bad
    have inc := change bad (hi.trans len)
    have too := (he i hi).2.1
    omega
  let l := fun i => e i - i - 1
  have stop (i) (hi : i ≤ Q) : i + l i + 1 = e i := by
    have := gt i hi
    unfold l
    omega
  refine ⟨l, ?_, ?_⟩
  · intro i hi
    obtain ⟨endle,too,minimal⟩ := he i hi
    have eq := stop i hi
    have diff := change (show i ≤ i+l i by omega) (show i+l i ≤ w.length by omega)
    have last := change (show i+l i ≤ e i by omega) endle
    have can := minimal (i+l i) (by omega)
    have sum := piece w i (l i)
    omega
  · intro i hi
    obtain ⟨l1,h1,m1⟩ := he i hi.le
    obtain ⟨l2,h2,m2⟩ := he (i+1) hi
    have edge := change (show i ≤ i+1 by omega) (show i+1 ≤ w.length by omega)
    have eq := stop i hi.le
    have eq' := stop (i+1) hi
    constructor
    · by_contra! bad
      have := m1 (e (i+1)) (by omega)
      omega
    · by_contra! bad
      have too := m2 (e i+2) (by omega)
      have grow := change (show e i ≤ e i+2 by omega) (show e i+2 ≤ w.length by omega)
      omega

end CollatzConjecture.RiseFlexWidth


namespace CollatzConjecture.RiseFlexSplit

open FitsWindowDeterminant RiseBlocks RiseFlexSlide

private theorem fixedZero (F : Finset (List Bool)) (w : List Bool) (i : ℕ) :
    Fixed F w i 0 := by
  intro v _ hp hs
  rw [Nat.add_zero] at hs
  calc
    v = v.take i ++ v.drop i := (List.take_append_drop _ _).symm
    _ = w := by rw [hp, hs, List.take_append_drop]

private theorem alternative {F : Finset (List Bool)} {w : List Bool} {i l : ℕ}
    (h : ¬ Fixed F w i l) :
    ∃ v ∈ F, v.take i = w.take i ∧ v.drop (i+l) = w.drop (i+l) ∧ v ≠ w := by
  unfold Fixed at h
  push Not at h
  exact h

private theorem firstFailure {S : ℕ → Prop} {L : ℕ}
    (h0 : S 0) (hl : ¬ S L) :
    ∃ x ∈ Finset.Icc 1 L, ¬ S x ∧ S (x-1) := by
  classical
  have he : ∃ t, ¬ S t := ⟨L, hl⟩
  have hx := Nat.find_spec he
  have hpos : Nat.find he ≠ 0 := fun h => hx (h.symm ▸ h0)
  refine ⟨Nat.find he, Finset.mem_Icc.mpr ⟨by omega, Nat.find_min' he hl⟩, hx, ?_⟩
  exact Classical.byContradiction (Nat.find_min he (by omega))

private theorem changeOfExterior {D H M h Q i L : ℕ} {w v : List Bool}
    (bound : i + L ≤ Q) (lw : Q ≤ w.length) (lv : Q ≤ v.length)
    (alt : RiseOffset.Eligible D H M h v)
    (cw : w.count true = M+h) (cv : v.count true = M+h)
    (hp : v.take i = w.take i) (hs : v.drop (i+L) = w.drop (i+L)) (ne : v ≠ w) :
    RiseOffset.Replacement D H M h L w i (block v i L) := by
  have recov (s : List Bool) :
      s.take i ++ block s i L ++ (s.drop i).drop L = s := by
    rw [block, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have eqv := recov v
  rw [hp, List.drop_drop, hs, ← List.drop_drop] at eqv
  refine ⟨?_, ?_, ?_, eqv.symm ▸ alt⟩
  · simp only [block, List.length_take, List.length_drop]
    omega
  · have other := congrArg (List.count true) eqv
    have base := congrArg (List.count true) (recov w)
    rw [List.count_append, List.count_append,cv] at other
    rw [List.count_append, List.count_append,cw] at base
    omega
  · intro heq
    apply ne
    rw [← heq, recov] at eqv
    exact eqv.symm

private theorem shrink {F : Finset (List Bool)} {w : List Bool} {i l L : ℕ}
    (f : Fixed F w i L) (le : l ≤ L) : Fixed F w i l := by
  intro v hv hp hs
  apply f v hv hp
  have more := congrArg (List.drop (L-l)) hs
  rwa [List.drop_drop, List.drop_drop, show i+l+(L-l)=i+L by omega] at more

theorem mixed {F : Finset (List Bool)} {D H M h Q n : ℕ} {w : List Bool}
    (hh : 3 ≤ h) (hQ : 4*h ≤ Q) (bound : Q ≤ n)
    (allowed : ∀ v ∈ F, RiseOffset.Eligible D H M h v)
    (cnt : ∀ v ∈ F, (v.take Q).count true = M)
    (total : ∀ v ∈ F, v.count true = M+h)
    (len : ∀ v ∈ F, v.length = n) (hw : w ∈ F) :
    (∃ j ≤ Q-(h-2), Fixed F w j (h-2)) ∨
    ∃ i g v : ℕ, i ≤ 2*h ∧ g ≤ 2*h ∧ v ≤ 2*h ∧ Q+v ≤ n ∧
      (2:ℤ)^Q < 2^(i+g+2)*3^M ∧ Fixed F w 0 i ∧ Fixed F w (Q-g) (g+v) ∧
      1000*h + 369*(block w (Q-g) (g+v)).count false ≤ 1000*(g+v)+3000 := by
  classical
  by_cases hfix : ∃ j ≤ Q-(h-2), Fixed F w j (h-2)
  · exact Or.inl hfix
  right
  have lw := len w hw
  have suf : h ≤ (w.drop Q).count true := by
    have t := List.count_append (a := true) (l₁ := w.take Q) (l₂ := w.drop Q)
    rw [List.take_append_drop, total w hw, cnt w hw] at t
    omega
  obtain ⟨l, fit, move⟩ := RiseFlexWidth.widths hh (by omega : Q ≤ w.length) suf
  have mk {i : ℕ} (hi : i ≤ Q) {v : List Bool} (hv : v ∈ F)
      (hp : v.take i = w.take i) (hs : v.drop (i+l i) = w.drop (i+l i)) (hne : v ≠ w) :
      RiseOffset.Replacement D H M h (l i) w i (block v i (l i)) :=
    changeOfExterior ((fit i hi).2.2.1.trans_eq lw) lw.ge (len v hv).ge (allowed v hv)
      (total w hw) (total v hv) hp hs hne
  have stop : Fixed F w Q (l Q) := by
    intro v hv hp hs
    by_contra neq
    have c := mk le_rfl hv hp hs neq
    have hb : RiseOffset.Eligible D H M h (w.take Q ++ block w Q (l Q) ++ (w.drop Q).drop (l Q)) := by
      rw [block, List.append_assoc, List.take_append_drop, List.take_append_drop]
      exact allowed w hw
    obtain ⟨t,ht⟩ := RiseFlexSlide.change (cnt w hw).le (fit Q le_rfl).2.2.2.1
      hb c.alt c.len c.count c.diff
    have small := ht.smallT
    rw [cnt w hw,Nat.sub_self,pow_zero,abs_lt] at small
    exact ht.nonzero (by omega) (by omega)
  have someStop : ∃ j, Fixed F w j (l j) := ⟨Q,stop⟩
  let j := Nat.find someStop
  have fj : Fixed F w j (l j) := Nat.find_spec someStop
  have jq : j ≤ Q := Nat.find_min' someStop stop
  have jl : Q-(h-2) < j :=
    lt_of_not_ge (fun le => hfix ⟨j,le,shrink fj (fit j jq).1⟩)
  have hn : ∀ i < j, ¬ Fixed F w i (l i) := fun _ hi => Nat.find_min someStop hi
  obtain ⟨x,hx,nx,fx⟩ := firstFailure (S := fun t => Fixed F w 0 t)
    (fixedZero _ _ _) (hn 0 (by omega))
  obtain ⟨xlo,xhi⟩ := Finset.mem_Icc.mp hx
  have windows : ∀ i ≤ j-1, ∃ a, RiseOffset.Replacement D H M h (l i) w i a ∧
      (i = 0 → (block w i (l i)).drop x = a.drop x) := by
    intro i hi
    by_cases left : i = 0
    · subst i
      obtain ⟨v, hv, hp, hs, hne⟩ := alternative nx
      rw [Nat.zero_add] at hs
      have tail := congrArg (List.drop (l 0-x)) hs
      rw [List.drop_drop, List.drop_drop, show x+(l 0-x)=l 0 by omega] at tail
      refine ⟨_, mk (by omega : 0 ≤ Q) hv hp (by simpa only [Nat.zero_add] using tail) hne, ?_⟩
      intro _
      simp only [block, List.drop_zero, List.drop_take, hs]
    obtain ⟨v,hv,hp,hs,hne⟩ := alternative (hn i (by omega))
    exact ⟨_,mk (by omega : i ≤ Q) hv hp hs hne,fun h => (left h).elim⟩
  choose! a ha using windows
  have before : (w.take (j-1)).count true ≤ M := by
    have ht := cnt w hw
    rw [show Q = j-1 + (Q-(j-1)) by omega, List.take_add, List.count_append] at ht
    omega
  have cut := RiseFlexSlide.slide (l := l) (a := a) (by omega)
    (fun i hi => (fit i (by omega)).2.2.1) (fun i hi => move i (by omega))
    (fun i hi => (fit i (by omega)).2.2.2.1)
    before (allowed w hw) (fun i hi => (ha i hi).1) ((ha 0 (by omega)).2 rfl)
  have final := mul_lt_mul_of_pos_right cut (by positivity : (0:ℤ) < 2^(Q-j+1))
  rw [← pow_add, mul_right_comm, ← pow_add, show j-1+(Q-j+1) = Q by omega,
    show x+(Q-j+1) = x-1+(Q-j)+2 by omega] at final
  obtain ⟨lo,hi,inside,_,charge⟩ := fit j jq
  have left := (fit 0 (by omega)).2.1
  have split : Q-j+(l j-(Q-j)) = l j := by omega
  refine ⟨x-1,Q-j,l j-(Q-j),by omega,by omega,by omega,by omega,final,fx,?_,?_⟩
  · rwa [Nat.sub_sub_self jq,split]
  rw [Nat.sub_sub_self jq,split]
  have full : (block w j (l j)).length = l j := by
    rw [block,List.length_take,List.length_drop]; omega
  have c := List.count_true_add_count_false (block w j (l j))
  unfold cost at charge
  omega

end CollatzConjecture.RiseFlexSplit

namespace CollatzConjecture.RiseFlexHolder
open Finset
theorem weighted {α : Type} {F : Finset α} {L R E : α → ℝ} {l r : ℝ}
    (hl : ∀ x, 0 ≤ L x) (hr : ∀ x, 0 ≤ R x) (he : ∀ x, 0 < E x)
    (left : ∑ x ∈ F, L x ^ (3/2:ℝ) * E x ≤ l)
    (right : ∑ x ∈ F, R x ^ 3 * E x ≤ r) :
    ∑ x ∈ F, L x * R x * E x ≤ l^(2/3:ℝ) * r^(1/3:ℝ) := by
  let f (x) := L x * E x ^ (2/3:ℝ)
  let h (x) := R x * E x ^ (1/3:ℝ)
  have hf (x) : 0 ≤ f x := mul_nonneg (hl x) (Real.rpow_nonneg (he x).le _)
  have hh (x) : 0 ≤ h x := mul_nonneg (hr x) (Real.rpow_nonneg (he x).le _)
  have eq (x) : f x * h x = L x * R x * E x := by
    unfold f h
    rw [mul_mul_mul_comm, ← Real.rpow_add (he x), show (2/3:ℝ)+1/3 = 1 by norm_num,
      Real.rpow_one]
  have eqf (x) : f x ^ (3/2:ℝ) = L x ^ (3/2:ℝ) * E x := by
    unfold f
    rw [Real.mul_rpow (hl x) (Real.rpow_nonneg (he x).le _), ← Real.rpow_mul (he x).le,
      show (2/3:ℝ)*(3/2) = 1 by norm_num, Real.rpow_one]
  have eqh (x) : h x ^ (3:ℝ) = R x ^ 3 * E x := by
    unfold h
    rw [Real.mul_rpow (hr x) (Real.rpow_nonneg (he x).le _), ← Real.rpow_mul (he x).le,
      show (1/3:ℝ)*3 = 1 by norm_num, Real.rpow_one]
    norm_cast
  have conj : Real.HolderConjugate (3/2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  have ht := Real.inner_le_Lp_mul_Lq_of_nonneg F conj (fun x _ => hf x) (fun x _ => hh x)
  simp only [eq, eqf, eqh, show (1:ℝ)/(3/2) = 2/3 by norm_num] at ht
  have nn : 0 ≤ ∑ x ∈ F, L x ^ (3/2:ℝ) * E x :=
    sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hl x) _) (he x).le
  have nn' : 0 ≤ ∑ x ∈ F, R x ^ 3 * E x :=
    sum_nonneg fun x _ => mul_nonneg (pow_nonneg (hr x) _) (he x).le
  exact ht.trans (mul_le_mul (Real.rpow_le_rpow nn left (by norm_num))
    (Real.rpow_le_rpow nn' right (by norm_num)) (Real.rpow_nonneg nn' _)
    (Real.rpow_nonneg (nn.trans left) _))
end CollatzConjecture.RiseFlexHolder


namespace CollatzConjecture.RiseFlexHolder

open FitsWindowDeterminant RiseBlocks Finset
open RiseBlocks (wt)
noncomputable section

private theorem wt_app (a b : ℝ) (u v : List Bool) :
    wt a b (u ++ v) = wt a b u * wt a b v := by
  simp only [wt, List.count_append, pow_add]
  ring

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (true :: ·) ∪ (words n).image (false :: ·)

private theorem words_mem {n : ℕ} {w : List Bool} (h : w.length = n) : w ∈ words n := by
  subst n
  induction w with
  | nil => simp [words]
  | cons a t ih =>
    cases a
    · exact mem_union_right _ (mem_image_of_mem _ ih)
    · exact mem_union_left _ (mem_image_of_mem _ ih)

private theorem total (a b : ℝ) (n : ℕ) :
    ∑ w ∈ words n, wt a b w = (a+b)^n := by
  induction n with
  | zero => simp [words, wt]
  | succ n ih =>
    have sep : Disjoint ((words n).image (true :: ·)) ((words n).image (false :: ·)) := by
      rw [Finset.disjoint_left]
      simp
    have ia (c : Bool) : Set.InjOn (c :: ·) (↑(words n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    have hd (w : List Bool) : wt a b (true :: w) = a * wt a b w := by
      simp [wt, pow_succ]
      ring
    have ht (w : List Bool) : wt a b (false :: w) = b * wt a b w := by
      simp [wt, pow_succ]
      ring
    rw [words, sum_union sep, sum_image (ia true), sum_image (ia false)]
    simp only [hd, ht, ← Finset.mul_sum, ih, pow_succ]
    ring

abbrev P := wt 0.6042 0.3958
abbrev S := wt 0.8017 0.1983
abbrev Short := wt 0.609 0.391
def lp : ℝ := (0.6042:ℝ)^(3/2:ℝ) + (0.3958:ℝ)^(3/2:ℝ)
def T : ℝ := 0.9231
private abbrev TP := wt 0.6042 (0.3958*T)
private abbrev TS := wt 0.8017 (0.1983*T)
def rp : ℝ := (0.6042:ℝ)^3 + (0.3958*T)^3
def rs : ℝ := (0.8017:ℝ)^3 + (0.1983*T)^3

def mass (Q : ℕ) (w : List Bool) := P (w.take Q) * S (w.drop Q)

def tilted (Q g v : ℕ) (w : List Bool) :=
  mass Q w * T^(block w (Q-g) (g+v)).count false

theorem tilted_nonneg (Q g v : ℕ) (w : List Bool) : 0 ≤ tilted Q g v w := by
  unfold tilted mass P S wt T
  positivity

theorem mass_nonneg (Q : ℕ) (w : List Bool) : 0 ≤ mass Q w := by
  unfold mass P S wt
  positivity

theorem prefix_le_one {F : Finset (List Bool)} {Q : ℕ}
    (len : ∀ w ∈ F, w.length = Q) :
    ∑ w ∈ F, Short w ≤ 1 := by
  have sub : F ⊆ words Q := fun w hw => words_mem (len w hw)
  refine (sum_le_sum_of_subset_of_nonneg (f := Short) sub ?_).trans ?_
  · intros; unfold Short wt; positivity
  · unfold Short; rw [total]; norm_num

private theorem triple {F : Finset (List Bool)} {A B C : List Bool → List Bool}
    {i j k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sizes : ∀ w ∈ F, (A w).length = i ∧ (B w).length = j ∧ (C w).length = k)
    (inj : ∀ u ∈ F, ∀ v ∈ F, A u = A v → B u = B v → C u = C v → u = v) :
    ∑ w ∈ F, wt a b (A w) * (P (B w) * S (C w)) ≤ (a+b)^i := by
  let f (w : List Bool) := (A w, B w, C w)
  let g (t : List Bool × List Bool × List Bool) := wt a b t.1 * (P t.2.1 * S t.2.2)
  have sub : F.image f ⊆ words i ×ˢ (words j ×ˢ words k) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨e, e', e''⟩ := sizes w hw
    exact mem_product.mpr ⟨words_mem e, mem_product.mpr ⟨words_mem e', words_mem e''⟩⟩
  have hin : Set.InjOn f F := by
    intro u hu v hv eq
    simp only [f, Prod.mk.injEq] at eq
    exact inj u hu v hv eq.1 eq.2.1 eq.2.2
  change ∑ w ∈ F, g (f w) ≤ _
  rw [← sum_image hin]
  refine (sum_le_sum_of_subset_of_nonneg (f := g) sub ?_).trans ?_
  · intros; dsimp [g, P, S, wt]; positivity
  · simp only [sum_product, g, ← Finset.mul_sum, ← Finset.sum_mul, P, S, total]
    norm_num

private theorem decomp (i j k : ℕ) (w : List Bool) :
    mass (i+j+k) w = P (w.take i) * P (block w i j) * P (block w (i+j) k) *
      S (w.drop (i+j+k)) := by
  unfold mass P block
  rw [List.take_add, List.take_add, wt_app, wt_app]

private theorem recover {i j : ℕ} {u v : List Bool}
    (h : block u i j = block v i j) (e : u.drop (i+j) = v.drop (i+j)) :
    u.drop i = v.drop i := by
  unfold block at h
  rw [← List.drop_drop, ← List.drop_drop] at e
  exact (List.take_append_drop j (u.drop i)).symm.trans
    (by rw [h,e,List.take_append_drop])

theorem singleton_bound {F : Finset (List Bool)} {i L Q n : ℕ}
    (len : ∀ w ∈ F, w.length = n) (bound : Q ≤ n) (hi : i+L ≤ Q)
    (fix : ∀ w ∈ F, Fixed F w i L) :
    ∑ w ∈ F, mass Q w ≤ (0.6042:ℝ)^L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have ext := triple (F := F) (i := i) (j := k) (k := n-(i+L+k))
    (A := fun w => w.take i) (B := fun w => block w (i+L) k)
    (C := fun w => w.drop (i+L+k)) (a := 0.6042) (b := 0.3958)
    (by norm_num) (by norm_num)
    (by
      intro w hw
      simp only [block, List.length_take, List.length_drop, len w hw]
      exact ⟨by omega,by omega,trivial⟩)
    (fun u hu v hv hp hm hs => fix v hv u hu hp (recover hm hs))
  rw [show (0.6042:ℝ) + 0.3958 = 1 by norm_num, one_pow] at ext
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ext (by positivity : 0 ≤ (0.6042:ℝ)^L)).trans
    (mul_one _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun w hw => ?_
  have e : (block w i L).length = L := by
    rw [block, List.length_take, List.length_drop, len w hw]; omega
  have hP : P (block w i L) ≤ (0.6042:ℝ)^L := by
    unfold P wt
    conv_rhs => rw [← e, ← List.count_true_add_count_false, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.3958) (by norm_num : (0.3958:ℝ) ≤ 0.6042) _) (by positivity : (0:ℝ) ≤ (0.6042:ℝ)^((block w i L).count true))
  rw [decomp]
  convert mul_le_mul_of_nonneg_right hP
    (show 0 ≤ P (w.take i) * (P (block w (i+L) k) * S (w.drop (i+L+k))) by
      unfold P S wt; positivity) using 1
  ring

private theorem right_sum {F : Finset (List Bool)} {A B C D : List Bool → List Bool}
    {i j k l : ℕ}
    (sizes : ∀ w ∈ F, (A w).length = i ∧ (B w).length = j ∧ (C w).length = k ∧ (D w).length = l)
    (inj : ∀ u ∈ F, ∀ v ∈ F, A u = A v → B u = B v → C u = C v → D u = D v → u = v) :
    ∑ w ∈ F, (TP (A w) * TS (B w)) ^ 3 * (P (C w) * S (D w)) ≤ rp^i * rs^j := by
  let f (w : List Bool) := (A w, B w, C w, D w)
  let g (t : List Bool × List Bool × List Bool × List Bool) :=
    (TP t.1 * TS t.2.1)^3 * (P t.2.2.1 * S t.2.2.2)
  have sub : F.image f ⊆ words i ×ˢ (words j ×ˢ (words k ×ˢ words l)) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨e, e', e'', e'''⟩ := sizes w hw
    exact mem_product.mpr ⟨words_mem e, mem_product.mpr ⟨words_mem e',
      mem_product.mpr ⟨words_mem e'', words_mem e'''⟩⟩⟩
  have hin : Set.InjOn f F := by
    intro u hu v hv eq
    simp only [f, Prod.mk.injEq] at eq
    exact inj u hu v hv eq.1 eq.2.1 eq.2.2.1 eq.2.2.2
  change ∑ w ∈ F, g (f w) ≤ _
  rw [← sum_image hin]
  refine (sum_le_sum_of_subset_of_nonneg (f := g) sub ?_).trans ?_
  · intros; dsimp [g, TP, TS, P, S, wt, T]; positivity
  · have cube (a b : ℝ) (w : List Bool) : wt a b w ^ 3 = wt (a^3) (b^3) w := by
      unfold wt
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm _ 3, mul_comm _ 3]
    simp only [sum_product, g, TP, TS, P, S, mul_pow, cube, ← Finset.mul_sum, ← Finset.sum_mul, total]
    norm_num [rp,rs,T]

private theorem left_pow (w : List Bool) :
    P w ^ (3/2:ℝ) = wt ((0.6042:ℝ)^(3/2:ℝ)) ((0.3958:ℝ)^(3/2:ℝ)) w := by
  unfold P wt
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm (by positivity),
    Real.rpow_pow_comm (by positivity)]

theorem paired_bound {F : Finset (List Bool)} {i g v Q n : ℕ}
    (len : ∀ w ∈ F, w.length = n) (bound : Q+v ≤ n) (hk : i+g ≤ Q)
    (fst : ∀ w ∈ F, Fixed F w 0 i) (lst : ∀ w ∈ F, Fixed F w (Q-g) (g+v)) :
    ∑ w ∈ F, tilted Q g v w ≤ (lp^i)^(2/3:ℝ) * (rp^g * rs^v)^(1/3:ℝ) := by
  let j := Q - (i+g)
  have eq : Q = i+j+g := by unfold j; omega
  rw [eq] at bound lst ⊢
  let A := fun w : List Bool => w.take i
  let B := fun w => block w i j
  let C := fun w => block w (i+j) g
  let D := fun w => block w (i+j+g) v
  let E := fun w : List Bool => w.drop (i+j+g+v)
  have sizes (w) (hw : w ∈ F) :
      (A w).length = i ∧ (B w).length = j ∧ (C w).length = g ∧
      (D w).length = v ∧ (E w).length = n-(i+j+g+v) := by
    simp only [A,B,C,D,E,block,List.length_take,List.length_drop,len w hw]
    exact ⟨by omega,by omega,by omega,by omega,trivial⟩
  have left : ∑ w ∈ F, P (A w) ^ (3/2:ℝ) * (P (B w) * S (E w)) ≤ lp^i := by
    simp only [left_pow,lp]
    refine triple (B := B) (C := E) (j := j) (k := n-(i+j+g+v))
      (by positivity) (by positivity)
      (fun w hw => ⟨(sizes w hw).1, (sizes w hw).2.1, (sizes w hw).2.2.2.2⟩) ?_
    intro x hx y hy ha hb he
    have fixed := lst y hy
    rw [Nat.add_sub_cancel] at fixed
    apply fixed x hx
    · rw [List.take_add, List.take_add]
      exact congrArg₂ List.append ha hb
    · rw [← Nat.add_assoc (i+j) g v]
      exact he
  have right : ∑ w ∈ F, (TP (C w) * TS (D w)) ^ 3 * (P (B w) * S (E w)) ≤ rp^g * rs^v := by
    refine right_sum (A := C) (B := D) (C := B) (D := E) (k := j) (l := n-(i+j+g+v))
      (fun w hw => ⟨(sizes w hw).2.2.1, (sizes w hw).2.2.2.1,
        (sizes w hw).2.1, (sizes w hw).2.2.2.2⟩) ?_
    intro x hx y hy hc hd hb he
    apply fst y hy x hx (by simp)
    rw [zero_add]
    exact recover hb (recover hc (recover hd he))
  refine le_trans ?_ (RiseFlexHolder.weighted (fun _ => by unfold P wt; positivity)
    (fun _ => by unfold TP TS wt T; positivity) (fun _ => by unfold P S wt; positivity) left right)
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  have cut : block w (i+j) (g+v) = C w ++ D w := by
    unfold C D block
    rw [List.take_add, List.drop_drop]
  rw [tilted, Nat.add_sub_cancel, cut, List.count_append, pow_add, decomp,
    ← List.take_append_drop v (w.drop (i+j+g))]
  unfold A B C D E P S TP TS block
  rw [wt_app, List.drop_drop]
  simp only [wt, mul_pow]
  ring

end
end CollatzConjecture.RiseFlexHolder


namespace CollatzConjecture.RiseFlexScalar

open Real RiseFlexHolder

private theorem pos3 : 0 < log 3 := log_pos (by norm_num)

private theorem upper {a d e : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hb : d^100000 ≤ a^100000 * 3^e) :
    -log ((a : ℝ)/d) ≤ (e : ℝ)/100000 * log 3 := by
  have hr : (d : ℝ)^100000 ≤ (a : ℝ)^100000 * 3^e := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  norm_num at h
  linarith only [h]

private theorem lower {a d e : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hb : a^100000 * 3^e ≤ d^100000) :
    log ((a : ℝ)/d) ≤ -((e : ℝ)/100000) * log 3 := by
  have hr : (a : ℝ)^100000 * 3^e ≤ (d : ℝ)^100000 := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  norm_num at h
  linarith only [h]

private theorem odd_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x^3 ≤ y^2) : x^(3/2:ℝ) ≤ y := by
  apply (log_le_log_iff (by positivity) hy).mp
  rw [log_rpow hx]
  have k := log_le_log (by positivity) h
  rw [log_pow, log_pow] at k
  norm_num at k
  linarith only [k]

theorem lp_cost : log RiseFlexHolder.lp ≤ -(3/2)*0.20047*log 3 := by
  have h := lower (a := 71866) (d := 100000) (e := 30071)
    (by decide) (by decide) (by decide +kernel)
  have bound : RiseFlexHolder.lp ≤ (71866:ℝ)/100000 := by
    unfold RiseFlexHolder.lp
    exact (add_le_add
      (odd_power (by norm_num) (show (0:ℝ)<0.46965 by norm_num) (by norm_num))
      (odd_power (by norm_num) (show (0:ℝ)<0.24901 by norm_num) (by norm_num))).trans (by norm_num)
  refine (log_le_log (by unfold RiseFlexHolder.lp; positivity) bound).trans (h.trans ?_)
  norm_num
  linarith only [pos3]

theorem rp_cost : log rp ≤ -3*(0.20047+0.1975)*log 3 := by
  have h := lower (a := 26935) (d := 100000) (e := 119391)
    (by decide) (by decide) (by decide +kernel)
  have bound : rp ≤ (26935:ℝ)/100000 := by norm_num [rp,T]
  refine (log_le_log (by norm_num [rp,T]) bound).trans (h.trans ?_)
  norm_num

theorem rs_cost : log rs ≤ -3*0.1975*log 3 := by
  have h := lower (a := 5215) (d := 10000) (e := 59250)
    (by decide) (by decide) (by decide +kernel)
  have bound : rs ≤ (5215:ℝ)/10000 := by norm_num [rs,T]
  refine (log_le_log (by norm_num [rs,T]) bound).trans (h.trans ?_)
  norm_num

theorem tilt_cost : -log T ≤ (369/1000)*0.1975*log 3 := by
  have h := upper (a := 9231) (d := 10000) (e := 7285)
    (by decide) (by decide) (by decide +kernel)
  norm_num [T] at h ⊢
  linarith only [h,pos3]

end CollatzConjecture.RiseFlexScalar


namespace CollatzConjecture.RiseFlexMass

open FitsWindowDeterminant RiseBlocks RiseFlexHolder Finset

def triples (M Q h : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (2*h+1) ×ˢ (range (2*h+1) ×ˢ range (2*h+1))).filter
    (fun t => (2:ℤ)^Q < 2^(t.1+t.2.1+2)*3^M ∧ 1000*h ≤ 1000*(t.2.1+t.2.2)+3000)

private theorem untilt {Q g v h : ℕ} {w : List Bool}
    (cost : 1000*h + 369*(block w (Q-g) (g+v)).count false ≤ 1000*(g+v)+3000) :
    mass Q w ≤ tilted Q g v w * T⁻¹^((1000*(g+v)+3000-1000*h)/369) := by
  let b := (block w (Q-g) (g+v)).count false
  have cap : b ≤ (1000*(g+v)+3000-1000*h)/369 := by unfold b; omega
  calc
    _ = tilted Q g v w * T⁻¹^b := by
      unfold tilted b
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num [T]), one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [T]) cap)
      (tilted_nonneg Q g v w)

theorem paired {F : Finset (List Bool)} {i g v Q n h : ℕ}
    (len : ∀ w ∈ F, w.length = n) (bound : ∀ w ∈ F, Q+v ≤ n) (hk : i+g ≤ Q)
    (fst : ∀ w ∈ F, Fixed F w 0 i) (lst : ∀ w ∈ F, Fixed F w (Q-g) (g+v))
    (cost : ∀ w ∈ F, 1000*h + 369*(block w (Q-g) (g+v)).count false ≤ 1000*(g+v)+3000) :
    ∑ w ∈ F, mass Q w ≤
      ((RiseFlexHolder.lp^i)^(2/3:ℝ) * (rp^g * rs^v)^(1/3:ℝ)) *
        T⁻¹^((1000*(g+v)+3000-1000*h)/369) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · rw [sum_empty]
    unfold RiseFlexHolder.lp rp rs T
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (paired_bound len (bound w hw) hk fst lst) (by unfold T; positivity))
  rw [Finset.sum_mul]
  exact sum_le_sum fun x hx => untilt (cost x hx)

theorem retained {F : Finset (List Bool)} {D H M h Q n : ℕ}
    (hh : 3 ≤ h) (hQ : 4*h ≤ Q) (bound : Q ≤ n)
    (allowed : ∀ w ∈ F, RiseOffset.Eligible D H M h w)
    (cnt : ∀ w ∈ F, (w.take Q).count true = M)
    (total : ∀ w ∈ F, w.count true = M+h)
    (len : ∀ w ∈ F, w.length = n) :
    ∑ w ∈ F, mass Q w ≤ Q * (0.6042:ℝ)^(h-2) +
      ∑ t ∈ triples M Q h, ((RiseFlexHolder.lp^t.1)^(2/3:ℝ) *
        (rp^t.2.1 * rs^t.2.2)^(1/3:ℝ)) * T⁻¹^((1000*(t.2.1+t.2.2)+3000-1000*h)/369) := by
  classical
  let p := fun j w => Fixed F w j (h-2)
  let q := fun (t : ℕ × ℕ × ℕ) w => Q+t.2.2 ≤ n ∧ Fixed F w 0 t.1 ∧
    Fixed F w (Q-t.2.1) (t.2.1+t.2.2) ∧
    1000*h + 369*(block w (Q-t.2.1) (t.2.1+t.2.2)).count false ≤ 1000*(t.2.1+t.2.2)+3000
  let I := range (Q-(h-2)+1)
  have cv : ∀ w ∈ F, (∃ j ∈ I, p j w) ∨ (∃ t ∈ triples M Q h, q t w) := by
    intro w hw
    rcases RiseFlexSplit.mixed hh hQ bound allowed cnt total len hw with
      ⟨j,hj,fixed⟩ | ⟨i,g,v,hi,hg,hv,fits,det,left,right,cost⟩
    · exact Or.inl ⟨j,mem_range.mpr (by omega),fixed⟩
    · have size : 1000*h ≤ 1000*(g+v)+3000 := by omega
      exact Or.inr ⟨(i,g,v),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_product.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hg),mem_range.mpr (Nat.lt_succ_of_le hv)⟩⟩,
        det,size⟩,fits,left,right,cost⟩
  refine (RiseBlocks.cover_two (mass_nonneg Q) p q cv).trans (add_le_add ?_ ?_)
  · refine (sum_le_card_nsmul I _ ((0.6042:ℝ)^(h-2)) ?_).trans ?_
    · intro j hj
      have hj' := mem_range.mp hj
      apply singleton_bound (fun w hw => len w (mem_filter.mp hw).1) bound (i := j) (by omega)
      intro w hw v hv
      exact (mem_filter.mp hw).2 v (mem_filter.mp hv).1
    · rw [nsmul_eq_mul, show I.card = Q-(h-2)+1 from card_range _]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show Q-(h-2)+1 ≤ Q by omega)) (by positivity)
  · refine sum_le_sum fun t ht => ?_
    obtain ⟨hi,hgv⟩ := mem_product.mp (mem_filter.mp ht).1
    have hi' := mem_range.mp hi
    have hg' := mem_range.mp (mem_product.mp hgv).1
    apply paired (i := t.1) (g := t.2.1) (v := t.2.2) (h := h)
      (fun w hw => len w (mem_filter.mp hw).1) (fun w hw => (mem_filter.mp hw).2.1)
      (by omega)
    · intro w hw v hv
      exact (mem_filter.mp hw).2.2.1 v (mem_filter.mp hv).1
    · intro w hw v hv
      exact (mem_filter.mp hw).2.2.2.1 v (mem_filter.mp hv).1
    · exact fun w hw => (mem_filter.mp hw).2.2.2.2

end CollatzConjecture.RiseFlexMass

namespace CollatzConjecture.RiseFlexCut
open FitsWindowDeterminant RiseOffset

def Mark (D H M : ℕ) (u : ℤ) (w : List Bool) : Prop :=
  0 < u ∧ u < 3^M ∧ ∃ z, Runs w (2^H*u-1-D) z

theorem Mark.allowed {D H M h : ℕ} {u : ℤ} {w : List Bool}
    (mark : Mark D H M u w) (hc : w.count true = M+h) : Eligible D H M h w := by
  obtain ⟨hu, hu', y, path⟩ := mark
  refine ⟨u, hu, hu', y, ?_⟩
  rw [← hc]
  exact path.formula

theorem Mark.unique {D H M : ℕ} {u v : ℤ} {w : List Bool}
    (a : Mark D H M u w) (b : Mark D H M v w) (hc : M ≤ w.count true) : u = v := by
  obtain ⟨hu, hu', y, path⟩ := a
  obtain ⟨hv, hv', z, other⟩ := b
  exact unique_lift (q := []) (r := []) (y := y) (z := z) hc hu hu' hv hv'
    (by simpa using path) (by simpa using other)

private theorem runPrefix {a b : List Bool} {x y : ℤ}
    (r : Runs (a ++ b) x y) : ∃ z, Runs a x z := by
  induction a generalizing x with
  | nil => exact ⟨x, Runs.nil x⟩
  | cons t a ih =>
    cases t
    · cases r with
      | double p =>
        obtain ⟨z, q⟩ := ih p
        exact ⟨z, Runs.double q⟩
    · cases r with
      | inverseOdd e p =>
        obtain ⟨z, q⟩ := ih p
        exact ⟨z, Runs.inverseOdd e q⟩

theorem Mark.prefix {D H M : ℕ} {u : ℤ} {a b : List Bool}
    (mark : Mark D H M u (a ++ b)) : Mark D H M u a := by
  obtain ⟨hu, hu', y, path⟩ := mark
  exact ⟨hu, hu', runPrefix path⟩

end CollatzConjecture.RiseFlexCut
namespace CollatzConjecture.RiseFlexNumeric

open Real RiseFlexHolder RiseFlexScalar

private theorem pos2 : 0 < log 2 := log_pos (by norm_num)
private theorem pos3 : 0 < log 3 := log_pos (by norm_num)

private theorem ratio : log 3 ≤ 1.584963 * log 2 := by
  have hn : (3 : ℕ)^1000000 ≤ 2^1584963 := by decide +kernel
  have hr : (3 : ℝ)^1000000 ≤ 2^1584963 := by exact_mod_cast hn
  have h := log_le_log (by positivity) hr
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith only [h]

private theorem upper {a d e : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hb : d^100000 ≤ a^100000 * 3^e) :
    -log ((a : ℝ)/d) ≤ (e : ℝ)/100000 * log 3 := by
  have hr : (d : ℝ)^100000 ≤ (a : ℝ)^100000 * 3^e := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  norm_num at h
  linarith only [h]

private theorem lower {a d e : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hb : a^100000 * 3^e ≤ d^100000) :
    log ((a : ℝ)/d) ≤ -((e : ℝ)/100000) * log 3 := by
  have hr : (a : ℝ)^100000 * 3^e ≤ (d : ℝ)^100000 := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  norm_num at h
  linarith only [h]

private theorem shortA : -log 0.609 ≤ 0.45143 * log 3 := by
  have h := upper (a := 609) (d := 1000) (e := 45143) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem shortB : -log 0.391 ≤ 0.85476 * log 3 := by
  have h := upper (a := 391) (d := 1000) (e := 85476) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costA : -log 0.6042 ≤ 0.45863 * log 3 := by
  have h := upper (a := 6042) (d := 10000) (e := 45863) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costB : -log 0.3958 ≤ 0.84366 * log 3 := by
  have h := upper (a := 3958) (d := 10000) (e := 84366) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costC : -log 0.8017 ≤ 0.20119 * log 3 := by
  have h := upper (a := 8017) (d := 10000) (e := 20119) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem costD : -log 0.1983 ≤ 1.47275 * log 3 := by
  have h := upper (a := 1983) (d := 10000) (e := 147275) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem windowA : log 0.6042 ≤ -0.45862 * log 3 := by
  have h := lower (a := 6042) (d := 10000) (e := 45862) (by decide) (by decide)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem priceCap {i p s M : ℕ} (price : (2 : ℕ)^(i+p+s) ≤ 3^i)
    (cap : 10000*i ≤ 11100*M) : 1000000*(p+s) ≤ 649309*M := by
  have pr : (2 : ℝ)^(i+p+s) ≤ 3^i := by exact_mod_cast price
  have hp := log_le_log (by positivity) pr
  rw [log_pow, log_pow] at hp
  push_cast at hp
  have hb : (p : ℝ) + s ≤ 0.584963 * i := by
    apply le_of_mul_le_mul_right _ pos2
    linarith only [hp, mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg i)]
  have hc : 10000*(i : ℝ) ≤ 11100*M := by exact_mod_cast cap
  have fin : 1000000*((p : ℝ) + s) ≤ 649309*M := by
    linarith only [hb, hc, Nat.cast_nonneg (α := ℝ) M]
  exact_mod_cast fin

theorem short {M p : ℕ} (hp : 100000*p ≤ 64174*M) :
    ((0.609 : ℝ)^M * 0.391^p)⁻¹ ≤ (3 : ℝ)^((0.99997 : ℝ)*M) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_inv, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_rpow (by norm_num)]
  have hp' : 100000*(p : ℝ) ≤ 64174*M := by exact_mod_cast hp
  linarith only [mul_le_mul_of_nonneg_left shortA (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left shortB (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_right hp' pos3.le, mul_nonneg (Nat.cast_nonneg M) pos3.le]

private theorem longCost {M p h s : ℕ}
    (hp : 64174*M ≤ 100000*p) (hps : 1000000*(p+s) ≤ 649309*M)
    (hh : h = 4400*M/100000) :
    log (((0.6042 : ℝ)^M * 0.3958^p * (0.8017^h * 0.1983^s))⁻¹) ≤
      (1.020040 * M) * log 3 := by
  rw [log_inv, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  have hp' : 64174*(M : ℝ) ≤ 100000*p := by exact_mod_cast hp
  have hs' : 1000000*((p : ℝ)+s) ≤ 649309*M := by exact_mod_cast hps
  have hh' : (h : ℝ)*100000 ≤ 4400*M := by
    exact_mod_cast (show h*100000 ≤ 4400*M by rw [hh]; exact Nat.div_mul_le_self _ _)
  linarith only [mul_le_mul_of_nonneg_left costA (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left costB (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left costC (Nat.cast_nonneg h),
    mul_le_mul_of_nonneg_left costD (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_right hp' pos3.le, mul_le_mul_of_nonneg_right hs' pos3.le,
    mul_le_mul_of_nonneg_right hh' pos3.le, mul_nonneg (Nat.cast_nonneg M) pos3.le]

private theorem combine {M : ℕ} {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (cost : log X ≤ 1.020040 * M * log 3)
    (saving : log Y ≤ (2 - 0.020071 * M) * log 3) :
    X * Y ≤ (3*3) * (3 : ℝ)^((0.99997 : ℝ)*M) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hx.ne' hy.ne', log_mul (by positivity) (by positivity),
    log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num), log_rpow (by norm_num)]
  linarith only [cost, saving, mul_nonneg (Nat.cast_nonneg M) pos3.le]

theorem singleton {M p h s L : ℕ}
    (hp : 64174*M ≤ 100000*p) (hps : 1000000*(p+s) ≤ 649309*M)
    (hh : h = 4400*M/100000) (hl : L = 4400*M/100000-2) :
    ((0.6042 : ℝ)^M * 0.3958^p * (0.8017^h * 0.1983^s))⁻¹ * 0.6042^L ≤
      (3*3) * (3 : ℝ)^((0.99997 : ℝ)*M) := by
  apply combine (by positivity) (by positivity) (longCost hp hps hh)
  rw [log_pow]
  have hl' : 4400*(M : ℝ) ≤ L*100000+300000 := by
    exact_mod_cast (show 4400*M ≤ L*100000+300000 by omega)
  linarith only [mul_le_mul_of_nonneg_left windowA (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right hl' pos3.le, pos3, mul_nonneg (Nat.cast_nonneg M) pos3.le]

private theorem changeLength {M p i g : ℕ}
    (hp : 64174*M ≤ 100000*p)
    (det : (2 : ℤ)^(M+p) < 2^(i+g+2) * 3^M) :
    0.056777 * (M : ℝ) ≤ (i:ℝ) + g + 2 := by
  have hr : (2 : ℝ)^(M+p) < 2^(i+g+2) * 3^M := by exact_mod_cast det
  have ht := log_lt_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at ht
  push_cast at ht
  have hp' : 64174*(M : ℝ) ≤ 100000*p := by exact_mod_cast hp
  apply le_of_mul_le_mul_right _ pos2
  linarith only [ht, mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right hp' pos2.le]

theorem paired {M p h s i g v : ℕ}
    (hp : 64174*M ≤ 100000*p) (hps : 1000000*(p+s) ≤ 649309*M)
    (hh : h = 4400*M/100000)
    (det : (2 : ℤ)^(M+p) < 2^(i+g+2) * 3^M)
    (enough : 1000*h ≤ 1000*(g+v)+3000) :
    ((0.6042 : ℝ)^M * 0.3958^p * (0.8017^h * 0.1983^s))⁻¹ *
      (((RiseFlexHolder.lp^i)^(2/3:ℝ) * (rp^g * rs^v)^(1/3:ℝ)) *
        T⁻¹^((1000*(g+v)+3000-1000*h)/369)) ≤
      (3*3) * (3 : ℝ)^((0.99997 : ℝ)*M) := by
  have lp0 : 0 < RiseFlexHolder.lp := by unfold RiseFlexHolder.lp; positivity
  have rp0 : 0 < rp := by unfold rp T; positivity
  have rs0 : 0 < rs := by unfold rs T; positivity
  have T0 : 0 < T := by unfold T; positivity
  let b := (1000*(g+v)+3000-1000*h)/369
  have change : 1000*(h:ℝ)+369*(b:ℝ) ≤ 1000*((g:ℝ)+v)+3000 := by
    exact_mod_cast (show 1000*h+369*b ≤ 1000*(g+v)+3000 by unfold b; omega)
  have scale : 4400*(M:ℝ) ≤ h*100000+100000 := by
    exact_mod_cast (show 4400*M ≤ h*100000+100000 by omega)
  apply combine (by positivity) (by positivity) (longCost hp hps hh)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, log_inv]
  linarith only [mul_le_mul_of_nonneg_left lp_cost (Nat.cast_nonneg i),
    mul_le_mul_of_nonneg_left rp_cost (Nat.cast_nonneg g),
    mul_le_mul_of_nonneg_left rs_cost (Nat.cast_nonneg v),
    mul_le_mul_of_nonneg_left tilt_cost (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right (changeLength hp det) pos3.le,
    mul_le_mul_of_nonneg_right change pos3.le, mul_le_mul_of_nonneg_right scale pos3.le,
    pos3, mul_nonneg (Nat.cast_nonneg M) pos3.le]

end CollatzConjecture.RiseFlexNumeric

namespace CollatzConjecture.RiseFlexRate

open RiseFlexHolder

theorem priceCap {i p s M : ℕ} (price : (2:ℕ)^(i+p+s) ≤ 3^i)
    (cap : 10000*i ≤ 11100*M) : 1000000*(p+s) ≤ 649309*M :=
  RiseFlexNumeric.priceCap price cap

private theorem records {a p : ℕ} {x y z : ℝ} (ha : a ≤ p) (hy : y ≠ 0) :
    2^a*(x*y^(p-a)*z)⁻¹ = (x*y^p*z)⁻¹*(2*y)^a := by
  rw [show y^p = y^(p-a)*y^a by rw [← pow_add, Nat.sub_add_cancel ha], mul_pow,
    mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev]
  have cancel : (y^a)⁻¹*y^a = 1 := inv_mul_cancel₀ (pow_ne_zero a hy)
  linear_combination -2^a * z⁻¹ * (y^(p-a))⁻¹ * x⁻¹ * cancel

theorem absorb (a : ℕ) : (2*0.3958:ℝ)^a ≤ (RiseFlexHolder.lp^a)^(2/3:ℝ) := by
  have sq (x : ℝ) (hx : 0 ≤ x) : (x^(3/2:ℝ))^2 = x^3 := by
    rw [← Real.rpow_mul_natCast hx, show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  have left : (0.467:ℝ) ≤ (0.6042:ℝ)^(3/2:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq _ (by norm_num)]
    norm_num
  have right : (0.248:ℝ) ≤ (0.3958:ℝ)^(3/2:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq _ (by norm_num)]
    norm_num
  have price : (2*0.3958:ℝ)^(3/2:ℝ) ≤ RiseFlexHolder.lp := by
    refine le_trans ?_ (add_le_add left right)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq _ (by norm_num)]
    norm_num
  have gain := Real.rpow_le_rpow (by positivity) price (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_mul (by positivity), show (3/2:ℝ)*(2/3) = 1 by norm_num,
    Real.rpow_one] at gain
  rw [← Real.rpow_pow_comm (by unfold RiseFlexHolder.lp; positivity)]
  exact pow_le_pow_left₀ (by positivity) gain a

theorem short {M p a : ℕ} (ha : a ≤ p) (hp : 100000*p ≤ 64174*M) :
    2^a * ((0.609:ℝ)^M * 0.391^(p-a))⁻¹ ≤ (3:ℝ)^((0.99997:ℝ)*M) := by
  have eq := records (x := (0.609:ℝ)^M) (y := 0.391) (z := 1) ha (by norm_num)
  simp only [mul_one] at eq
  rw [eq]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (RiseFlexNumeric.short hp)

theorem singleton {M p h s L a : ℕ} (ha : a ≤ p)
    (hp : 64174*M ≤ 100000*p) (hps : 1000000*(p+s) ≤ 649309*M)
    (hh : h = 4400*M/100000) (hl : L = 4400*M/100000-2) :
    2^a * ((0.6042:ℝ)^M * 0.3958^(p-a) * (0.8017^h * 0.1983^s))⁻¹ * 0.6042^L ≤
      (3*3) * (3:ℝ)^((0.99997:ℝ)*M) := by
  rw [records ha (by norm_num), mul_right_comm]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (RiseFlexNumeric.singleton hp hps hh hl)

theorem paired {M p h s i g v a : ℕ} (ha : a ≤ p)
    (hp : 64174*M ≤ 100000*p) (hps : 1000000*(p+s) ≤ 649309*M)
    (hh : h = 4400*M/100000)
    (det : (2:ℤ)^(M+(p-a)) < 2^(i+g+2)*3^M)
    (enough : 1000*h ≤ 1000*(g+v)+3000) :
    2^a * ((0.6042:ℝ)^M * 0.3958^(p-a) * (0.8017^h * 0.1983^s))⁻¹ *
      (((RiseFlexHolder.lp^i)^(2/3:ℝ) * (rp^g * rs^v)^(1/3:ℝ)) *
        T⁻¹^((1000*(g+v)+3000-1000*h)/369)) ≤
      (3*3) * (3:ℝ)^((0.99997:ℝ)*M) := by
  have full : (2:ℤ)^(M+p) < 2^(i+a+g+2)*3^M := by
    have h := mul_lt_mul_of_pos_right det (show (0:ℤ) < 2^a by positivity)
    rwa [← pow_add, mul_right_comm _ ((3:ℤ)^M), ← pow_add, show M+(p-a)+a=M+p by omega,
      show i+g+2+a=i+a+g+2 by omega] at h
  have lp0 : 0 < RiseFlexHolder.lp := by unfold RiseFlexHolder.lp; positivity
  have rp0 : 0 < rp := by unfold rp T; positivity
  have rs0 : 0 < rs := by unfold rs T; positivity
  have T0 : 0 < T := by unfold T; positivity
  refine le_trans ?_ (RiseFlexNumeric.paired hp hps hh full enough)
  rw [records ha (by norm_num), pow_add RiseFlexHolder.lp,
    Real.mul_rpow (x := RiseFlexHolder.lp^i) (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absorb a)
    (by positivity)) (by positivity)).trans_eq ?_
  ac_rfl

end CollatzConjecture.RiseFlexRate
namespace CollatzConjecture.RiseFlexCut

private theorem splitOdds {n : ℕ} {w : List Bool} (h : n ≤ w.count true) :
    ∃ a b : List Bool, w = a ++ b ∧ a.count true = n := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, Nat.le_antisymm (Nat.zero_le _) h⟩
  | append_singleton w t ih =>
    by_cases hw : n ≤ w.count true
    · obtain ⟨a, c, rfl, ha⟩ := ih hw
      exact ⟨a, c ++ [t], List.append_assoc .., ha⟩
    · refine ⟨_, [], (List.append_nil _).symm, ?_⟩
      rw [List.count_append] at h ⊢
      have : [t].count true ≤ 1 := List.count_le_length
      omega

private theorem coarse {l i : ℕ} (price : (2 : ℕ)^l ≤ 3^i) : l*5 ≤ 8*i := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ((2 : ℕ)^l)^5 := pow_mul ..
    _ ≤ (3^i)^5 := Nat.pow_le_pow_left price _
    _ = (3^5)^i := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2^8)^i := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul ..).symm

theorem cut {A D H M : ℕ} {u : ℤ} {w : List Bool} (mark : Mark D H M u w)
    (depth : M < w.count true) (cap : 10000*w.count true ≤ 11100*M)
    (price : (2 : ℕ)^(A+w.length) ≤ 3^(w.count true)) :
    (∃ p ≤ M, 100000*(p+A) ≤ 64174*M ∧ ∃ a, Mark D H M u a ∧
      a.length = M+p ∧ a.count true = M) ∨
    (∃ p ≤ M, ∃ s ≤ M, 64174*M ≤ 100000*(p+A) ∧ 1000000*(p+A+s) ≤ 649309*M ∧
      ∃ a, Mark D H M u a ∧ a.length = M+p+4400*M/100000+s ∧
        (a.take (M+p)).count true = M ∧ a.count true = M+4400*M/100000) := by
  obtain ⟨a, b, rfl, ha⟩ := splitOdds depth.le
  let p := a.length - M
  have al : a.length = M+p := (Nat.add_sub_of_le (ha ▸ List.count_le_length)).symm
  by_cases cheap : 100000*(p+A) ≤ 64174*M
  · exact Or.inl ⟨p, by omega, cheap, a, mark.prefix, al, ha⟩
  have enough : 4400*M/100000 ≤ b.count true := by
    have t := coarse price
    rw [List.length_append, List.count_append, ha] at t
    have : b.count true ≤ b.length := List.count_le_length
    omega
  obtain ⟨c, d, rfl, hc⟩ := splitOdds enough
  let s := c.length - 4400*M/100000
  have cl : c.length = 4400*M/100000+s := (Nat.add_sub_of_le (hc ▸ List.count_le_length)).symm
  have total : 1000000*(p+A+s) ≤ 649309*M := by
    refine RiseFlexRate.priceCap ?_ cap
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) price
    rw [List.length_append, List.length_append, List.count_append, List.count_append, ha, hc]
    have : d.count true ≤ d.length := List.count_le_length
    omega
  rw [← List.append_assoc] at mark
  refine Or.inr ⟨p, by omega, s, by omega, by omega, total, a ++ c, mark.prefix, ?_, ?_, ?_⟩
  · rw [List.length_append, al, cl, ← add_assoc]
  · rw [← al, List.take_left, ha]
  · rw [List.count_append, ha, hc]

end CollatzConjecture.RiseFlexCut

namespace CollatzConjecture.RiseFlexCount

open RiseFlexCut RiseFlexHolder RiseFlexMass Finset
open RiseBlocks (wt cover_two)
noncomputable section

private def rate (M : ℕ) : ℝ := (3:ℝ)^((0.99997:ℝ)*M)

private theorem shortWords {A M p : ℕ} {F : Finset (List Bool)}
    (hp : 100000*(p+A) ≤ 64174*M)
    (hl : ∀ w ∈ F, w.length = M+p)
    (hc : ∀ w ∈ F, w.count true = M) :
    2^A * (F.card : ℝ) ≤ rate M := by
  let z := (0.609:ℝ)^M * 0.391^p
  have hz : 0 < z := by unfold z; positivity
  have eq : ∑ w ∈ F, Short w = F.card * z := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro w hw
    have hf := List.count_true_add_count_false w
    rw [hl w hw, hc w hw] at hf
    unfold Short wt
    rw [hc w hw, show w.count false = p by omega]
  have hh := prefix_le_one hl
  rw [eq] at hh
  rw [← le_div_iff₀ hz, one_div] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^A)).trans ?_
  simpa only [Nat.add_sub_cancel, z, rate] using RiseFlexRate.short (by omega : A ≤ p+A) hp

private theorem triples_card {M Q h : ℕ} (hl : 2*h+1 ≤ M) :
    ((triples M Q h).card : ℝ) ≤ (M:ℝ)^3 := by
  have ht : (triples M Q h).card ≤
      (range (2*h+1) ×ˢ (range (2*h+1) ×ˢ range (2*h+1))).card := card_filter_le _ _
  rw [card_product, card_product, card_range] at ht
  exact_mod_cast ht.trans (show (2*h+1)*((2*h+1)*(2*h+1)) ≤ M^3 by
    rw [← mul_assoc, ← pow_two, ← pow_succ]
    exact Nat.pow_le_pow_left hl 3)

private theorem longWords {A D M p s h L : ℕ} {F : Finset (List Bool)} {H : ℕ}
    (large : 20000 ≤ M) (hp : 64174*M ≤ 100000*(p+A))
    (hps : 1000000*(p+A+s) ≤ 649309*M)
    (hh : h = 4400*M/100000) (hL : L = 4400*M/100000-2)
    (hl : ∀ w ∈ F, w.length = M+p+h+s)
    (hc : ∀ w ∈ F, (w.take (M+p)).count true = M)
    (ct : ∀ w ∈ F, w.count true = M+h)
    (legal : ∀ w ∈ F, RiseOffset.Eligible D H M h w) :
    2^A * (F.card : ℝ) ≤ 27 * (M:ℝ)^3 * rate M := by
  let z := (0.6042:ℝ)^M * 0.3958^p * (0.8017^h * 0.1983^s)
  have hz : 0 < z := by unfold z; positivity
  have eq : ∑ w ∈ F, mass (M+p) w = F.card * z := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro w hw
    have hc' := hc w hw
    have cl := hl w hw
    have hd := List.count_append (a := true) (l₁ := w.take (M+p)) (l₂ := w.drop (M+p))
    rw [List.take_append_drop, ct w hw, hc'] at hd
    have lt := List.count_true_add_count_false (w.take (M+p))
    have ld := List.count_true_add_count_false (w.drop (M+p))
    rw [List.length_take, cl, hc'] at lt
    rw [List.length_drop, cl] at ld
    unfold mass P S wt
    rw [hc', show (w.take (M+p)).count false = p by omega,
      show (w.drop (M+p)).count true = h by omega,
      show (w.drop (M+p)).count false = s by omega]
  have ma := retained (by omega) (by omega) (by omega) legal hc ct hl
  rw [eq, show h-2=L by omega] at ma
  have hr : 0 ≤ rate M := by unfold rate; positivity
  have t := mul_le_mul_of_nonneg_left ma (show (0:ℝ) ≤ 2^A * z⁻¹ by positivity)
  rw [show (2:ℝ)^A*z⁻¹*((F.card:ℝ)*z) = 2^A*F.card by field_simp,
    mul_add, mul_left_comm ((2:ℝ)^A * z⁻¹), Finset.mul_sum] at t
  have s1 : 2^A * z⁻¹ * (0.6042:ℝ)^L ≤ (3*3) * rate M := by
    simpa only [Nat.add_sub_cancel, z, rate] using RiseFlexRate.singleton (by omega : A ≤ p+A) hp hps hh hL
  refine t.trans ((add_le_add
    (mul_le_mul_of_nonneg_left s1 (by positivity)) (sum_le_card_nsmul _ _ ((3*3) * rate M) ?_)).trans ?_)
  · intro a ha
    have det := (mem_filter.mp ha).2.1
    have det' : (2:ℤ)^(M+((p+A)-A)) < 2^(a.1+a.2.1+2)*3^M := by
      rwa [Nat.add_sub_cancel]
    simpa only [Nat.add_sub_cancel, z, rate] using RiseFlexRate.paired (by omega : A ≤ p+A) hp hps hh det' (mem_filter.mp ha).2.2
  · rw [nsmul_eq_mul, ← add_mul]
    have hp' : (p:ℝ) ≤ M := by exact_mod_cast (show p ≤ M by omega)
    have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hq : (↑(M+p : ℕ) : ℝ) + ((triples M (M+p) h).card:ℝ) ≤ 3*(M:ℝ)^3 := by
      push_cast
      nlinarith [triples_card (Q := M+p) (M := M) (h := h) (by omega),le_self_pow₀ hm (by decide : (3:ℕ) ≠ 0)]
    calc
      _ ≤ 3*(M:ℝ)^3 * ((3*3) * rate M) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by ring

private theorem byWords {A D M H : ℕ} {U : Finset ℤ} {B : ℝ}
    (R : List Bool → Prop)
    (many : ∀ w, R w → M ≤ w.count true)
    (goal : ∀ F : Finset (List Bool), (∀ w ∈ F, R w) → 2^A * (F.card:ℝ) ≤ B)
    (ex : ∀ u ∈ U, ∃ a, Mark D H M u a ∧ R a) :
    2^A * (U.card:ℝ) ≤ B := by
  classical
  choose! a ha using ex
  have inj : Set.InjOn a U := by
    intro u hu v hv eq
    have h := ha u hu
    rw [eq] at h
    exact h.1.unique (ha v hv).1 (many _ h.2)
  rw [← card_image_of_injOn inj]
  apply goal
  intro w hw
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
  exact (ha u hu).2

private def small (A D H M p : ℕ) (u : ℤ) : Prop :=
  100000*(p+A) ≤ 64174*M ∧ ∃ a, Mark D H M u a ∧ a.length = M+p ∧ a.count true = M

private def big (A D H M : ℕ) (t : ℕ × ℕ) (u : ℤ) : Prop :=
  64174*M ≤ 100000*(t.1+A) ∧ 1000000*(t.1+A+t.2) ≤ 649309*M ∧
    ∃ a, Mark D H M u a ∧ a.length = M+t.1+4400*M/100000+t.2 ∧
      (a.take (M+t.1)).count true = M ∧ a.count true = M+4400*M/100000

private theorem smallBound {A D M p H : ℕ} {U : Finset ℤ}
    (ok : ∀ u ∈ U, small A D H M p u) : 2^A * (U.card:ℝ) ≤ rate M := by
  rcases U.eq_empty_or_nonempty with e|⟨u,hu⟩
  · rw [e,card_empty,Nat.cast_zero,mul_zero]; unfold rate; positivity
  apply byWords (D := D) (H := H) (M := M) (fun w => w.length = M+p ∧ w.count true = M)
    (fun _ hw => hw.2.ge)
  · intro F hf
    exact shortWords (ok u hu).1 (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2)
  · exact fun v hv => (ok v hv).2

private theorem bigBound {A D M H : ℕ} {t : ℕ × ℕ} {U : Finset ℤ}
    (large : 20000 ≤ M) (ok : ∀ u ∈ U, big A D H M t u) :
    2^A * (U.card:ℝ) ≤ 27 * (M:ℝ)^3 * rate M := by
  rcases U.eq_empty_or_nonempty with e|⟨u,hu⟩
  · rw [e,card_empty,Nat.cast_zero,mul_zero]; unfold rate; positivity
  let h := 4400*M/100000
  apply byWords (D := D) (H := H) (M := M) (fun w => w.length = M+t.1+h+t.2 ∧
    (w.take (M+t.1)).count true = M ∧ w.count true = M+h ∧
      RiseOffset.Eligible D H M h w)
    (fun w hw => (Nat.le_add_right M h).trans hw.2.2.1.ge)
  · intro F hf
    exact longWords (L := 4400*M/100000-2) large (ok u hu).1 (ok u hu).2.1 rfl rfl
      (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2.1)
      (fun w hw => (hf w hw).2.2.1) (fun w hw => (hf w hw).2.2.2)
  · intro v hv
    obtain ⟨w, mark, l, c, d⟩ := (ok v hv).2.2
    exact ⟨w, mark, l, c, d, mark.allowed d⟩

theorem count {A D M H : ℕ} {U : Finset ℤ} (large : 20000 ≤ M)
    (paths : ∀ u ∈ U, ∃ w : List Bool, Mark D H M u w ∧ M < w.count true ∧
      10000*w.count true ≤ 11100*M ∧ (2:ℕ)^(A+w.length) ≤ 3^(w.count true)) :
    2^A * (U.card:ℝ) ≤ 112 * (M:ℝ)^5 * (3:ℝ)^((0.99997:ℝ)*M) := by
  classical
  let I := range (M+1)
  have cv : ∀ u ∈ U, (∃ p ∈ I, small A D H M p u) ∨ (∃ t ∈ I ×ˢ I, big A D H M t u) := by
    intro u hu
    obtain ⟨w, mark, depth, cap, price⟩ := paths u hu
    rcases RiseFlexCut.cut mark depth cap price with ⟨p,hp,ok⟩ | ⟨p,hp,s,hs,ok⟩
    · exact Or.inl ⟨p, mem_range.mpr (by omega), ok⟩
    · exact Or.inr ⟨(p,s), mem_product.mpr
        ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ok⟩
  have c := cover_two (f := fun _ => (2:ℝ)^A) (by intros; positivity)
    (small A D H M) (big A D H M) cv
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ ((2:ℝ)^A)] at c
  refine c.trans ((add_le_add (sum_le_card_nsmul I _ (rate M) ?_)
    (sum_le_card_nsmul (I ×ˢ I) _ (27*(M:ℝ)^3*rate M) ?_)).trans ?_)
  · intro p _
    exact smallBound (fun u hu => (mem_filter.mp hu).2)
  · intro t _
    exact bigBound large (fun u hu => (mem_filter.mp hu).2)
  · rw [nsmul_eq_mul, nsmul_eq_mul, card_product, show I.card = M+1 from card_range _]
    push_cast
    change _ ≤ 112 * (M:ℝ)^5 * rate M
    have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hr : 0 ≤ rate M := by unfold rate; positivity
    calc
      _ = ((M:ℝ)+1 + ((M:ℝ)+1)^2 * (27*(M:ℝ)^3)) * rate M := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hr
        have h1 : (M:ℝ)+1 ≤ 2*M := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (M:ℝ) ≤ (M:ℝ)^5 := le_self_pow₀ hm (by decide)
        nlinarith only [h1,h3,mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (M:ℝ)^3),hm]

end
end CollatzConjecture.RiseFlexCount


namespace CollatzConjecture.RiseFlexBridge

open Function RiseShadow FitsWindowDeterminant

def Pay (N k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ q+(N+5) < shortcutOddCount j y ∧
    10000*shortcutOddCount j y ≤ 10000*q+11100*(N+5)

def Word (M u : ℕ) : Prop :=
  ∃ (a d : ℕ) (w : List Bool) (z : ℤ), d < 2^a ∧ a ≤ M ∧
    Runs w (2^(4*M+82+a)*(u:ℤ)-1-d) z ∧ M < w.count true ∧
    10000*w.count true ≤ 11100*M ∧ (2:ℕ)^(a+w.length) ≤ 3^w.count true

private theorem concat {p t : List Bool} {x y z : ℤ} (a : Runs p x y)
    (b : Runs t y z) : Runs (p++t) x z := by
  induction a with
  | nil => exact b
  | double _ ih => exact .double (ih b)
  | inverseOdd edge _ ih => exact .inverseOdd edge (ih b)

theorem signed {x y : ℕ} {w : List Bool} (path : Run x w y) :
    Runs w (x:ℤ) (y:ℤ) := by
  induction path with
  | nil => exact .nil _
  | double _ ih =>
    push_cast
    exact concat ih (.double (.nil _))
  | inverseOdd _ edge ih =>
    exact concat ih (.inverseOdd (by omega) (.nil _))

private theorem room {M r m y u : ℕ} (height : m+1 = 2^(4*M+82)*u)
    (hu : 0 < u) (cash : 5308443*y ≤ 4*m+2) (cap : 10000*r ≤ 11100*M) :
    3^r + y < m+1 := by
  have big : 2*3^r < m+1 := by
    rw [height]
    calc
      _ ≤ 2*(2^2)^r := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) r)
      _ = 2^(2*r+1) := by rw [← pow_mul, pow_succ']
      _ < 2^(4*M+82) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hu
  omega

theorem displacement {m mq q x : ℕ} {p : List Bool}
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq p x) (cnt : p.count true = q) :
    ∃ d < 2^p.count false, x+1+d = 2^p.count false*(m+1) := by
  obtain ⟨lo,hi⟩ := RisePrice.scaled rise path
  have coeff : (2^p.length*3^q)*(m+1) =
      (3^q*2^q)*(2^p.count false*(m+1)) := by
    rw [← List.count_true_add_count_false, cnt, pow_add]
    ring
  rw [cnt,coeff] at lo hi
  have pos : 0 < (3:ℕ)^q*2^q := by positivity
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left lo pos)
  have upper := Nat.le_of_mul_le_mul_left hi pos
  exact ⟨d,by omega,hd.symm⟩

theorem budget {M a : ℕ} {w : List Bool}
    (cap : 10000*w.count true ≤ 11100*M) (gain : (2:ℕ)^(a+w.length) ≤ 3^w.count true) :
    a ≤ M := by
  have h : (2:ℕ)^((a+w.length)*5) ≤ 2^(8*w.count true) := by
    rw [pow_mul, pow_mul 2 8]
    refine (Nat.pow_le_pow_left gain 5).trans ?_
    rw [← pow_mul, Nat.mul_comm _ 5, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  have := List.count_true_add_count_false w
  omega

theorem bridge {N k : ℕ} (h : Pay N k) : Word (N+5) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,_,rise,_,cash,hit,deep,cap⟩ := h
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  obtain ⟨t,path,ct⟩ := RiseCount.reversePath j y
  rw [hit] at path
  obtain ⟨p,w,x,rfl,cnt,pre,tail⟩ := RiseCount.split_run path (by omega : q ≤ t.count true)
  rw [List.count_append,cnt] at ct
  have hc : 10000*w.count true ≤ 11100*(N+5) := by omega
  obtain ⟨d,hd,shift⟩ := displacement rise pre cnt
  have large := room (y := y) height hu (by omega) hc
  have gain := (RisePrice.paid large rise path (by rw [List.count_append,cnt])).2
  have val : (2:ℕ)^(p.count false+w.length) ≤ 3^w.count true := by
    rw [List.length_append, ← List.count_true_add_count_false p, cnt, List.count_append,
      cnt, Nat.add_assoc, pow_add 2 q, pow_add 3 q] at gain
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^q*3^q)
    convert gain.le using 1 <;> ring
  refine ⟨p.count false,d,w,y,hd,budget hc val,?_,by omega,hc,val⟩
  have eq : x+1+d = 2^(4*(N+5)+82+p.count false)*RiseCount.number N k := by
    rw [shift,height,← mul_assoc,← pow_add,Nat.add_comm (p.count false)]
  have cast : (x:ℤ)+1+d = 2^(4*(N+5)+82+p.count false)*(RiseCount.number N k:ℤ) :=
    by exact_mod_cast eq
  rw [← cast,show (x:ℤ)+1+d-1-d = x by ring]
  exact signed tail

end CollatzConjecture.RiseFlexBridge


namespace CollatzConjecture.RiseFlexUnion
open RiseFlexCut RiseCount Finset

def Seen (M a d : ℕ) (u : ℤ) : Prop :=
  ∃ w : List Bool, Mark d (4*M+82+a) M u w ∧ M < w.count true ∧
    10000*w.count true ≤ 11100*M ∧ (2:ℕ)^(a+w.length) ≤ 3^w.count true

private theorem sum_cover {α : Type} {U : Finset ℤ} {I : Finset α}
    (R : α → ℤ → Prop) [∀ a, DecidablePred (R a)]
    (h : ∀ u ∈ U, ∃ a ∈ I, R a u) :
    (U.card:ℝ) ≤ ∑ a ∈ I, ((U.filter (R a)).card:ℝ) := by
  have sub : U ⊆ I.biUnion fun a => U.filter (R a) := by
    intro u hu
    obtain ⟨a,ha,r⟩ := h u hu
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hu,r⟩⟩
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

theorem shifts {M a : ℕ} {U : Finset ℤ} {D : Finset ℕ} {B : ℝ}
    (large : 20000 ≤ M) (size : (D.card:ℝ) ≤ B * 2^a)
    (paths : ∀ u ∈ U, ∃ d ∈ D, Seen M a d u) :
    (U.card:ℝ) ≤ B * (112 * (M:ℝ)^5 * (3:ℝ)^((0.99997:ℝ)*M)) := by
  classical
  let W := 112 * (M:ℝ)^5 * (3:ℝ)^((0.99997:ℝ)*M)
  have p : 0 < (2:ℝ)^a := by positivity
  apply le_of_mul_le_mul_left _ p
  refine (mul_le_mul_of_nonneg_left (sum_cover (Seen M a) paths) p.le).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_card_nsmul D _ W ?_).trans ?_
  · intro d _
    apply RiseFlexCount.count (D := d) (H := 4*M+82+a) large
    exact fun u hu => (mem_filter.mp hu).2
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right size (by unfold W; positivity)).trans_eq
      (by unfold W; ring)

theorem records {N : ℕ} {K : Finset ℕ} {D : ℕ → Finset ℕ} {B : ℝ}
    (large : 20000 ≤ N+5) (nonneg : 0 ≤ B)
    (size : ∀ a ≤ N+5, ((D a).card:ℝ) ≤ B * 2^a)
    (fits : ∀ k ∈ K, SparseCylinderFitsCount.Fits N k)
    (words : ∀ k ∈ K, ∃ a ≤ N+5, ∃ d ∈ D a, Seen (N+5) a d (number N k)) :
    (K.card:ℝ) ≤ B * (224 * ((N+5:ℕ):ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ))) := by
  classical
  let M := N+5
  let u := fun k => (number N k:ℤ)
  let R := fun a z => ∃ d ∈ D a, Seen M a d z
  let W := (3:ℝ)^((0.99997:ℝ)*M)
  have inj : Set.InjOn u K := by
    intro k hk l hl eq
    exact number_inj (fits k hk) (fits l hl) (by simpa only [u,Int.ofNat_inj] using eq : number N k = number N l)
  rw [← card_image_of_injOn inj]
  have cv : ∀ z ∈ K.image u, ∃ a ∈ range (M+1), R a z := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,d,hd,h⟩ := words k hk
    exact ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),d,hd,h⟩
  refine (sum_cover R cv).trans ((sum_le_card_nsmul _ _ (B*(112*(M:ℝ)^5*W)) ?_).trans ?_)
  · intro a ha
    exact shifts large (size a (Nat.le_of_lt_succ (mem_range.mp ha)))
      (fun z hz => (mem_filter.mp hz).2)
  · rw [nsmul_eq_mul, card_range]
    have hm : ((M+1:ℕ):ℝ) ≤ 2*(M:ℝ) := by
      exact_mod_cast (show M+1 ≤ 2*M by unfold M; omega)
    change _ ≤ B * (224 * (M:ℝ)^6 * W)
    exact (mul_le_mul_of_nonneg_right hm (by unfold W; positivity)).trans_eq (by ring)

theorem all_heights {N : ℕ} {K : Finset ℕ} (large : 20000 ≤ N+5)
    (paid : ∀ k ∈ K, RiseFlexBridge.Pay N k) :
    (K.card:ℝ) ≤ 224 * ((N+5:ℕ):ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ)) := by
  rw [← one_mul (224 * _ * _)]
  apply records (D := fun a => range (2^a)) large (by norm_num)
    (fun a _ => by simp) (fun k hk => (paid k hk).1)
  intro k hk
  obtain ⟨a,d,w,z,hd,ha,path,more,cap,gain⟩ := RiseFlexBridge.bridge (paid k hk)
  obtain ⟨_,pos,lt⟩ := data (paid k hk).1
  exact ⟨a,ha,d,mem_range.mpr hd,w,⟨by exact_mod_cast pos,by exact_mod_cast lt,z,path⟩,
    more,cap,gain⟩

#print axioms all_heights
end CollatzConjecture.RiseFlexUnion


namespace CollatzConjecture.RiseFlexHigh

open Function RiseShadow FitsWindowDeterminant

def Pay (N Q k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, Q ≤ q ∧ q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j+1] y = mq ∧ Even (shortcutStep^[j] y) ∧
    q+(N+5) < shortcutOddCount (j+1) y ∧
    10000*shortcutOddCount (j+1) y ≤ 10000*q+11100*(N+5)

def Word (M Q u : ℕ) : Prop :=
  ∃ (a d : ℕ) (w : List Bool) (z : ℤ), 0 < d ∧ d < 2^a ∧
    (d:ℝ) ≤ (a+1:ℝ)*2^a*(2/3)^Q ∧ a ≤ M ∧
    Runs w (2^(4*M+82+a)*(u:ℤ)-1-d) z ∧ M < w.count true ∧
    10000*w.count true ≤ 11100*M ∧ (2:ℕ)^(a+w.length) ≤ 3^w.count true

theorem Pay.ordinary {N Q k : ℕ} (h : Pay N Q k) : RiseFlexBridge.Pay N k := by
  obtain ⟨fit,q,mq,j,y,_,hq,rise,hy,cash,hit,_,deep,cap⟩ := h
  exact ⟨fit,q,mq,j+1,y,hq,rise,hy,cash,hit,deep,cap⟩

theorem Word.ordinary {M Q u : ℕ} (h : Word M Q u) : RiseFlexBridge.Word M u := by
  obtain ⟨a,d,w,z,_,hd,_,ha,run,deep,cap,cost⟩ := h
  exact ⟨a,d,w,z,hd,ha,run,deep,cap,cost⟩

theorem bridge {N Q k : ℕ} (pos : 1 ≤ Q) (h : Pay N Q k) :
    Word (N+5) Q (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,hq,_,rise,_,cash,hit,ev,deep,cap⟩ := h
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  obtain ⟨t,path,head,ct⟩ := RiseCount.Dfirst hit ev
  obtain ⟨p,w,x,rfl,cnt,pre,tail⟩ := RiseCount.split_run path (by omega : q ≤ t.count true)
  rw [List.count_append,cnt] at ct
  have hc : 10000*w.count true ≤ 11100*(N+5) := by omega
  have ne : p ≠ [] := by rintro rfl; simp at cnt; omega
  have first : p.head? ≠ some true := by
    cases p with
    | nil => contradiction
    | cons b p => simp at head; simp [head]
  obtain ⟨record,shift⟩ := (transfer_cleared (m := 972*k+67) first
    (by rw [cnt]; exact rise)).mp pre
  have bound := RisePolynomial.dist_bound (Q := Q) record rfl (by omega)
  have big : 2*3^w.count true < 972*k+67+1 := by
    rw [height]
    calc
      _ ≤ 2*(2^2)^w.count true :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(2*w.count true+1) := by rw [← pow_mul, pow_succ']
      _ < 2^(4*(N+5)+82) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hu
  have gain := (RisePrice.paid (M := w.count true) (by omega) rise path
    (by rw [List.count_append,cnt])).2
  have val : (2:ℕ)^(p.count false+w.length) ≤ 3^w.count true := by
    rw [List.length_append, ← List.count_true_add_count_false p, cnt, List.count_append,
      cnt, Nat.add_assoc, pow_add 2 q, pow_add 3 q] at gain
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^q*3^q)
    convert gain.le using 1 <;> ring
  let d := RiseShadow.dist p
  refine ⟨p.count false,d,w,y,record.positive ne,record.bound,bound,
    RiseFlexBridge.budget hc val,?_,by omega,hc,val⟩
  have eq : x+1+d = 2^(4*(N+5)+82+p.count false)*RiseCount.number N k := by
    unfold d
    rw [shift,height,← mul_assoc,← pow_add,Nat.add_comm (p.count false)]
  have cast : (x:ℤ)+1+d = 2^(4*(N+5)+82+p.count false)*(RiseCount.number N k:ℤ) :=
    by exact_mod_cast eq
  rw [← cast,show (x:ℤ)+1+d-1-d = x by ring]
  exact RiseFlexBridge.signed tail

end CollatzConjecture.RiseFlexHigh


namespace CollatzConjecture.RiseFlexCombine

open Function Finset RiseCount

def Pay (N Q k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, Q ≤ q ∧ q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j+1] y = mq ∧ Even (shortcutStep^[j] y) ∧
    10000*shortcutOddCount (j+1) y ≤ 10000*q+11100*(N+5)

theorem split {N Q k : ℕ} (paid : Pay N Q k) :
    Contact N Q k ∨ RiseFlexHigh.Pay N Q k := by
  obtain ⟨fit,q,mq,j,y,hq,hi,rise,pos,cash,hit,ev,cap⟩ := paid
  rcases le_or_gt (shortcutOddCount (j+1) y) (q+(N+5)) with h | h
  · exact .inl ⟨fit,q,mq,j,y,hq,hi,rise,pos,cash,hit,ev,h⟩
  · exact .inr ⟨fit,q,mq,j,y,hq,hi,rise,pos,cash,hit,ev,h,cap⟩

theorem high {N Q : ℕ} {K : Finset ℕ} (large : 20000 ≤ N+5) (pos : 1 ≤ Q)
    (paid : ∀ k ∈ K, RiseFlexHigh.Pay N Q k) :
    (K.card:ℝ) ≤ (((N+5:ℕ):ℝ)+1)*(2/3)^Q *
      (224 * ((N+5:ℕ):ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ))) := by
  let D (a : ℕ) := Icc 1 ⌊((a:ℝ)+1)*2^a*(2/3)^Q⌋₊
  apply RiseFlexUnion.records (D := D) large (by positivity) _ (fun k hk => (paid k hk).1)
  · intro k hk
    obtain ⟨a,d,w,z,hpos,_,bound,ha,path,more,cap,gain⟩ := RiseFlexHigh.bridge pos (paid k hk)
    obtain ⟨_,hu,lt⟩ := data (paid k hk).1
    exact ⟨a,ha,d,mem_Icc.mpr ⟨hpos,Nat.le_floor bound⟩,w,
      ⟨by exact_mod_cast hu,by exact_mod_cast lt,z,path⟩,more,cap,gain⟩
  · intro a ha
    unfold D
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [mul_right_comm _ ((2:ℝ)^a)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_left (by exact_mod_cast ha) _) (by positivity)) (by positivity)

theorem all_heights {N Q : ℕ} {K : Finset ℕ} (large : 20000 ≤ N+5) (pos : 1 ≤ Q)
    (paid : ∀ k ∈ K, Pay N Q k) :
    (K.card:ℝ) ≤ (1875 * (3:ℝ)^(N+5) + (((N+5:ℕ):ℝ)+1) *
      (224 * ((N+5:ℕ):ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ)))) * (2/3)^Q := by
  classical
  have low := RiseCount.all_heights (K := K.filter (Contact N Q)) (N := N) pos
    (fun _ h => (mem_filter.mp h).2)
  have late := high (K := K.filter fun k => ¬ Contact N Q k) large pos (by
    intro k hk
    obtain ⟨mem,notLow⟩ := mem_filter.mp hk
    exact (split (paid k mem)).resolve_left notLow)
  have both := add_le_add low late
  rw [← Nat.cast_add, card_filter_add_card_filter_not] at both
  exact both.trans_eq (by ring)

open Real Filter

theorem absorb {M : ℕ} (large : 10000000 ≤ M) :
    ((M:ℝ)+1) * (224 * (M:ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*M)) ≤ (3:ℝ)^M := by
  have hm : 10000000 ≤ (M:ℝ) := by exact_mod_cast large
  have hp : 0 < (M:ℝ) := by linarith only [hm]
  have logM : log M ≤ (M:ℝ)/1000000 + 20 := by
    have h := log_le_sub_one_of_pos (show 0 < (M:ℝ)/1000000 by positivity)
    rw [log_div hp.ne' (by norm_num)] at h
    have c := log_le_log (by norm_num) (show (1000000:ℝ) ≤ 2^20 by norm_num)
    rw [log_pow] at c
    norm_num at c
    linarith only [h,c,log_two_lt_d9]
  have logC : log 448 ≤ 9 := by
    have c := log_le_log (by norm_num) (show (448:ℝ) ≤ 2^9 by norm_num)
    rw [log_pow] at c
    norm_num at c
    linarith only [c,log_two_lt_d9]
  calc
    _ ≤ 2*(M:ℝ) * (224 * (M:ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*M)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity)
    _ = 448 * (M:ℝ)^7 * (3:ℝ)^((0.99997:ℝ)*M) := by ring
    _ ≤ _ := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_rpow (by norm_num), log_pow]
      push_cast
      linarith only [hm,logM,logC,mul_le_mul_of_nonneg_left log_three_gt_d9.le hp.le]

theorem uniform {N Q : ℕ} {K : Finset ℕ} (large : 10000000 ≤ N+5) (pos : 1 ≤ Q)
    (paid : ∀ k ∈ K, Pay N Q k) :
    (K.card:ℝ) ≤ 1876 * (3:ℝ)^(N+5) * (2/3)^Q := by
  refine (all_heights (by omega) pos paid).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [absorb large]) (by positivity)

theorem eventual : ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → ∀ K : Finset ℕ,
    (∀ k ∈ K, Pay N Q k) → (K.card:ℝ) ≤ 1876 * (3:ℝ)^(N+5) * (2/3)^Q := by
  filter_upwards [eventually_ge_atTop 10000000] with N large Q pos K paid
  exact uniform (by omega) pos paid

#print axioms all_heights
#print axioms uniform

end CollatzConjecture.RiseFlexCombine





namespace CollatzConjecture.RiseFlexSmall

open Finset Real RiseProjection

private theorem binomial {l M b : ℕ} (hl : l ≤ M) (hb : 17*b ≤ 10*M) :
    ((l+b).choose l:ℝ) ≤ (3:ℝ)^((0.964:ℝ)*M) := by
  have pos : 0 < ((l+b).choose l:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  apply (Real.log_le_log_iff pos (by positivity)).mp
  rw [Real.log_rpow (by norm_num)]
  have tang := RiseBinomial.tangent l b (μ := (3/2:ℝ)) (by norm_num)
  rw [show (3/2:ℝ)/(3/2-1) = 3 by norm_num, Real.log_div (by norm_num) (by norm_num)] at tang
  have near := log_le_log (by positivity) (show (3:ℝ)^5 ≤ 2^8 by norm_num)
  rw [log_pow, log_pow] at near
  norm_num at near
  have low : (l:ℝ) ≤ M := by exact_mod_cast hl
  have cut : 17*(b:ℝ) ≤ 10*M := by exact_mod_cast hb
  have pos3 : 0 ≤ log 3 := Real.log_nonneg (by norm_num)
  linarith only [tang, mul_le_mul_of_nonneg_left near (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right low pos3, mul_le_mul_of_nonneg_right cut pos3,
    mul_nonneg (Nat.cast_nonneg M) pos3]

private theorem cutoff (M : ℕ) (hm : 16 ≤ M) :
    ∃ b : ℕ, 2^b*2^M ≤ 3^M ∧ 3^M < 2^(M+b+1) ∧ M ≤ 2*b ∧ 17*b ≤ 10*M := by
  let n := Nat.log 2 (3^M)
  have lo : 2^n ≤ 3^M := Nat.pow_log_le_self 2 (by positivity)
  have hi : 3^M < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have g : M ≤ n := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) M).trans_lt hi))
  have low : 19*M < (n+1)*12 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ((2:ℕ)^19)^M := pow_mul ..
      _ ≤ (3^12)^M := Nat.pow_le_pow_left (by decide) _
      _ = (3^M)^12 := by rw [← pow_mul, ← pow_mul, mul_comm 12]
      _ < (2^(n+1))^12 := Nat.pow_lt_pow_left hi (by decide)
      _ = _ := (pow_mul ..).symm
  have up : n*17 ≤ 27*M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ((2:ℕ)^n)^17 := pow_mul ..
      _ ≤ (3^M)^17 := Nat.pow_le_pow_left lo _
      _ = (3^17)^M := by rw [← pow_mul, ← pow_mul, mul_comm M]
      _ ≤ (2^27)^M := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul ..).symm
  exact ⟨n-M, by rw [← pow_add,Nat.sub_add_cancel g]; exact lo,
    by rw [Nat.add_sub_of_le g]; exact hi, by omega, by omega⟩

theorem sharp {N d : ℕ} {K : Finset ℕ} (hm : 16 ≤ N+5) (hn : d ≤ N)
    (inj : Set.InjOn (fun k => k % 3^d) (↑K))
    (paid : ∀ k ∈ K, RiseProjection.AnyHeight N k) :
    (K.card:ℝ) ≤ (32/5308443^2:ℝ)*3^(d+5) + 5*(3:ℝ)^((0.964:ℝ)*((N+5:ℕ):ℝ)) := by
  obtain ⟨b,_,cut,_,ratio⟩ := cutoff (N+5) hm
  by_cases large : 3*b ≤ 2*(d+5)
  · let f := fun k : ℕ => (972*k+68) % 3^(d+5)
    have fi : Set.InjOn f (↑K) := by
      intro k hk j hj e
      have ht : 972*k+67 ≡ 972*j+67 [MOD 3^(d+5)] := Nat.ModEq.add_right_cancel' 1 e
      exact inj hk hj ((FitsInverseCount.target_mod_iff d k j).mp ht)
    have mem : ∀ u ∈ K.image f, Bought (N+5) (d+5) u := by
      intro u hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      exact bought _ (paid k hk)
    have h := RiseStopMass.projected cut large mem
    rw [card_image_of_injOn fi] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (binomial (l := d+5) (by omega) ratio) (by norm_num)))
  · have size : K.card ≤ 3^d := by
      rw [← card_range (3^d)]
      exact card_le_card_of_injOn (fun k => k % 3^d)
        (fun k _ => mem_range.mpr (Nat.mod_lt _ (by positivity))) inj
    have depth : (d:ℝ) ≤ 0.964*((N+5:ℕ):ℝ) := by
      have hh : 1000*d ≤ 964*(N+5) := by omega
      have h' : 1000*(d:ℝ) ≤ 964*((N+5:ℕ):ℝ) := by exact_mod_cast hh
      linarith only [h']
    have hz : (K.card:ℝ) ≤ (3:ℝ)^((0.964:ℝ)*((N+5:ℕ):ℝ)) := by
      refine le_trans (by exact_mod_cast size : (K.card:ℝ) ≤ (3:ℝ)^d) ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) depth
    exact le_add_of_nonneg_of_le (by positivity)
      (hz.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

end CollatzConjecture.RiseFlexSmall


namespace CollatzConjecture.RiseFlexDensity
open Function Finset Real

def Pay (N k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ 10000*shortcutOddCount j y ≤ 10000*q+11100*(N+5)

theorem split {N k : ℕ} (pay : Pay N k) :
    RiseProjection.AnyHeight N k ∨ RiseFlexBridge.Pay N k := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := pay
  rcases le_or_gt (shortcutOddCount j y) (q+(N+5)) with h | h
  · exact .inl ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,h⟩
  · exact .inr ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,h,ct⟩

theorem distinct {N d : ℕ} {K : Finset ℕ} (large : 20000 ≤ N+5) (hn : d ≤ N)
    (inj : Set.InjOn (fun k => k % 3^d) (↑K))
    (paid : ∀ k ∈ K, Pay N k) :
    (K.card:ℝ) ≤ (32/5308443^2:ℝ)*3^(d+5) +
      229*((N+5:ℕ):ℝ)^6*(3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ)) := by
  classical
  have low := RiseFlexSmall.sharp (K := K.filter (RiseProjection.AnyHeight N))
    (by omega : 16 ≤ N+5) hn (inj.mono (fun _ h => (mem_filter.mp h).1))
    (fun _ h => (mem_filter.mp h).2)
  have late := RiseFlexUnion.all_heights
    (K := K.filter fun k => ¬ RiseProjection.AnyHeight N k) large (by
    intro k hk
    obtain ⟨mem,neg⟩ := mem_filter.mp hk
    exact (split (paid k mem)).resolve_left neg)
  have both := add_le_add low late
  rw [← Nat.cast_add, card_filter_add_card_filter_not] at both
  have lp : 1 ≤ ((N+5:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N+5 by omega)
  have h : (3:ℝ)^((0.964:ℝ)*((N+5:ℕ):ℝ)) ≤
      ((N+5:ℕ):ℝ)^6*(3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ)) :=
    (rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ lp))
  linarith only [both,h]

def Occupied (N d a : ℕ) : Prop := ∃ k, k % 3^d = a ∧ Pay N k

theorem count {N d : ℕ} {U : Finset ℕ} (large : 20000 ≤ N+5) (hn : d ≤ N)
    (paid : ∀ a ∈ U, Occupied N d a) :
    (U.card:ℝ) ≤ (32/5308443^2:ℝ)*3^(d+5) +
      229*((N+5:ℕ):ℝ)^6*(3:ℝ)^((0.99997:ℝ)*((N+5:ℕ):ℝ)) := by
  unfold Occupied at paid
  choose! k addr ok using paid
  have inj : Set.InjOn k (↑U) := by
    intro a ha b hb eq
    rw [← addr a ha, ← addr b hb, eq]
  rw [← card_image_of_injOn inj]
  apply distinct large hn
  · intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    change k a % 3^d = k b % 3^d at eq
    rw [addr a ha, addr b hb] at eq
    exact congrArg k eq
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ok a ha

private theorem scale {M l t : ℕ} (hm : 0 < M)
    (deep : ((0.99997:ℝ)*M+t)*log 3+6*log M ≤ (l:ℝ)*log 3) :
    (3:ℝ)^t * ((M:ℝ)^6 * (3:ℝ)^((0.99997:ℝ)*M)) ≤ (3:ℝ)^l := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_rpow (by norm_num), log_pow]
  push_cast
  linarith only [deep]

theorem fraction {N d : ℕ} {U : Finset ℕ} (large : 20000 ≤ N+5) (hd : 11 ≤ d) (hn : d ≤ N)
    (paid : ∀ a ∈ U, Occupied N d a)
    (deep : ((0.99997:ℝ)*((N+5:ℕ):ℝ)+35)*log 3+6*log ((N+5:ℕ):ℝ) ≤
        ((d+5:ℕ):ℝ)*log 3) :
    (U.card:ℝ) < (0.00005:ℝ)*3^(d-11) := by
  have h := count large hn paid
  have b := scale (M := N+5) (l := d+5) (t := 35) (by omega) (by simpa using deep)
  have eq : (3:ℝ)^(d+5) = 3^(d-11)*3^16 := by
    rw [← pow_add,show d-11+16=d+5 by omega]
  rw [eq] at h b
  linarith only [h,b,show 0 < (3:ℝ)^(d-11) by positivity]

theorem ceiling {N d : ℕ} (large : 20000 ≤ N+5) (hd : 11 ≤ d) (hn : d ≤ N)
    (full : ∀ a < 3^d, a % 3^11 = 1 → Occupied N d a) :
    ((d+5:ℕ):ℝ)*log 3 < ((0.99997:ℝ)*((N+5:ℕ):ℝ)+22)*log 3+
      6*log ((N+5:ℕ):ℝ) := by
  let f := fun i : ℕ => 1+3^11*i
  have inj : Injective f := fun i j eq => by unfold f at eq; omega
  have cv : ∀ a ∈ (range (3^(d-11))).image f, Occupied N d a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have h := Nat.mul_le_mul_left (3^11) (Nat.succ_le_of_lt (mem_range.mp hi))
    rw [← pow_add, Nat.add_sub_of_le hd,Nat.mul_succ] at h
    unfold f
    exact full _ (by omega) (by rw [Nat.add_mul_mod_self_left]; decide)
  have h := count large hn cv
  rw [card_image_of_injective _ inj,card_range,Nat.cast_pow,Nat.cast_ofNat] at h
  by_contra! deep
  have b := scale (M := N+5) (l := d+5) (t := 22) (by omega) (by simpa using deep)
  have eq : (3:ℝ)^(d+5) = 3^(d-11)*3^16 := by
    rw [← pow_add,show d-11+16=d+5 by omega]
  rw [eq] at h b
  linarith only [h,b,show 0 < (3:ℝ)^(d-11) by positivity]

theorem near_full {N d : ℕ} {U : Finset ℕ} (large : 10000000 ≤ N+5) (hd : 11 ≤ d)
    (hn : d ≤ N) (paid : ∀ a ∈ U, Occupied N d a)
    (deep : 99999*(N+5) ≤ 100000*(d+5)) :
    (U.card:ℝ) < (0.00005:ℝ)*3^(d-11) := by
  apply fraction (by omega) hd hn paid
  let M := N+5
  have hm : 10000000 ≤ (M:ℝ) := by exact_mod_cast large
  have hp : 0 < (M:ℝ) := by linarith only [hm]
  have logM : log M ≤ (M:ℝ)/1000000 + 20 := by
    have h := log_le_sub_one_of_pos (show 0 < (M:ℝ)/1000000 by positivity)
    rw [log_div hp.ne' (by norm_num)] at h
    have c := log_le_log (by norm_num) (show (1000000:ℝ) ≤ 2^20 by norm_num)
    rw [log_pow] at c
    norm_num at c
    linarith only [h,c,log_two_lt_d9]
  have dd : 99999*(M:ℝ) ≤ 100000*((d+5:ℕ):ℝ) := by exact_mod_cast deep
  change ((0.99997:ℝ)*(M:ℝ)+35)*log 3 + 6*log M ≤ _
  linarith only [hm,logM,mul_le_mul_of_nonneg_right dd (log_pos (by norm_num : (1:ℝ)<3)).le,
    mul_le_mul_of_nonneg_left log_three_gt_d9.le hp.le,log_three_lt_d9]

#print axioms fraction
#print axioms ceiling
#print axioms near_full
end CollatzConjecture.RiseFlexDensity
