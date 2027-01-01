import Collatz.Community.Ledger.ShortcutBasics

/-!
# S46. Finite-window obstruction to the first ordinary orbit cover

For arbitrary horizons I,L take a positive multiple of 3^L lying at
−1 modulo 2^(I+63). It has no earlier representative at any meeting
with i ≤ I and j ≤ i+L. Nor can such a meeting reach the ray
2^63 p−5 with 2^40 p ≤ n. The clock restrictions are essential.
-/

namespace CollatzConjecture.OrbitHorizon
open Function
local notation "T" => shortcutStep
local notation "S" => shortcutSlope

variable {n x i j k l p r : ℕ}

private theorem slope (k x : ℕ) : 0 < S k x ∧ S k x ∣ 3^k := by
  induction k generalizing x with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (T x)
    rw [shortcutSlope,pow_succ']
    split
    · exact ⟨by omega,Nat.mul_dvd_mul (by decide) b⟩
    exact ⟨by omega,Nat.mul_dvd_mul (dvd_refl _) b⟩

private theorem bounds (k x : ℕ) :
    S k x * (x+1) ≤ 2^k * (T^[k] x + 1) ∧
    2^k * (T^[k] x + 1) ≤ S k x * x + 3^k := by
  induction k generalizing x with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    have h := ih (T x)
    have b := Nat.le_of_dvd (Nat.pow_pos (by decide)) (slope k (T x)).2
    have small := Nat.mul_le_mul_left (S k (T x))
      (show (if Even x then 1 else 3) * (x+1) ≤ 2*(T x+1) by
        unfold shortcutStep; simp only [Nat.even_iff]; split <;> omega)
    have big := Nat.mul_le_mul_left (S k (T x))
      (show 2*T x ≤ (if Even x then 1 else 3) * x + 1 by
        unfold shortcutStep; simp only [Nat.even_iff]; split <;> omega)
    rw [Nat.mul_left_comm, Nat.mul_left_comm _ 2] at small
    rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_left_comm _ (if Even x then 1 else 3),
        Nat.mul_one] at big
    rw [shortcutSlope,pow_succ',pow_succ',iterate_succ_apply]
    simp only [Nat.mul_assoc]
    omega

private theorem all_odd (h : 2^i ∣ n+1) :
    2^i * (T^[i] n + 1) = 3^i * (n+1) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    obtain ⟨r,e⟩ := h
    rw [pow_succ', Nat.mul_assoc] at e
    have a : T n + 1 = 2^i * (3*r) := by
      unfold shortcutStep
      rw [Nat.mul_left_comm _ 3]
      simp only [Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,pow_succ',pow_succ',Nat.mul_assoc,
      ih (n:=T n) ⟨_,a⟩,a,e]
    ring

private theorem peak {t : ℕ} (b : k ≤ i)
    (h : 2^i * (t+1) = 3^i * (n+1)) :
    3^k*(n+1) ≤ 2^k*(t+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=2) (n:=m) (by decide))
  rw [pow_add,pow_add,Nat.mul_right_comm,Nat.mul_right_comm (3^k),Nat.mul_comm _ (2^m),
    Nat.mul_comm _ (3^m)] at h
  rw [h]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

private theorem block (i : ℕ) (h : x < 2^l * r) :
    2^i * (T^[i+l] x + 1) < S (i+l) x * r + 3^i := by
  induction l generalizing x r with
  | zero =>
    simp only [pow_zero,one_mul] at h
    simp only [Nat.add_zero]
    apply lt_of_le_of_lt (bounds i x).2
    have := Nat.mul_lt_mul_of_pos_left h (slope i x).1
    omega
  | succ l ih =>
    have c : T x < 2^l * ((if Even x then 1 else 3)*r) := by
      rw [pow_succ',Nat.mul_assoc] at h
      rw [Nat.mul_left_comm]
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    rw [Nat.add_succ i l, iterate_succ_apply,shortcutSlope,Nat.mul_comm (if Even x then 1 else 3),
      Nat.mul_assoc]
    exact ih c

/-- A meeting from the long odd run forces a large dyadic multiple
    below the other start, with a sharp bound on the remainder. -/
theorem remainder (h : 2^i ∣ n+1) (d : 3^l ∣ n)
    (e : T^[i+l] x = T^[i] n) :
    ∃ u a, x = 2^l*u+a ∧ (a+1)*n ≤ 2^l*u := by
  have m : S (i+l) x ∣ 3^i*n := by
    apply Nat.dvd_trans (slope (i+l) x).2
    rw [pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) d
  obtain ⟨u,f⟩ := m
  have lo : 2^l*u ≤ x := by
    by_contra! lt
    have b := block i lt
    rw [e,all_odd h,Nat.mul_add,f,Nat.mul_one] at b
    omega
  obtain ⟨a,m⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨u,a,m,?_⟩
  have b := (bounds (i+l) x).1
  rw [e,pow_add,Nat.mul_comm (2^i),Nat.mul_assoc,all_odd h,Nat.mul_add (3^i),f,
    Nat.mul_one,Nat.mul_add (2^l),Nat.mul_left_comm (2^l) (S (i+l) x)] at b
  conv_lhs at b => arg 2; rw [m,Nat.add_assoc]
  rw [Nat.mul_add] at b
  have upper := Nat.le_of_add_le_add_left b
  apply Nat.le_of_mul_le_mul_left _ (slope (i+l) x).1
  rw [← Nat.mul_assoc, Nat.mul_left_comm (S (i+l) x) (2^l),← f,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right n upper

theorem minimal (h : 2^i ∣ n+1) (d : 3^l ∣ n) (bound : j ≤ i+l)
    (e : T^[j] x = T^[i] n) : n ≤ x := by
  rcases Nat.le_total j i with b|b
  · have c := peak b (all_odd h)
    rw [← e] at c
    have g := Nat.mul_le_mul_right x (Nat.le_of_dvd (Nat.pow_pos (by decide)) (slope j x).2)
    have big := (bounds j x).2
    apply Nat.le_of_mul_le_mul_left (c:=3^j) _ (Nat.pow_pos (by decide))
    rw [Nat.mul_succ] at c
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨u,a,f,g⟩ := remainder h
    ((Nat.pow_dvd_pow 3 (by omega : r ≤ l)).trans d) e
  rw [Nat.succ_mul] at g
  omega

private theorem slope_last (k x : ℕ) :
    S (k+1) x = S k x * (if Even (T^[k] x) then 1 else 3) := by
  induction k generalizing x with
  | zero => simp [shortcutSlope]; rfl
  | succ k ih => rw [shortcutSlope,ih,shortcutSlope,iterate_succ_apply,Nat.mul_assoc]

private def Before (x : ℕ) : Prop := (x+1)%9=0 ∨ (x+1)%9=3 ∨ (x+1)%9=5
private def Once (x : ℕ) : Prop := Before x ∨ (x+1)%9=2

private theorem new_even (h : Even x) :
    (Once x → ¬9 ∣ T x+1) ∧ (Before x → Once (T x)) := by
  unfold Once Before shortcutStep
  rw [ite_eq_left h]
  rw [Nat.even_iff] at h
  omega

private theorem new_odd (h : ¬Even x) :
    (Before x → Before (T x)) ∧ (Once x → Once (T x)) ∧
      2*(T x+1)=3*(x+1) := by
  unfold Once Before shortcutStep
  rw [ite_eq_right h]
  rw [Nat.even_iff] at h
  omega

/-- Until the third even step, the residue of the translated value
    cannot acquire more factors of three than the elapsed time. -/
private theorem budget (init : (x+1)%9=5) (k : ℕ) :
    (3^k < 27*S k x → ¬3^(k+1) ∣ T^[k] x+1) ∧
    (3^k < 9*S k x → Once (T^[k] x)) ∧
    (3^k < 3*S k x → Before (T^[k] x)) := by
  induction k with
  | zero =>
    simp only [iterate_zero_apply,pow_zero]
    unfold Once Before
    omega
  | succ k ih =>
    rw [iterate_succ_apply',slope_last,pow_succ' 3 (k+1),pow_succ' 3 k]
    split
    next h =>
      obtain ⟨no,f⟩ := new_even h
      refine ⟨?_,fun b => f (ih.2.2 (by omega)),?_⟩
      · intro b d
        exact no (ih.2.1 (by omega)) ((Nat.mul_dvd_mul (dvd_refl 3)
          (Nat.dvd_mul_right 3 (3^k))).trans d)
      · have z := Nat.le_of_dvd (Nat.pow_pos (by decide)) (slope k x).2
        omega
    next h =>
      obtain ⟨g,f,u⟩ := new_odd h
      refine ⟨?_,fun b => f (ih.2.1 (by omega)),fun b => g (ih.2.2 (by omega))⟩
      intro b d
      apply ih.1 (by omega)
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
      rw [pow_succ',←u]
      exact d.trans (Nat.dvd_mul_left _ _)

private theorem before_ray (h : 0 < p) :
    T^[63] (2^63*p-5) + 5 = 3^42*p := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.mul_succ,show 2^63*u+2^63-5=2^63-5+2^63*u by omega,
    shortcutIterate_add_pow,
    show T^[63] (2^63-5) = 3^42-5 by decide +kernel,
    show S 63 (2^63-5) = 3^42 by decide +kernel,Nat.mul_succ]
  omega

private theorem after_ray (h : 0 < p) (low : 2^40*p ≤ n) (hi : j+40 ≤ i)
    (a : 2^i ∣ n+1) : T^[j+63] (2^63*p-5) ≠ T^[i] n := by
  intro eq
  rw [iterate_add_apply] at eq
  let y := T^[63] (2^63*p-5)
  have t : y+5 = 3^42*p := before_ray h
  have cost : 27*S j y ≤ 3^j := by
    by_contra! no
    have missing := (budget (x:=y) (by omega) j).1 no
    apply missing
    change T^[j] y = T^[i] n at eq
    rw [eq]
    apply (Nat.Coprime.pow (j+1) i (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    rw [all_odd a]
    exact (Nat.pow_dvd_pow 3 (by omega : j+1 ≤ i)).trans (Nat.dvd_mul_right _ _)
  have c := peak hi (all_odd a)
  change T^[j] y = T^[i] n at eq
  rw [← eq,pow_add,pow_add,Nat.mul_comm (2^j),Nat.mul_assoc (2^40),
    Nat.mul_assoc (3^j)] at c
  have m := Nat.mul_le_mul_right y cost
  rw [Nat.mul_assoc] at m
  have g := (bounds j y).2
  have final : 27 * (3^40*(n+1)) ≤ 2^40 * (y+27) := by
    apply Nat.le_of_mul_le_mul_left (c:=3^j) _ (Nat.pow_pos (by decide))
    rw [Nat.mul_left_comm (3^j) 27,Nat.mul_left_comm (3^j) (2^40),Nat.mul_add (3^j),
      Nat.mul_comm (3^j) 27]
    omega
  omega

/-- No affordable ray hit exists in this clock rectangle, even at
    the inclusive price and allowing the second arm l extra steps. -/
theorem no_affordable (h : 2^(i+63) ∣ n+1) (d : 3^l ∣ n) (bound : j ≤ i+l)
    (pos : 0 < p) (price : 2^40*p ≤ n) : T^[j] (2^63*p-5) ≠ T^[i] n := by
  have a : 2^i ∣ n+1 := (Nat.pow_dvd_pow 2 (by omega : i ≤ i+63)).trans h
  by_cases start : j < 63
  · intro eq
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : j+1 ≤ 63)
    have y : T^[r+1+i] n = T^[63] (2^63*p-5) := by
      rw [iterate_add_apply,←eq,←iterate_add_apply,show r+1+j=63 by omega]
    have b := all_odd ((Nat.pow_dvd_pow 2 (by omega : r+1+i ≤ i+63)).trans h)
    rw [y] at b
    have t : 3 ∣ T^[63] (2^63*p-5)+1 := by
      apply (Nat.Coprime.pow_right (r+1+i) (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
      rw [b]
      exact (Nat.pow_dvd_pow 3 (by omega : 1 ≤ r+1+i)).trans (Nat.dvd_mul_right _ _)
    have z := before_ray pos
    omega
  by_cases step : j ≤ i+23
  · obtain ⟨m,b⟩ := Nat.exists_eq_add_of_le (by omega : 63 ≤ j)
    rw [show j=m+63 by omega]
    exact after_ray pos price (by omega) a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ j)
  intro e
  obtain ⟨u,b,f,g⟩ := remainder a
    ((Nat.pow_dvd_pow 3 (by omega : k ≤ l)).trans d) e
  have small : b+1 ≤ 2^23 := by
    apply Nat.le_of_mul_le_mul_right (c:=n) _ (by omega)
    omega
  have : 2^24 ∣ 2^k*u := (Nat.pow_dvd_pow 2 (by omega : 24 ≤ k)).trans
    (Nat.dvd_mul_right _ _)
  omega

private theorem lift (k l : ℕ) :
    ∃ n, n < 2^k * 3^l ∧ 3^l ∣ n ∧ 2^k ∣ n+1 := by
  have odd : 3^l%2=1 := by
    induction l with
    | zero => decide
    | succ l ih => rw [pow_succ]; omega
  induction k with
  | zero => exact ⟨0,by rw [pow_zero,one_mul]; exact Nat.pow_pos (by decide),by simp,by simp⟩
  | succ k ih =>
    obtain ⟨n,b,d,r,e⟩ := ih
    by_cases o : 2 ∣ r
    · refine ⟨n,by rw [pow_succ',Nat.mul_assoc]; omega,d,?_⟩
      rw [e,pow_succ]
      exact Nat.mul_dvd_mul (dvd_refl _) o
    refine ⟨n + 2^k*3^l,by rw [pow_succ',Nat.mul_assoc]; omega,
      Nat.dvd_add d (Nat.dvd_mul_left _ _),?_⟩
    rw [Nat.add_right_comm,e,←Nat.mul_add,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) (by omega)

/-- The first clock and the excess of the second can be cut independently. Any such finite
    search admits a simultaneous miss with no smaller preimage found. -/
theorem obstruction (I L : ℕ) :
    ∃ n, 1 < n ∧ n < 2^(I+63)*3^L ∧
      ∀ i j, i ≤ I → j ≤ i+L →
        (∀ x, T^[j] x = T^[i] n → n ≤ x) ∧
        (∀ p, 0 < p → 2^40*p ≤ n → T^[j] (2^63*p-5) ≠ T^[i] n) := by
  obtain ⟨n,b,d,h⟩ := lift (I+63) L
  have big := Nat.le_of_dvd (by omega : 0 < n+1) h
  have low := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 63 ≤ I+63)
  refine ⟨n,by omega,b,?_⟩
  intro i j hi hj
  have a := (Nat.pow_dvd_pow 2 (by omega : i+63 ≤ I+63)).trans h
  exact ⟨fun x => minimal ((Nat.pow_dvd_pow 2 (by omega : i ≤ i+63)).trans a) d hj,
    fun p => no_affordable a d hj⟩

set_option maxHeartbeats 2200000
set_option maxRecDepth 45000
/-- Every dyadic precision is attainable, above any starting bound,
    by adding a multiple of an odd coefficient. -/
private theorem odd_lift {b : ℕ} (odd : b%2=1) (k c N : ℕ) :
    ∃ x, N ≤ x ∧ 2^k ∣ b*x+c := by
  induction k with
  | zero => exact ⟨N,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,h,r,e⟩ := ih
    by_cases o : 2 ∣ r
    · exact ⟨x,h,by rw [e,pow_succ]; exact Nat.mul_dvd_mul (dvd_refl _) o⟩
    refine ⟨x+2^k,h.trans (Nat.le_add_right _ _),?_⟩
    rw [Nat.mul_add,Nat.add_right_comm,e,Nat.mul_comm b,← Nat.mul_add,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) (by omega)

private theorem choose_clock (I : ℕ) :
    ∃ k : ℕ, 2^(I+63)*2^k*2^22 ≤ 3^(I+63) ∧
      3^(I+63) < 2^(I+63)*2^k*2^23 ∧ k ≤ I+63 := by
  induction I with
  | zero => exact ⟨14,by decide,by decide,by decide⟩
  | succ I ih =>
    obtain ⟨k,a,b,c⟩ := ih
    rw [show I+1+63=I+63+1 by omega]
    simp only [pow_succ 2 (I+63),pow_succ 3 (I+63)]
    by_cases w : 3^(I+63)*3 < 2^(I+63)*2^k*2*2^23
    · refine ⟨k,?_,?_,c.trans (by omega)⟩
      · rw [Nat.mul_right_comm (2^(I+63)) 2,Nat.mul_right_comm _ 2 (2^22)]
        exact (Nat.mul_le_mul_right 2 a).trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 3))
      rw [Nat.mul_right_comm (2^(I+63)) 2]
      exact w
    refine ⟨k+1,?_,?_,by omega⟩ <;>
      rw [pow_succ 2 k,← Nat.mul_assoc (2^(I+63)*2) (2^k),Nat.mul_right_comm (2^(I+63)) 2]
    · rw [Nat.mul_assoc _ 2 (2^22),show 2*2^22=2^23 by decide]
      exact Nat.le_of_not_gt w
    have h := Nat.mul_lt_mul_of_pos_right b (by decide : 0<3)
    apply lt_of_lt_of_le h
    rw [Nat.mul_right_comm _ 2 (2^23),Nat.mul_right_comm (2^(I+63)*2^k) 2 (2^23),
      Nat.mul_assoc _ 2 2]
    exact Nat.mul_le_mul_left _ (by decide)

private theorem align {a l k : ℕ} (N : ℕ) :
    ∃ n p, N ≤ n ∧ 3^l ∣ n ∧ 2^a ∣ n+1 ∧
      3^a*(n+1) + 2^a*(5*2^k-1) = 2^a*2^k*(2^63*p) := by
  have odd : 3^(a+l)%2=1 := by
    generalize a+l=r
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  obtain ⟨x,w,p,e⟩ := odd_lift odd (a+k+63) (3^a+2^a*(5*2^k-1)) N
  rw [pow_add,pow_add,pow_add,Nat.mul_assoc (3^a),← Nat.add_assoc,
    ← Nat.mul_succ, Nat.mul_assoc (2^a * 2^k)] at e
  refine ⟨3^l*x,p,w.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))),
    Nat.dvd_mul_right _ _,?_,e⟩
  apply (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (2^a) (5*2^k-1))).mpr
  rw [e,Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

private theorem halves (k x : ℕ) : T^[k] (2^k*x)=x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply]
    have e (y : ℕ) : T (2*y)=y := by
      unfold shortcutStep
      rw [ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide)]
    rw [e,ih]

private theorem exact_hit {a k : ℕ} (h : 2^a ∣ n+1) (_o : 0 < p)
    (e : 3^a*(n+1) + 2^a*(5*2^k-1) = 2^a*2^k*(2^63*p)) :
    T^[k+a] n = 2^63*p-5 := by
  rw [← all_odd h,← Nat.mul_add,Nat.mul_assoc] at e
  have g := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) e
  have := Nat.two_pow_pos k
  have z : T^[a] n = 2^k*(2^63*p-5) := by
    rw [Nat.mul_sub,Nat.mul_comm _ 5]
    omega
  rw [iterate_add_apply,z,halves]

private theorem price_window {a k : ℕ}
    (h : 2^a*2^k*2^22 ≤ 3^a) (u : 3^a < 2^a*2^k*2^23)
    (big : 2^a*2^k*2^24 ≤ n)
    (e : 3^a*(n+1) + 2^a*(5*2^k-1) = 2^a*2^k*(2^63*p)) :
    n < 2^41*p ∧ 2^40*p ≤ n := by
  let D := 2^a*2^k
  have d : 0 < D := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have t : 2^a*(5*2^k-1) ≤ D*5 := by
    unfold D
    rw [Nat.mul_assoc,Nat.mul_comm (2^k) 5]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  change 3^a*(n+1)+_ = D*(2^63*p) at e
  change D*2^22 ≤ 3^a at h
  change 3^a < D*2^23 at u
  change D*2^24 ≤ n at big
  have lo := Nat.mul_le_mul_right (n+1) h
  have hi := Nat.mul_le_mul_right (n+1) (show 3^a + 1 ≤ D*2^23 from u)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm D (2^23),Nat.mul_succ D] at hi
  rw [Nat.mul_right_comm D (2^22),Nat.mul_succ D] at lo
  rw [← Nat.mul_assoc,Nat.mul_right_comm D] at e
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rw [← Nat.mul_assoc,Nat.mul_right_comm D]
    apply Nat.lt_of_mul_lt_mul_right (a:=2^22)
    rw [Nat.mul_assoc (D*p), show 2^41*2^22=2^63 by decide,← e]
    apply lt_of_lt_of_le _ (lo.trans (Nat.le_add_right _ _))
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right d) (by decide)
  have s : 2^a*(5*2^k-1)+D*2^23 ≤ n+1 := by
    apply (Nat.add_le_add_right t _).trans
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left _ (by decide : 5+2^23 ≤ 2^24)).trans (big.trans (Nat.le_succ _))
  apply Nat.le_of_mul_le_mul_left _ d
  rw [← Nat.mul_assoc,Nat.mul_right_comm D]
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^23)
  rw [Nat.mul_assoc (D*p),show 2^40*2^23 = 2^63 by decide,← e]
  apply Nat.le_of_add_le_add_right (b:=D*2^23)
  rw [Nat.add_assoc,← Nat.add_mul]
  exact (Nat.add_le_add_left s _).trans hi

/-- For each pair of budgets, an unbounded subfamily passes H at a
    later time. Its successful index lies in the upper half of the
    allowed interval. It has no earlier representative within the
    original search horizon, including on the B arm. -/
theorem delayed (I L N : ℕ) :
    ∃ n p r, N < n ∧ 1 < n ∧ I < r ∧ r ≤ 2*(I+63) ∧
      0 < p ∧ 2^40*p ≤ n ∧ n < 2^41*p ∧ T^[r] n = 2^63*p-5 ∧
      ∀ i j, i ≤ I → j ≤ i+L →
        (∀ x, T^[j] x = T^[i] n → n ≤ x) ∧
        (∀ q, 0 < q → 2^40*q ≤ n → T^[j] (2^63*q-5) ≠ T^[i] n) := by
  obtain ⟨k,h,u,c⟩ := choose_clock I
  obtain ⟨n,p,b,d,w,e⟩ := align (a:=I+63) (l:=L) (k:=k)
    (N+2+2^(I+63)*2^k*2^24)
  have b₀ := (Nat.le_add_right (N+2) _).trans b
  obtain ⟨lo,hi⟩ := price_window h u ((Nat.le_add_left _ _).trans b) e
  clear h u b
  have pos : 0 < p := by omega
  refine ⟨n,p,k+(I+63),by omega,by omega,by omega,by omega,pos,hi,lo,exact_hit w pos e,?_⟩
  intro i j hi hj
  have a := (Nat.pow_dvd_pow 2 (by omega : i+63 ≤ I+63)).trans w
  exact ⟨fun x => minimal ((Nat.pow_dvd_pow 2 (by omega : i ≤ i+63)).trans a) d hj,
    fun q => no_affordable a d hj⟩

#print axioms delayed
#print axioms remainder
#print axioms minimal
#print axioms no_affordable
#print axioms obstruction
end CollatzConjecture.OrbitHorizon
