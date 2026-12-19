import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace CollatzConjecture.Ray29OriginalTriterm

open Polynomial

set_option exponentiation.threshold 512

private theorem odd_dvd_one {d : ℤ} (odd : d % 2 = 1) (n : ℕ) :
    d ∣ (2 : ℤ)^n → d ∣ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro ⟨w, hw⟩
    have even : w % 2 = 0 := by
      have even_prod : d*w % 2 = 0 := by rw [← hw, pow_succ]; omega
      simpa [Int.mul_emod d w, odd] using even_prod
    have ew : 2 ∣ w := Int.dvd_of_emod_eq_zero even
    obtain ⟨v, rfl⟩ := ew
    apply ih
    refine ⟨v, ?_⟩
    rw [pow_succ] at hw
    linarith only [show 2*(2:ℤ)^n = 2*(d*v) by linear_combination hw]

private theorem no_dvd {d : ℤ} (odd : d % 2 = 1) (big : 1 < d) (n : ℕ) :
    ¬ d ∣ (2 : ℤ)^n := by
  intro h
  have := Int.le_of_dvd (by decide : 0 < (1:ℤ)) (odd_dvd_one odd n h)
  omega

private theorem inherited {d u : ℤ} (h : d ∣ u-1) (k : ℕ) : d ∣ u^k - 1 := by
  obtain ⟨a, ha⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b*u+a, ?_⟩
    rw [pow_succ]
    linear_combination u*hb + ha

private structure Data (u : ℤ) : Prop where
  large : 1 < u
  four : 4 ∣ u - 1
  witness : ∃ d : ℤ, 1 < d ∧ d % 2 = 1 ∧ d ∣ u-1

private theorem data_of_bits {u : ℕ}
    (bits : u % 2^449 = 1 + 2^200 + 2^448) : Data u := by
  let d : ℤ := 1 + 2^248 + 2^249 * (u / 2^449 : ℕ)
  have hu : (u:ℤ) = 1 + 2^200*d := by
    dsimp [d]
    norm_num1 at bits ⊢
    omega
  have hd : 1 < d := by dsimp [d]; omega
  constructor
  · rw [hu]; norm_num1; omega
  · exact ⟨2^198*d, by rw [hu]; ring⟩
  · exact ⟨d, hd, by dsimp [d]; omega, 2^200, by rw [hu]; ring⟩

private theorem pow_odd {u : ℤ} (hu : Data u) (k : ℕ) : u^k % 2 = 1 := by
  obtain ⟨v, hv⟩ := inherited hu.four k
  omega

private theorem exp_separation {u : ℤ} (hu : Data u) (k j : ℕ) (hk : 0 < k) :
    u^k ≠ 2^j+1 ∧ u^k+1 ≠ 2^j := by
  have large : 1 < u^k := one_lt_pow₀ hu.large (by omega)
  obtain ⟨d, hd, odd, divides⟩ := hu.witness
  have factor := inherited divides k
  have four := inherited hu.four k
  constructor
  · intro h
    rw [h] at factor
    apply no_dvd odd hd j
    simpa using factor
  · intro h
    obtain ⟨v,hv⟩ := four
    by_cases small : j < 2
    · interval_cases j <;> norm_num1 at h <;> omega
    · obtain ⟨t,rfl⟩ : ∃ t, j=t+2 := ⟨j-2, by omega⟩
      rw [pow_succ, pow_succ] at h
      omega

/-- Every positive power of the observed odd part avoids both neighbors of a power of two. -/
theorem no_power_neighbors {u : ℕ} (bits : u % 2^449 = 1 + 2^200 + 2^448)
    {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (u:ℤ)^k ≠ 2^j+1 ∧ (u:ℤ)^k+1 ≠ 2^j :=
  exp_separation (data_of_bits bits) k j hk

private theorem strip {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (a b : ℕ) (eq : 2^a*x=2^b*y) : x=y := by
  induction a generalizing b with
  | zero =>
    rcases b with _ | b
    · simpa using eq
    · have h : x = 2*((2:ℤ)^b*y) := by
        simpa only [pow_zero, one_mul, mul_one, pow_succ, mul_left_comm, mul_comm, mul_assoc] using eq
      omega
  | succ a ih =>
    rcases b with _ | b
    · have h : 2*((2:ℤ)^a*x)=y := by
        simpa only [pow_zero, one_mul, mul_one, pow_succ, mul_left_comm, mul_comm, mul_assoc] using eq
      omega
    · apply ih b
      rw [pow_succ, pow_succ] at eq
      linarith only [show 2*((2:ℤ)^a*x)=2*((2:ℤ)^b*y) by linear_combination eq]

/-- Zero permits padding models with fewer than three signed monomials. -/
def SignedDyadic (c : ℤ) : Prop :=
  c = 0 ∨ ∃ (a : ℕ) (s : ℤ), (s=1 ∨ s= -1) ∧ c=2^a*s

private theorem lone {u c : ℤ} (hu : Data u) (hc : SignedDyadic c)
    (h : u ∣ c) : c=0 := by
  rcases hc with zero | ⟨a,s,sgn,rfl⟩
  · exact zero
  · exfalso
    apply no_dvd (by simpa using pow_odd hu 1) hu.large a
    rcases sgn with rfl | rfl <;> simpa using h

private theorem ordered_sum {u s t v : ℤ} (hu : Data u) {k : ℕ} (hk : 0<k)
    (ss : s=1 ∨ s= -1) (st : t=1 ∨ t= -1) (sv : v=1 ∨ v= -1)
    (a j c : ℕ) :
    2^a*(s + (2:ℤ)^j*t) ≠ 2^c*(v*u^k) := by
  intro eq
  have large : 1 < u^k := one_lt_pow₀ hu.large (by omega)
  have odd : (v*u^k)%2=1 := by
    have ou := pow_odd hu k
    rcases sv with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
  rcases j with _ | j
  · simp only [pow_zero, one_mul] at eq
    have abc : s+t=0 ∨ s+t=2 ∨ s+t= -2 := by omega
    rcases abc with h | h | h
    · rw [h,mul_zero] at eq
      have nz : (2:ℤ)^c*(v*u^k) ≠ 0 := by
        apply mul_ne_zero (by positivity)
        omega
      exact nz eq.symm
    · have heq : 2^(a+1)*(1:ℤ)=2^c*(v*u^k) := by simpa [h,pow_succ] using eq
      have := strip (by decide) odd (a+1) c heq
      rcases sv with rfl | rfl <;> simp only [one_mul, neg_one_mul] at this <;> omega
    · have heq : 2^(a+1)*(-1:ℤ)=2^c*(v*u^k) := by
        rw [h] at eq
        simpa [pow_succ] using eq
      have := strip (by decide) odd (a+1) c heq
      rcases sv with rfl | rfl <;> simp only [one_mul, neg_one_mul] at this <;> omega
  · have oddL : (s + (2:ℤ)^(j+1)*t)%2=1 := by
      rw [pow_succ, mul_right_comm ((2:ℤ)^j) 2 t]
      omega
    have stripped := strip oddL odd a c eq
    obtain ⟨hp,hm⟩ := exp_separation hu k (j+1) hk
    have pos : 0 < (2:ℤ)^(j+1) := by positivity
    rcases ss with rfl | rfl <;> rcases st with rfl | rfl <;> rcases sv with rfl | rfl <;>
      simp only [one_mul, mul_one, mul_neg_one, neg_one_mul] at stripped <;> omega

private theorem group_low {u c₀ c₁ c₂ : ℤ} (hu : Data u)
    (d₀ : SignedDyadic c₀) (d₁ : SignedDyadic c₁) (d₂ : SignedDyadic c₂)
    (k : ℕ) (eq : c₀+c₁+c₂*((2:ℤ)^258*u)^(k+1)=0) : c₂=0 := by
  rcases d₂ with h | ⟨c,v,sv,rfl⟩
  · exact h
  · exfalso
    have unz : u ≠ 0 := ne_of_gt (lt_trans (by decide) hu.large)
    have hnz : (2:ℤ)^c*v*((2:ℤ)^258*u)^(k+1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (by omega))
        (pow_ne_zero _ (mul_ne_zero (by positivity) unz))
    have dv : u ∣ c₀+c₁ := by
      refine ⟨-((2:ℤ)^c*v*((2:ℤ)^258*u)^k*2^258), ?_⟩
      rw [pow_succ] at eq
      linear_combination eq
    rcases d₀ with rfl | ⟨a,s,ss,rfl⟩
    · simp only [zero_add] at dv
      have h := lone hu d₁ dv
      rw [h] at eq
      simp only [zero_add] at eq
      exact hnz eq
    rcases d₁ with rfl | ⟨b,t,st,rfl⟩
    · simp only [add_zero] at dv
      have h := lone hu (Or.inr ⟨a,s,ss,rfl⟩) dv
      rw [h] at eq
      simp only [zero_add] at eq
      exact hnz eq
    have sv' : -v=1 ∨ -v= -1 := by omega
    have heq : 2^a*s+2^b*t = 2^(c+258*(k+1))*(-v*u^(k+1)) := by
      rw [pow_add, pow_mul]
      rw [mul_pow] at eq
      linear_combination eq
    rcases le_total a b with hab | hba
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
      apply ordered_sum hu (by omega : 0<k+1) ss st sv' a j (c+258*(k+1))
      rw [pow_add] at heq
      linear_combination heq
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hba
      apply ordered_sum hu (by omega : 0<k+1) st ss sv' b j (c+258*(k+1))
      rw [pow_add] at heq
      linear_combination heq

private theorem delay {u c₀ c₁ c₂ : ℤ} (hu : Data u)
    (d₀ : SignedDyadic c₀) (d₁ : SignedDyadic c₁) (d₂ : SignedDyadic c₂)
    (k : ℕ) (eq : c₀+c₁+c₂*((2:ℤ)^258*u)^k=0) :
    C c₀+C c₁+C c₂*(X:ℤ[X])^k=0 := by
  cases k with
  | zero =>
    simp only [pow_zero, mul_one] at eq ⊢
    rw [← map_add, ← map_add, eq, map_zero]
  | succ k =>
    obtain rfl := group_low hu d₀ d₁ d₂ k eq
    simp only [zero_mul, add_zero] at eq
    simp only [map_zero, zero_mul, add_zero, ← map_add, eq]

private theorem gaps {u c₀ c₁ c₂ : ℤ} (hu : Data u)
    (d₀ : SignedDyadic c₀) (d₁ : SignedDyadic c₁) (d₂ : SignedDyadic c₂)
    (j k : ℕ) (eq : c₀+c₁*((2:ℤ)^258*u)^j+c₂*((2:ℤ)^258*u)^(j+k)=0) :
    C c₀+C c₁*(X:ℤ[X])^j+C c₂*X^(j+k)=0 := by
  cases j with
  | zero =>
    simp only [pow_zero, mul_one, zero_add] at eq ⊢
    exact delay hu d₀ d₁ d₂ k eq
  | succ j =>
    let e := (2:ℤ)^258*u
    have ew : e ≠ 0 := mul_ne_zero (by positivity) (ne_of_gt (by have := hu.large; omega))
    change c₀+c₁*e^(j+1)+c₂*e^(j+1+k)=0 at eq
    rw [pow_add, pow_succ] at eq
    have d : u ∣ c₀ := by
      refine ⟨-(c₁*e^j*2^258+c₂*e^j*2^258*e^k), ?_⟩
      dsimp [e] at eq ⊢
      linear_combination eq
    obtain rfl := lone hu d₀ d
    have van : e^j*e*(c₁+c₂*e^k)=0 := by linear_combination eq
    have cancel := (mul_eq_zero.mp van).resolve_left (mul_ne_zero (pow_ne_zero _ ew) ew)
    have tail := delay hu (Or.inl rfl : SignedDyadic 0) d₁ d₂ k (by simpa [e] using cancel)
    simp only [map_zero, zero_add] at tail ⊢
    rw [pow_add]
    linear_combination X^(j+1)*tail

private theorem sorted {u c₀ c₁ c₂ : ℤ} (hu : Data u)
    (d₀ : SignedDyadic c₀) (d₁ : SignedDyadic c₁) (d₂ : SignedDyadic c₂)
    {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k)
    (eq : c₀*((2:ℤ)^258*u)^i+c₁*((2:ℤ)^258*u)^j+c₂*((2:ℤ)^258*u)^k=0) :
    C c₀*(X:ℤ[X])^i+C c₁*X^j+C c₂*X^k=0 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le ij
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le jk
  let e := (2:ℤ)^258*u
  have ew : e ≠ 0 := mul_ne_zero (by positivity) (ne_of_gt (by have := hu.large; omega))
  change c₀*e^i+c₁*e^(i+p)+c₂*e^(i+p+q)=0 at eq
  simp only [pow_add] at eq
  have van : e^i*(c₀+c₁*e^p+c₂*e^(p+q))=0 := by rw [pow_add]; linear_combination eq
  have h := gaps hu d₀ d₁ d₂ p q ((mul_eq_zero.mp van).resolve_left (pow_ne_zero _ ew))
  simp only [pow_add] at h ⊢
  linear_combination X^i*h

/-- No nonzero integer polynomial with at most three signed dyadic
monomials has a positive root carrying the original three completion digits.
Zero coefficients can pad a one- or two-term polynomial. -/
theorem no_root {e u : ℕ} (scale : e=2^258*u)
    (bits : u % 2^449=1+2^200+2^448) {p : ℤ[X]} (nonzero : p≠0)
    {a b c : ℤ} (ha : SignedDyadic a) (hb : SignedDyadic b) (hc : SignedDyadic c)
    (i j k : ℕ) (terms : p=C a*X^i+C b*X^j+C c*X^k) : p.eval (e:ℤ) ≠ 0 := by
  intro ev
  subst p e
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at ev
  apply nonzero
  have hu := data_of_bits bits
  rcases le_total i j with ij | ji <;> rcases le_total i k with ik | ki <;>
      rcases le_total j k with jk | kj
  all_goals first
    | exact sorted hu ha hb hc (by omega : i ≤ j) (by omega : j ≤ k) ev
    | simpa only [add_assoc, add_comm, add_left_comm] using
        sorted hu ha hc hb (by omega : i ≤ k) (by omega : k ≤ j)
          (by simpa only [add_assoc, add_comm, add_left_comm] using ev)
    | simpa only [add_assoc, add_comm, add_left_comm] using
        sorted hu hb ha hc (by omega : j ≤ i) (by omega : i ≤ k)
          (by simpa only [add_assoc, add_comm, add_left_comm] using ev)
    | simpa only [add_assoc, add_comm, add_left_comm] using
        sorted hu hb hc ha (by omega : j ≤ k) (by omega : k ≤ i)
          (by simpa only [add_assoc, add_comm, add_left_comm] using ev)
    | simpa only [add_assoc, add_comm, add_left_comm] using
        sorted hu hc ha hb (by omega : k ≤ i) (by omega : i ≤ j)
          (by simpa only [add_assoc, add_comm, add_left_comm] using ev)
    | simpa only [add_assoc, add_comm, add_left_comm] using
        sorted hu hc hb ha (by omega : k ≤ j) (by omega : j ≤ i)
          (by simpa only [add_assoc, add_comm, add_left_comm] using ev)

/-- Higher terms are unrestricted if the lowest nonzero coefficient is dyadic. -/
theorem single_lowest {e u : ℕ} (scale : e = 2^258*u)
    (bits : u % 2^449 = 1+2^200+2^448) {c : ℤ}
    (hc : SignedDyadic c) (hn : c ≠ 0) (j : ℕ) (q : ℤ[X]) :
    ((X:ℤ[X])^j * (C c + X*q)).eval (e:ℤ) ≠ 0 := by
  intro ev
  have hu := data_of_bits bits
  have eu : (e:ℤ) = 2^258*(u:ℤ) := by exact_mod_cast scale
  have en : (e:ℤ) ≠ 0 := by
    rw [eu]
    exact mul_ne_zero (by positivity) (ne_of_gt (lt_trans (by decide) hu.large))
  simp only [eval_mul, eval_pow, eval_X, eval_add, eval_C] at ev
  have cancel := (mul_eq_zero.mp ev).resolve_left (pow_ne_zero _ en)
  apply hn
  apply lone hu hc
  refine ⟨-((2:ℤ)^258*q.eval (e:ℤ)), ?_⟩
  linear_combination cancel - q.eval (e:ℤ)*eu

end CollatzConjecture.Ray29OriginalTriterm
