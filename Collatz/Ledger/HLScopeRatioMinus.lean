import Collatz.Ledger.HLScopeRatio

/-! # A negative-residual test on affine jumps of ratio minima -/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget

variable {a x y z c d p q r : ℕ} {b : ℤ}

/-- Absolute value of the shortcut map on nonpositive integers. -/
def mirror (c : ℕ) : ℕ := if Even c then c/2 else (3*c-1)/2

def mirrorCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => mirrorCount n (mirror c) + if Even c then 0 else 1

theorem complement (start : y+c=2^p*x) :
    shortcutStep^[p] y + mirror^[p] c=3^mirrorCount p c*x ∧
      shortcutOddCount p y=mirrorCount p c := by
  induction p generalizing x y c with
  | zero => simpa [mirrorCount,shortcutOddCount] using start
  | succ p ih =>
    rw [pow_succ',mul_assoc] at start
    rw [iterate_succ_apply,iterate_succ_apply,mirrorCount,shortcutOddCount]
    by_cases ev : Even c
    · have ey : Even y := by rw [Nat.even_iff] at *; omega
      have step : shortcutStep y + mirror c=2^p*x := by
        rw [shortcutStep,mirror,ite_eq_left ev,ite_eq_left ey]
        rw [Nat.even_iff] at ev ey
        omega
      simpa only [ite_eq_left ev,ite_eq_left ey,Nat.add_zero] using ih step
    · have ey : ¬ Even y := by rw [Nat.even_iff] at *; omega
      have step : shortcutStep y + mirror c=2^p*(3*x) := by
        rw [shortcutStep,mirror,ite_eq_right ev,ite_eq_right ey]
        rw [Nat.even_iff] at ev ey
        rw [show 2^p*(3*x)=3*(2^p*x) by ring]
        omega
      simpa only [ite_eq_right ev,ite_eq_right ey,pow_succ,mul_assoc,
        Nat.add_left_inj] using ih step

theorem mirror_growth (p c : ℕ) :
    2^mirrorCount p c*c ≤ 2^p*mirror^[p] c := by
  induction p generalizing c with
  | zero => simp [mirrorCount]
  | succ p ih =>
    have u := ih (mirror c)
    rw [iterate_succ_apply,mirrorCount,pow_succ' 2 p]
    split
    next ev =>
      have w : c=2*mirror c := by
        rw [mirror,ite_eq_left ev]
        rw [Nat.even_iff] at ev
        omega
      rw [add_zero]
      nlinarith only [u,congrArg (fun z => 2^mirrorCount p (mirror c)*z) w]
    next no =>
      have w : c ≤ mirror c := by
        rw [mirror,ite_eq_right no]; omega
      rw [pow_succ]
      nlinarith only [u,Nat.mul_le_mul_left (2^mirrorCount p (mirror c)) w]

theorem mirror_strict (o : Odd c) (gt : 3 < c) (hit : mirror^[p] c=1) :
    0 < mirrorCount p c ∧ 2^(mirrorCount p c + 2)*c < 3*2^p := by
  cases p with
  | zero => simp at hit; omega
  | succ p =>
    rw [iterate_succ_apply] at hit
    have h := mirror_growth p (mirror c)
    rw [hit,mul_one] at h
    have no := Nat.not_even_iff_odd.mpr o
    have w : 4*c<3*mirror c := by
      rw [mirror,ite_eq_right no]
      rw [Nat.odd_iff] at o
      omega
    rw [mirrorCount,ite_eq_right no]
    refine ⟨by omega,?_⟩
    rw [pow_add,pow_succ,pow_succ 2 p]
    nlinarith only [h,Nat.mul_lt_mul_of_pos_left w (by positivity :
      0<2^mirrorCount p (mirror c))]

theorem mirror_one (j : ℕ) : mirror^[j] 1=1 ∧ mirrorCount j 1=j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [iterate_succ_apply,mirrorCount,show mirror 1=1 by decide]
    simp [ih.1,ih.2]

theorem mirror_three (j : ℕ) :
    mirror^[j+3] 3=1 ∧ mirrorCount (j+3) 3=j+1 := by
  have u := mirror_one j
  rw [iterate_succ_apply,iterate_succ_apply,iterate_succ_apply,
      mirrorCount,mirrorCount,mirrorCount]
  simp [show mirror 3=4 by decide,show mirror 4=2 by decide,
    show mirror 2=1 by decide,u.1,u.2,show Even 4 by decide,show Even 2 by decide,
    show ¬Even 3 by decide]

/-- Every same-count alternative starting at a multiple of three
lifts to a unit when the high part is prime to three. -/
theorem Best.mirror_test (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y+c=2^p*x) (unit : ¬3 ∣ x)
    (o : Odd d) (v : 3 ∣ d) (pr : 0 < r) (small : d ≤ 2^r*x)
    (hit : mirror^[p] c=mirror^[r] d)
    (eq : mirrorCount p c=mirrorCount r d) :
    2^p*d ≤ 2^r*c := by
  let z := 2^r*x-d
  have h : z+d=2^r*x := Nat.sub_add_cancel small
  have oz : Odd z := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pr.ne'
    rw [pow_succ',mul_assoc] at h
    rw [Nat.odd_iff] at o ⊢
    omega
  have vz : ¬3 ∣ z := by
    have nd : ¬ 3 ∣ 2^r*x := by
      intro q
      exact ((Nat.prime_three.dvd_mul.mp q).elim
        (fun a => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow a)) unit)
    omega
  obtain ⟨a₁,a₂⟩ := complement start
  obtain ⟨b₁,b₂⟩ := complement h
  rw [hit,eq] at a₁
  have t := s.meeting (p:=p) (r:=r) u oz vz (by omega) (a₂.trans (eq.trans b₂.symm))
  nlinarith only [t,congrArg (fun n => 2^r*n) start,congrArg (fun n => 2^p*n) h]

theorem Best.mirror_delay (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y+c=2^q*x) (unit : ¬3 ∣ x) (o : Odd c) (gt : 3 < c)
    (hit : mirror^[p] c=1) : q<p := by
  by_contra! short
  have v : y+c=2^p*(2^(q-p)*x) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le short,start]
  have nd : ¬3 ∣ 2^(q-p)*x := by
    intro h
    exact (Nat.prime_three.dvd_mul.mp h).elim
      (fun a => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow a)) unit
  obtain ⟨jpos,lt⟩ := mirror_strict o gt hit
  obtain ⟨j,f⟩ := Nat.exists_eq_succ_of_ne_zero jpos.ne'
  have sx : 0 < x := Nat.pos_of_ne_zero (fun h => unit (by simp [h]))
  have w : 3 ≤ 2^(j+3)*(2^(q-p)*x) := by
    rw [pow_add]
    have : 0 < 2^j*(2^(q-p)*x) := by positivity
    nlinarith
  have k := s.mirror_test (d:=3) (r:=j+3) u v nd (by decide) (by decide)
    (by omega) w (hit.trans (mirror_three j).1.symm) (f.trans (mirror_three j).2.symm)
  rw [f,mul_comm 3] at lt
  exact lt.not_ge k

/-- The complement of the residual also has to avoid the negative
fixed point, through the full first gap at the lower point. -/
theorem Best.jump_mirror_delay (s : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=3*2^q*x+d) (o : Odd d) (pq : 0<q) (small : d+3 < 2^q)
    (hit : mirror^[p] (2^q-d)=1) : q+syracuseExponent x < p := by
  have a : y+(2^q-d)=2^(q+syracuseExponent x)*syracuse x := by
    rw [pow_add,mul_assoc,two_pow_syracuseExponent_mul_syracuse]
    have m : d+(2^q-d)=2^q := Nat.add_sub_of_le (by omega)
    rw [start,add_assoc,m]
    ring
  have h : Odd (2^q-d) := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pq.ne'
    rw [pow_succ'] at small ⊢
    rw [Nat.odd_iff] at o ⊢
    omega
  exact s.mirror_delay u a (syracuse_phase_unit x) h (by omega) hit

#print axioms complement
#print axioms mirror_growth
#print axioms mirror_strict
#print axioms mirror_one
#print axioms mirror_three
#print axioms Best.mirror_test
#print axioms Best.mirror_delay
#print axioms Best.jump_mirror_delay

end CollatzConjecture.HLRatio
