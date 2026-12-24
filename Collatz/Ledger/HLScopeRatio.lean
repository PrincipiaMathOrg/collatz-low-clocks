import Collatz.Ledger.HLRatioFloor
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# A finite inverse test on every prefix of a phase-minimal residual

The competing path is lifted by the same high part in both cylinders.
Only the actual lifted points are required to be escaping.
-/

namespace CollatzConjecture.HLRatio

open Function HLPhaseBudget

variable {a x y z c d p q r : ℕ} {b : ℤ}

theorem Best.meeting (h : Best a b y) (u : HasUnboundedOrbit a)
    (o : Odd z) (v : ¬3 ∣ z)
    (hit : shortcutStep^[p] y=shortcutStep^[r] z)
    (eq : shortcutOddCount p y=shortcutOddCount r z) :
    y*2^r ≤ z*2^p := by
  have ph := (shortcutOddOffset_iff_of_iterate p).mpr h.point.phase
  rw [hit,eq] at ph
  have t : Point a b z := ⟨o,v,(shortcutOddOffset_iff_of_iterate r).mp ph⟩
  have w := shortcutLimitScore_iterate_eq_gain_mul h.point.odd.pos
    (h.point.phase.hasUnboundedOrbit u) p
  rw [hit,eq,shortcutLimitScore_iterate_eq_gain_mul o.pos (t.phase.hasUnboundedOrbit u)] at w
  have e : (2:ℝ)^p * K z=2^r*K y := by
    field_simp at w
    nlinarith only [w]
  have l := h.least z t
  unfold pos at l
  have l' := (div_le_div_iff₀ (h.point.score u) (t.score u)).mp l
  have g : (y:ℝ)*2^r ≤ z*2^p := by
    apply le_of_mul_le_mul_right _ (h.point.score u)
    rw [mul_assoc,← e]
    nlinarith only [mul_le_mul_of_nonneg_right l' (by positivity : (0:ℝ) ≤ 2^p)]
  exact_mod_cast g

theorem Best.cylinder (h : Best a b (c+2^p*(3*x))) (u : HasUnboundedOrbit a)
    (o : Odd d) (v : ¬3 ∣ d) (pr : 0 < r)
    (hit : shortcutStep^[p] c=shortcutStep^[r] d)
    (eq : shortcutOddCount p c=shortcutOddCount r d) :
    c*2^r ≤ d*2^p := by
  have oz : Odd (d+2^r*(3*x)) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pr.ne'
    rw [pow_succ',mul_assoc]
    exact o.add_even (even_two_mul _)
  have vz : ¬3 ∣ d+2^r*(3*x) := by
    rw [show 2^r*(3*x)=3*(2^r*x) by ring]
    omega
  have t := h.meeting (p:=p) (r:=r) u oz vz
    (by rw [shortcutIterate_add_pow,shortcutIterate_add_pow,
      shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,hit,eq])
    (by rw [shortcutOddCount_add_pow,shortcutOddCount_add_pow,eq])
  nlinarith only [t]

/-- Relative to the initial q-bit residual c, every earlier cutoff p
also has to win its own normalized inverse comparison. -/
theorem Best.residual (h : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=2^q*3*x+c) (hp : p ≤ q)
    (o : Odd d) (v : ¬3 ∣ d) (pr : 0 < r)
    (hit : shortcutStep^[p] c=shortcutStep^[r] d)
    (eq : shortcutOddCount p c=shortcutOddCount r d) :
    c*2^r ≤ d*2^p := by
  have g : y=c+2^p*(3*(2^(q-p)*x)) := by
    rw [start]
    calc
      _ = c+2^(p+(q-p))*3*x := by rw [Nat.add_sub_of_le hp,add_comm]
      _ = _ := by rw [pow_add]; ring
  rw [g] at h
  exact h.cylinder u o v pr hit eq

theorem quartic (x p : ℕ) :
    2^p*shortcutStep^[p] x ≤ 4^shortcutOddCount p x*x := by
  induction p generalizing x with
  | zero => simp [shortcutOddCount]
  | succ p ih =>
    have w := ih (shortcutStep x)
    rw [iterate_succ_apply,shortcutOddCount,pow_add 4,pow_succ' 2]
    split
    next ev =>
      have q : 2*shortcutStep x=x := by
        rw [shortcutStep,ite_eq_left ev]
        rw [Nat.even_iff] at ev
        omega
      rw [pow_zero,mul_one]
      nlinarith only [w,congrArg (fun n => 4^shortcutOddCount p (shortcutStep x)*n) q]
    next no =>
      have q : 2*shortcutStep x ≤ 4*x := by
        rw [shortcutStep,ite_eq_right no]
        rw [Nat.even_iff] at no
        omega
      rw [pow_one]
      nlinarith only [w,Nat.mul_le_mul_left (4^shortcutOddCount p (shortcutStep x)) q]

theorem quartic_strict (o : Odd c) (gt : 1<c) (ps : 0<p) :
    2^p*shortcutStep^[p] c < 4^shortcutOddCount p c*c := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ps.ne'
  have w := quartic (shortcutStep c) p
  have ne : ¬Even c := by rw [Nat.even_iff]; rw [Nat.odd_iff] at o; omega
  have q : 2*shortcutStep c < 4*c := by
    rw [shortcutStep,ite_eq_right ne]
    omega
  rw [iterate_succ_apply,shortcutOddCount,ite_eq_right ne,
    pow_succ' 2,pow_succ 4]
  nlinarith only [w,Nat.mul_lt_mul_of_pos_left q (by positivity :
    0 < 4^shortcutOddCount p (shortcutStep c))]

theorem one_path (j : ℕ) :
    shortcutStep^[2*j+1] 1=2 ∧ shortcutOddCount (2*j+1) 1=j+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega,
      iterate_succ_apply,iterate_succ_apply,shortcutOddCount,shortcutOddCount]
    have w : shortcutStep 1=2 := by decide
    have v : shortcutStep 2=1 := by decide
    simp [w,v,ih.1,ih.2]

theorem Best.no_two (h : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=2^q*3*x+c) (o : Odd c) (gt : 1<c) (hp : p≤q) :
    shortcutStep^[p] c ≠ 2 := by
  intro hit
  have ps : 0<p := by
    by_contra! z
    rw [show p=0 by omega,iterate_zero_apply] at hit
    rw [Nat.odd_iff] at o
    omega
  have t : 0 < shortcutOddCount p c := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ps.ne'
    have ne : ¬Even c := by rw [Nat.even_iff]; rw [Nat.odd_iff] at o; omega
    rw [shortcutOddCount,ite_eq_right ne]
    omega
  obtain ⟨j,l⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have m := h.residual (d:=1) (r:=2*j+1) u start hp (by decide) (by decide) (by omega)
    (hit.trans (one_path j).1.symm) (l.trans (one_path j).2.symm)
  have w := quartic_strict o gt ps
  rw [hit,l,show (4:ℕ)^(j+1)=2^(2*j+1)*2 by
    rw [← pow_succ,show 2*j+1+1=2*(j+1) by omega,pow_mul]; norm_num] at w
  nlinarith only [m,w]

/-- Every nontrivial positive odd jump residual must avoid 1 for
at least q+1 shortcut steps, including the endpoint. -/
theorem Best.residual_delay (h : Best a b y) (u : HasUnboundedOrbit a)
    (start : y=2^q*3*x+c) (o : Odd c) (gt : 1<c)
    (hit : shortcutStep^[p] c=1) : q+1 < p := by
  by_contra! short
  cases p with
  | zero => simp at hit; omega
  | succ p =>
    rw [iterate_succ_apply',shortcutStep] at hit
    apply h.no_two u start o gt (show p≤q by omega)
    split at hit <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

#print axioms Best.meeting
#print axioms Best.cylinder
#print axioms Best.residual
#print axioms quartic
#print axioms quartic_strict
#print axioms one_path
#print axioms Best.no_two
#print axioms Best.residual_delay

end CollatzConjecture.HLRatio
