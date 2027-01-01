import Collatz.Community.Ledger.RayLabelDescent

/-! Finite test for contact with a normalized target which stays odd on a
fixed binary address. No period or termination hypothesis for the other
port, and no restriction on its initial odd slope. -/
namespace CollatzConjecture.RayMinusOneWindow
open RayLabelDescent

/-- On the signed input where the target equals -1, the other port equals
-n. Its first contact with the target uses d steps including e evens. -/
inductive Hit : ℕ → ℕ → ℕ → Prop
| now : Hit 1 0 0
| half {n e d : ℕ} : Hit n e d → Hit (2*n) (e+1) (d+1)
| odd {m e d : ℕ} : 0 < m → Hit (3*m+1) e d → Hit (2*m+1) e (d+1)

theorem size {n e d : ℕ} (h : Hit n e d) :
    0 < n ∧ n ≤ 2^e ∧ e ≤ d ∧
    (n=1 → e=0 ∧ d=0) ∧ (n=2 → e=1 ∧ d=1) ∧
    (n=4 → e=2 ∧ d=2) ∧ n≠5 ∧ n≠7 ∧ n≠10 := by
  induction h with
  | now => decide
  | half h ih => rw [pow_succ]; omega
  | odd pos h ih => omega

theorem clock {n e d : ℕ} (h : Hit n e d) :
    8*n^2*2^d ≤ 9*8^e := by
  induction h with
  | now => decide
  | @half n e d h ih =>
    rw [pow_succ 2 d,pow_succ 8 e]
    nlinarith only [ih]
  | @odd m e d pos h ih =>
    have s:=size h
    by_cases a : m=1
    · have eq : 3*m+1=4 := by omega
      obtain ⟨rfl,rfl⟩:=s.2.2.2.2.2.1 eq
      subst m
      decide
    have big : 3 ≤ m := by omega
    have g : 2*(2*m+1)^2 ≤ (3*m+1)^2 := by
      nlinarith [Nat.mul_le_mul_right m big]
    rw [pow_succ 2 d]
    exact le_trans (by nlinarith only [Nat.mul_le_mul_right (8*2^d) g]) ih

variable {p q : ℕ → Label} {bits : ℕ → Bool}
variable (left : ∀ i, p (i+1) = step (bits i) (p i))
  (right : ∀ i, q (i+1) = step (bits i) (q i))
  (keep : ∀ i, arg (bits i) (p i) % 2 = 1)

include left right keep in
theorem first {d : ℕ} (meet : p d = q d) (prior : ∀ k, k < d → p k ≠ q k) :
    ∃ e n : ℕ, (q 0).2 = 3^e*(p 0).2 ∧
      (q 0).1+n = 3^e*((p 0).1+1) ∧ Hit n e d := by
  induction d generalizing p q bits with
  | zero =>
    rw [meet]
    exact ⟨0,1,by simp,by simp,Hit.now⟩
  | succ d ih =>
    obtain ⟨e,n,sl,eq,h⟩:=ih (p:=fun i => p (i+1)) (q:=fun i => q (i+1))
      (bits:=fun i => bits (i+1)) (fun i=>left (i+1)) (fun i=>right (i+1))
      (fun i=>keep (i+1)) meet (fun i hi=>prior (i+1) (by omega))
    change (q 1).2=3^e*(p 1).2 at sl
    change (q 1).1+n=3^e*((p 1).1+1) at eq
    have po:=keep 0
    have pl : p 1=((3*arg (bits 0) (p 0)+1)/2,3*(p 0).2) := by
      rw [left 0,step,ite_eq_left po]
    have dbl : 2*((p 1).1+1)=3*(arg (bits 0) (p 0)+1) := by rw [pl];simp only;omega
    have g : 2*(q 1).1+2*n=3^e*(3*(arg (bits 0) (p 0)+1)) := by
      rw [←dbl,←Nat.left_distrib,eq];ring
    rw [pl] at sl
    simp only at sl
    by_cases b : arg (bits 0) (q 0)%2=1
    · have qr : q 1=((3*arg (bits 0) (q 0)+1)/2,3*(q 0).2) := by
        rw [right 0,step,ite_eq_left b]
      rw [qr] at sl g
      simp only at sl g
      have same : (q 0).2=3^e*(p 0).2 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0<3 by decide)
        rw [sl];ring
      have hg : 3*(q 0).1+1+2*n=3*(3^e*((p 0).1+1)) := by
        have half : 2*((3*arg (bits 0) (q 0)+1)/2)=3*arg (bits 0) (q 0)+1 := by omega
        rw [half] at g
        unfold arg at g
        rw [same] at g
        nlinarith only [g]
      have diff : (q 0).1 ≠ (p 0).1 ∨ (q 0).2 ≠ (p 0).2 := by
        by_contra! he
        exact prior 0 (by omega) (Prod.ext he.1.symm he.2.symm)
      have ne : n ≠ 1 := by
        intro hn
        have he := ((size h).2.2.2.1 hn).1
        rw [he,pow_zero,one_mul] at hg same
        omega
      obtain ⟨m,hm,hn⟩ : ∃ m, 0 < m ∧ n=3*m+1 := ⟨n/3,by omega,by omega⟩
      subst n
      exact ⟨e,2*m+1,same,by omega,Hit.odd hm h⟩
    · have qr : q 1=(arg (bits 0) (q 0)/2,(q 0).2) := by
        rw [right 0,step,ite_eq_right b]
      rw [qr] at sl g
      simp only at sl g
      have half : 2*(arg (bits 0) (q 0)/2)=arg (bits 0) (q 0) := by omega
      rw [half] at g
      unfold arg at g
      rw [sl] at g
      exact ⟨e+1,2*n,by rw [sl,pow_succ];ring,by rw [pow_succ];nlinarith only [g],Hit.half h⟩

include left right keep in
theorem window :
    (∃ d, p d = q d) ↔
    ∃ e n d : ℕ, (q 0).2 = 3^e*(p 0).2 ∧
      (q 0).1+n = 3^e*((p 0).1+1) ∧ 0 < n ∧ n ≤ 2^e ∧
      e ≤ d ∧ 8*n^2*2^d ≤ 9*8^e ∧ p d = q d := by
  classical
  constructor
  · intro h
    have m:=Nat.find_spec h
    obtain ⟨e,n,a,b,t⟩:=first left right keep m (fun _ k => Nat.find_min h k)
    have s:=size t
    exact ⟨e,n,_,a,b,s.1,s.2.1,s.2.2.1,clock t,m⟩
  · rintro ⟨_,_,d,_,_,_,_,_,_,hit⟩
    exact ⟨d,hit⟩

include left right keep in
theorem realize {n e d : ℕ} (h : Hit n e d)
    (sl : (q 0).2=3^e*(p 0).2)
    (eq : (q 0).1+n=3^e*((p 0).1+1)) : p d=q d := by
  induction h generalizing p q bits with
  | now =>
    rw [pow_zero,one_mul] at sl eq
    exact Prod.ext (by omega) sl.symm
  | @half n e d h ih =>
    have po:=keep 0
    have pl : p 1=((3*arg (bits 0) (p 0)+1)/2,3*(p 0).2) := by
      rw [left 0,step,ite_eq_left po]
    have dbl : 2*((p 1).1+1)=3*(arg (bits 0) (p 0)+1) := by rw [pl];simp only;omega
    rw [pow_succ] at sl eq
    have qr : arg (bits 0) (q 0)+2*n = 2*(3^e*((p 1).1+1)) := by
      rw [← Nat.mul_assoc, mul_comm 2 (3^e), Nat.mul_assoc,dbl]
      unfold arg
      rw [sl]
      nlinarith only [eq]
    have v : q 1=(arg (bits 0) (q 0)/2,(q 0).2) := by
      rw [right 0,step,ite_eq_right (by omega)]
    apply ih (p:=fun i=>p (i+1)) (q:=fun i=>q (i+1)) (bits:=fun i=>bits (i+1))
      (fun i=>left (i+1)) (fun i=>right (i+1)) (fun i=>keep (i+1))
    · change (q 1).2=3^e*(p 1).2
      rw [v,pl];simp only;rw [sl];ring
    · change (q 1).1+n=3^e*((p 1).1+1)
      rw [v];simp only;omega
  | @odd m e d pos h ih =>
    have po:=keep 0
    have pl : p 1=((3*arg (bits 0) (p 0)+1)/2,3*(p 0).2) := by
      rw [left 0,step,ite_eq_left po]
    have dbl : 2*((p 1).1+1)=3*(arg (bits 0) (p 0)+1) := by rw [pl];simp only;omega
    have qr : 3*arg (bits 0) (q 0)+1+2*(3*m+1) = 2*(3^e*((p 1).1+1)) := by
      rw [← Nat.mul_assoc 2 (3^e), mul_comm 2 (3^e), Nat.mul_assoc (3^e) 2,dbl]
      unfold arg
      rw [sl]
      nlinarith only [eq]
    have v : q 1=((3*arg (bits 0) (q 0)+1)/2,3*(q 0).2) := by
      rw [right 0,step,ite_eq_left (by omega)]
    apply ih (p:=fun i=>p (i+1)) (q:=fun i=>q (i+1)) (bits:=fun i=>bits (i+1))
      (fun i=>left (i+1)) (fun i=>right (i+1)) (fun i=>keep (i+1))
    · change (q 1).2=3^e*(p 1).2
      rw [v,pl];simp only;rw [sl];ring
    · change (q 1).1+(3*m+1)=3^e*((p 1).1+1)
      rw [v];simp only;omega

include left right keep in
theorem criterion :
    (∃ d, p d=q d) ↔
    ∃ e n d : ℕ, (q 0).2=3^e*(p 0).2 ∧ (q 0).1+n=3^e*((p 0).1+1) ∧ Hit n e d := by
  classical
  constructor
  · intro h
    obtain ⟨e,n,a,b,t⟩:=first left right keep (Nat.find_spec h) (fun _ k => Nat.find_min h k)
    exact ⟨e,n,_,a,b,t⟩
  · rintro ⟨e,n,d,a,b,t⟩
    exact ⟨d,realize left right keep t a b⟩

#print axioms criterion
#print axioms first
#print axioms clock
#print axioms window
end CollatzConjecture.RayMinusOneWindow
