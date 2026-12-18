import Collatz.Community.Ledger.WalletAffineClockGrade
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.WalletAffineRibbon
open AffineMergeChecker
local notation "T" => shortcutStep

def score (j x : ℕ) : ℤ :=2*(shortcutOddCount j x:ℤ)-j
def grade (s : ℕ) : ℤ :=(s.factorization 2:ℤ)+2*(s.factorization 3:ℤ)
def pass (cut : ℤ) (level : ℕ) (f : Aff) : Prop :=
  ∃ j,T^[j] f.a=1 ∧ grade f.s+score j f.a≤cut+level

theorem add (j k x : ℕ) : score (j+k) x=score j (T^[k] x)+score k x :=by
  unfold score
  rw [show j+k=k+j by omega,shortcutOddCount_add]
  push_cast;ring
theorem cycle (j : ℕ) (hit : T^[j] 1=1) : score j 1=0 :=by
  have halves (n : ℕ) : T^[2*n] 1=1 ∧ score (2*n) 1=0 :=by
    induction n with
    | zero=>exact ⟨rfl,rfl⟩
    | succ n ih=>
      rw [Nat.mul_succ,Function.iterate_add_apply,add,show T^[2] 1=1 by decide +kernel,
        show score 2 1=0 by decide +kernel,ih.1,ih.2];simp
  have e:=halves (j/2)
  rcases Nat.mod_two_eq_zero_or_one j with ev|od
  · simpa only [show 2*(j/2)=j by omega] using e.2
  · rw [show j=1+2*(j/2) by omega,Function.iterate_add_apply,e.1] at hit
    exact False.elim ((by decide +kernel : T^[1] 1≠1) hit)

theorem fixed {x h j : ℕ} (a : T^[h] x=1) (b : T^[j] x=1) : score j x=score h x :=by
  have le {i k : ℕ} (order : i≤k) (ai : T^[i] x=1) (ak : T^[k] x=1) :
      score k x=score i x :=by
    have sum : k-i+i=k :=by omega
    have gap: T^[k-i] 1=1 :=by
      calc T^[k-i] 1=T^[k-i] (T^[i] x) :=congrArg (T^[k-i]) ai.symm
           _ = T^[k] x :=by rw [←Function.iterate_add_apply,sum]
           _ = 1 :=ak
    calc score k x=score (k-i+i) x :=by rw [sum]
         _ = _ :=by rw [add,ai,cycle _ gap,zero_add]
  rcases le_total h j with o|o
  · exact le o a b
  · exact (le o b a).symm

theorem read {f : Aff} {j : ℕ} (hit : T^[j] f.a=1) (cut : ℤ) (level : ℕ) :
    pass cut level f ↔ grade f.s+score j f.a≤cut+level :=by
  constructor
  · rintro ⟨i,yes,cheap⟩
    rwa [fixed hit yes] at cheap
  · exact fun h=>⟨j,hit,h⟩

theorem grade_mul {s t : ℕ} (sp : 0<s) (tp : 0<t) : grade (s*t)=grade s+grade t :=by
  simp [grade,Nat.factorization_mul sp.ne' tp.ne',Finsupp.add_apply];ring
theorem grade_two {s : ℕ} (sp : 0<s) : grade (2*s)=grade s+1 :=by
  rw [grade_mul (by decide) sp,show grade 2=1 by decide +kernel];ring
theorem grade_three {s : ℕ} (sp : 0<s) : grade (3*s)=grade s+2 :=by
  rw [grade_mul (by decide) sp,show grade 3=2 by decide +kernel];ring
theorem grade_nine {s : ℕ} (sp : 0<s) : grade (9*s)=grade s+4 :=by
  rw [grade_mul (by decide) sp,show grade 9=4 by decide +kernel];ring
theorem grade_pow (d : ℕ) : grade (2^d)=d :=by
  induction d with
  | zero=>decide +kernel
  | succ d ih=>rw [pow_succ',grade_two (by positivity),ih];push_cast;ring

private theorem step_data (f : Aff) (sp : 0<f.s) (ev : f.s%2=0) :
    f.step.a=T f.a ∧ grade f.step.s=grade f.s+score 1 f.a :=by
  have val:=f.eval_step ev 0
  simp only [Aff.eval,Nat.mul_zero,Nat.add_zero] at val
  refine ⟨val.symm,?_⟩
  have p : 0<f.s/2 :=by omega
  have two : grade f.s=grade (f.s/2)+1 :=by
    calc grade f.s=grade (2*(f.s/2)) :=congrArg grade (by omega)
         _ = _ :=grade_two p
  unfold Aff.step
  split
  · rename_i h
    have bit : Even f.a :=Nat.even_iff.mpr h
    have odd : score 1 f.a= -1 :=by simp [score,shortcutOddCount,bit]
    rw [odd,two];ring
  · rename_i h
    have bit : ¬Even f.a :=fun v=>h (Nat.even_iff.mp v)
    have odd : score 1 f.a=1 :=by simp [score,shortcutOddCount,bit]
    change grade (3*f.s/2)=_
    rw [show 3*f.s/2=3*(f.s/2) by omega,grade_three p,odd,two];ring

theorem step (cut : ℤ) (level : ℕ) (f : Aff) (sp : 0<f.s) (ev : f.s%2=0) :
    pass cut level f.step ↔ pass cut level f :=by
  obtain ⟨value,slope⟩:=step_data f sp ev
  constructor
  · rintro ⟨j,hit,low⟩
    rw [value] at hit
    refine ⟨j+1,by simpa only [Function.iterate_succ_apply] using hit,?_⟩
    rw [add]
    rw [slope,value] at low
    change grade f.s+(score j (T f.a)+score 1 f.a)≤_
    omega
  · rintro ⟨j,hit,low⟩
    have more : T^[j+2] f.a=1 :=by rw [Nat.add_comm,Function.iterate_add_apply,hit];decide
    have e : T^[j+1] f.step.a=1 :=by rw [value,←Function.iterate_succ_apply];exact more
    refine ⟨j+1,e,?_⟩
    have eq:=fixed hit more
    have score_add:=add (j+1) 1 f.a
    rw [slope,value]
    change score (j+2) f.a=score (j+1) (T f.a)+score 1 f.a at score_add
    omega

theorem sub (cut : ℤ) (d : ℕ) (f : Aff) (sp : 0<f.s) :
    pass cut (d+1) (f.sub 0) ↔ pass cut d f :=by
  unfold pass;dsimp only [Aff.sub];simp only [Nat.mul_zero,Nat.add_zero,grade_two sp,Nat.cast_add,Nat.cast_one]
  constructor <;> rintro ⟨j,h,p⟩ <;> exact ⟨j,h,by omega⟩

theorem purchased {f : Aff} (pos : 0<f.s) (anchor : f.a=1) {cut : ℤ} (avoid : grade f.s ≠ cut)
    (d : ℕ) : pass cut d (f.at_ 0 (2^d)).nine ↔ pass cut d (f.at_ 0 (2^d)) :=by
  have l : (f.at_ 0 (2^d)).a=1 :=by simp [Aff.at_,anchor]
  have r : (f.at_ 0 (2^d)).nine.a=8 :=by simp [Aff.nine,l]
  rw [read (j:=3) (by rw [r];decide +kernel),read (j:=0) (by simpa using l)]
  change grade (9*(f.s*2^d))+score 3 _≤_ ↔ grade (f.s*2^d)+score 0 _≤_
  rw [r,l,show score 3 8= -3 by decide +kernel,show score 0 1=0 by decide +kernel,
    grade_nine (Nat.mul_pos pos (by positivity)),grade_mul pos (by positivity),grade_pow]
  omega

#print axioms step
#print axioms purchased
end CollatzConjecture.WalletAffineRibbon
