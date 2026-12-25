import Collatz.Ledger.PowerPairedControlCycles

/-!
# Excluded classes around every point of the S46 control audit

The reference data are the 17 normalized points in Principia
n-515164b7c7 (uimspeedrun). The integers range over every lift of
each class, at any of the five chosen witnesses for the original
strict predicate. A denominator in the data is positive. The single
negative control is handled separately at -3.
-/
namespace CollatzConjecture.PowerPairedControls
open PowerPairedGaps (Data U Reverse)
open PowerCofactorJoins (B)
open PowerPairedLists (Chosen)
open PowerLeftRay (iterate)
set_option maxHeartbeats 5200000
set_option maxRecDepth 64000

variable {D p a b c h k j r t v n K : ℕ} {s : Data}


set_option exponentiation.threshold 50000
set_option maxHeartbeats 28000000

structure Sample where
  den : ℕ
  num : ℕ
  pre : ℕ
  cnt : ℕ
  atCycle : ℕ
  period : ℕ
  odd : ℕ
  laps : ℕ
  deriving DecidableEq

def Sample.start (x : Sample) := 6*x.num+x.den
def Sample.length (x : Sample) := x.pre+x.period*x.laps
def Sample.count (x : Sample) := x.cnt+x.odd*x.laps

def Sample.Valid (x : Sample) : Prop :=
  x.den%2=1 ∧ ¬x.den ∣ x.start ∧
  word false x.den x.start x.pre=some (x.atCycle,x.cnt) ∧
  word false x.den x.atCycle x.period=some (x.atCycle,x.odd) ∧
  0<x.length ∧ x.start<2^x.length ∧ 865*3^x.count≤2^x.length ∧
  865*(x.atCycle+3^x.count)<x.start+2^x.length

instance (x : Sample) : Decidable x.Valid := by unfold Sample.Valid; infer_instance

def table : List Sample := [
  ⟨5, 131, 18, 12, 1639, 27, 17, 212⟩,
  ⟨5, 59, 0, 0, 359, 27, 17, 194⟩,
  ⟨13, 461, 25, 14, 422, 8, 5, 106⟩,
  ⟨13, 283, 20, 12, 908, 8, 5, 131⟩,
  ⟨13, 25, 1, 1, 251, 8, 5, 151⟩,
  ⟨13, 35, 1, 1, 341, 8, 5, 151⟩,
  ⟨13, 45, 0, 0, 283, 8, 5, 144⟩,
  ⟨13, 29, 1, 1, 287, 8, 5, 151⟩,
  ⟨13, 51, 0, 0, 319, 8, 5, 144⟩,
  ⟨29, 417, 1, 1, 3811, 65, 41, 686⟩,
  ⟨29, 1171, 0, 0, 7055, 65, 41, 651⟩,
  ⟨71, 419, 0, 0, 2585, 27, 17, 194⟩,
  ⟨71, 167, 29, 21, 24586, 27, 17, 271⟩,
  ⟨71, 427, 1, 1, 3985, 27, 17, 204⟩,
  ⟨71, 675, 0, 0, 4121, 27, 17, 194⟩,
  ⟨71, 137, 22, 16, 10330, 27, 17, 254⟩]

theorem checked : ∀ x ∈ table, x.Valid := by decide +kernel

theorem advance_middle (l : 0<h) (p : 6*a+D<2^h)
    (g : D*t%2^(h-1)=a) : D*(6*t+1)%2^h=6*a+D := by
  obtain ⟨v,e⟩ : ∃ v, D*t=a+2^(h-1)*v :=
    ⟨D*t/2^(h-1),by rw [← g,Nat.mod_add_div]⟩
  have q : D*(6*t+1)=6*a+D+2^h*(3*v) := by
    calc
      _ = 6*(D*t)+D := by ring
      _ = _ := by rw [e,show 2^h=2*2^(h-1) by rw [← pow_succ',Nat.sub_add_cancel l]]; ring
  rw [q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]

theorem Sample.Valid.exclude {x : Sample} (v : x.Valid) (u : U s)
    (o : Chosen s.w s.u s.c s.e s.f t) :
    x.den*t%2^(x.length-1) ≠ x.num := by
  obtain ⟨d,i,f,g,l,p,m,y⟩:=v
  have c:= (forward d f).append ((forward d g).repeat_word x.laps)
  exact fun e => (chosen u o).positive u c p i m y (advance_middle l p e)

theorem minus_middle (l : 3^h ∣ t+3) : 3^(h+1) ∣ 1*(6*t+1)+17 := by
  obtain ⟨v,e⟩:=l
  exact ⟨2*v,by rw [pow_succ,show 1*(6*t+1)+17=6*(t+3) by omega,e]; ring⟩

theorem minus_three (u : U s) (o : Chosen s.w s.u s.c s.e s.f t) :
    ¬3^720 ∣ t+3 := by
  have e : word true 1 17 11=some (17,7) := by decide +kernel
  have a:= (reverse (by decide) (by decide) e).repeat_word 103
  exact fun h => (chosen u o).negative u a (by decide) (by decide +kernel)
    (by decide +kernel) (minus_middle h)

theorem all_chosen (u : U s) (o : Chosen s.w s.u s.c s.e s.f t) :
    (¬3^720 ∣ t+3) ∧
      ∀ x ∈ table, x.den*t%2^(x.length-1) ≠ x.num :=
  ⟨minus_three u o,fun x h => (checked x h).exclude u o⟩

theorem fifth (u : U s) (o : Chosen s.w s.u s.c s.e s.f t) :
    5*t%2^5741 ≠ 131 :=
  (all_chosen u o).2 ⟨5,131,18,12,1639,27,17,212⟩ (List.mem_cons_self ..)

#print axioms checked
#print axioms advance_middle
#print axioms Sample.Valid.exclude
#print axioms minus_middle
#print axioms minus_three
#print axioms all_chosen
#print axioms fifth
end CollatzConjecture.PowerPairedControls
