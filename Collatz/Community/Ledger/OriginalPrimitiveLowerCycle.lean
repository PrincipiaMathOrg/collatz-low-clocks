import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains
import Collatz.Ledger.SignedShortcutClock

/-! # The signed lower orbit of the primitive twelve-step center

Numerators use the odd denominator 139. After 21 steps the signed
orbit enters a 136-step loop with 74 odd steps. Dyadic divisibility of
139x+482 identifies the ordinary parity word and its complete affine
position to that precision.
-/
namespace CollatzConjecture.OriginalPrimitiveLowerCycle
open Function
open OriginalRowZeroPrimitiveChains (mass)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000

private def advance (p : ℤ×ℕ) : ℤ×ℕ :=
  if p.1%2=0 then (p.1/2,p.2) else ((3*p.1+139)/2,p.2+1)

def ref (n : ℕ) : ℤ×ℕ := advance^[n] (-482,0)
private def bump (a : ℕ) (p : ℤ×ℕ) : ℤ×ℕ := (p.1,p.2+a)

private theorem ref_add (i j : ℕ) : ref (i+j)=advance^[j] (ref i) := by
  dsimp only [ref]
  rw [Nat.add_comm i j,iterate_add_apply]

private theorem commutes (n a : ℕ) (p : ℤ×ℕ) :
    advance^[n] (bump a p)=bump a (advance^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    generalize advance^[n] p=q
    dsimp only [advance,bump]
    split <;> simp_all [Nat.add_assoc,Nat.add_comm]

private theorem shift {i d o : ℕ} (eq : ref (i+d)=bump o (ref i)) (s : ℕ) :
    ref ((i+s)+d)=bump o (ref (i+s)) := by
  rw [show (i+s)+d=(i+d)+s by omega,ref_add (i+d) s,eq,commutes,←ref_add]

private theorem repeat_lap {i d o : ℕ} (eq : ref (i+d)=bump o (ref i)) (k : ℕ) :
    ref (i+d*k)=bump (o*k) (ref i) := by
  induction k with
  | zero => simp [bump]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,shift eq (d*k),ih]
    simp [bump,Nat.add_assoc]

private theorem lap {i : ℕ} (cycle : 21≤ i) : ref (i+136)=bump 74 (ref i) := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le cycle
  exact shift (i:=21) (d:=136) (o:=74) (by decide +kernel) s

theorem cycle_data : ref 21=(242,9) ∧ ref 157=(242,83) := by decide +kernel

/-- Every return to a signed numerator has the same long-run odd frequency. -/
theorem recurrence {i d o : ℕ} (num : (ref (i+d)).1=(ref i).1)
    (count : (ref (i+d)).2=(ref i).2+o) : 136*o=74*d := by
  have eq : ref (i+d)=bump o (ref i) := Prod.ext num count
  have one:=repeat_lap (shift eq 21) 136
  have other:=repeat_lap (lap (by omega : 21≤ i+21)) d
  rw [Nat.mul_comm d 136] at one
  have same:=congrArg Prod.snd (one.symm.trans other)
  dsimp only [bump] at same
  omega

private theorem laps {k : ℕ} (kp : 2≤k) :
    (ref (11*(k+136))).2=(ref (11*k)).2+814 := by
  have h:=congrArg Prod.snd (repeat_lap (lap (by omega : 21≤11*k)) 11)
  rw [show 11*(k+136)=11*k+136*11 by omega]
  exact h

set_option maxHeartbeats 3500000 in
private theorem envelope_table : ∀ k : Fin 138, 68*(ref (11*k.val)).2≤407*k.val+169 := by decide +kernel

/-- The constant 169 is attained at depth 33. -/
theorem envelope (k : ℕ) : 68*(ref (11*k)).2≤407*k+169 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases short : k<138
    · exact envelope_table ⟨k,short⟩
    · let p:=k-136
      have low : 2≤p := by dsimp only [p];omega
      have eq : p+136=k := Nat.sub_add_cancel (by omega)
      have before:=ih p (by dsimp only [p];omega)
      have step:=laps low
      rw [eq] at step
      omega

theorem envelope_sharp : 68*(ref (11*33)).2=407*33+169 := by decide +kernel

private theorem physical_step {x : ℕ} {z u : ℤ} (o : ℕ) (shape : 139*(x:ℤ)-z=2*u) :
    139*((T x:ℕ):ℤ)-(advance (z,o)).1=3^(if Even x then 0 else 1 : ℕ)*u ∧
    (advance (z,o)).2=o+(if Even x then 0 else 1) := by
  by_cases even : Even x
  · have ex:=Nat.even_iff.mp even
    have ez : z%2=0 := by omega
    have h : 2*T x=x := by rw [shortcutStep,ite_eq_left even];omega
    have cast : 2*((T x:ℕ):ℤ)=(x:ℤ) := by exact_mod_cast h
    simp only [advance,ez,ite_true,ite_eq_left even,pow_zero,one_mul,Nat.add_zero,and_true]
    omega
  · have ex : x%2≠0 := fun h=>even (Nat.even_iff.mpr h)
    have ez : ¬z%2=0 := by omega
    have h : 2*T x=3*x+1 := by rw [shortcutStep,ite_eq_right even];omega
    have cast : 2*((T x:ℕ):ℤ)=3*(x:ℤ)+1 := by exact_mod_cast h
    simp only [advance,ite_eq_right ez,ite_eq_right even,pow_one,and_true]
    omega

theorem track {x d q : ℕ} (phase : mass x=2^d*q) {i : ℕ} (room : i≤d) :
    shortcutOddCount i x=(ref i).2 ∧
    139*((T^[i] x:ℕ):ℤ)-(ref i).1=2^(d-i)*(3^(ref i).2*(q:ℤ)) := by
  induction i with
  | zero =>
    refine ⟨rfl,?_⟩
    change 139*(x:ℤ)-(-482)=2^(d-0)*(3^(0:ℕ)*(q:ℤ))
    have raw : 139*(x:ℤ)+482=2^d*(q:ℤ) := by exact_mod_cast phase
    simpa using raw
  | succ i ih =>
    obtain ⟨odd,position⟩:=ih (by omega)
    let z:=(ref i).1
    let o:=(ref i).2
    let u:ℤ:=2^(d-(i+1))*(3^o*(q:ℤ))
    have form : 139*((T^[i] x:ℕ):ℤ)-z=2*u := by
      rw [position]
      dsimp only [u,o]
      rw [show d-i=(d-(i+1))+1 by omega,pow_succ]
      ring
    obtain ⟨move,tally⟩:=physical_step o form
    have nxt : ref (i+1)=advance (z,o) := iterate_succ_apply' .. 
    have score : shortcutOddCount (i+1) x=(ref (i+1)).2 := by
      rw [shortcutOddCount_add i 1 x,odd,nxt,tally]
      simp only [shortcutOddCount,Nat.zero_add,o]
    refine ⟨score,?_⟩
    rw [iterate_succ_apply',nxt,move,tally,pow_add]
    dsimp only [u]
    ring

#print axioms recurrence
#print axioms envelope
#print axioms track
end CollatzConjecture.OriginalPrimitiveLowerCycle
