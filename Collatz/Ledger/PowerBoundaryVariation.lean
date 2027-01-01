import Collatz.Ledger.PowerBoundaryQuartet
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite block estimates for labels at 1+3n

Compare a whole interval to one fixed sample per block. Only a block
with a label change can incur an error. All constants here are finite
and the bound is local to the specified interval.
-/
namespace CollatzConjecture.PowerBoundaryVariation
open PowerBoundaryQuartet (total mark line changeAt edge)
open PowerPairTransfer (Inv)
set_option maxHeartbeats 48000000
set_option maxRecDepth 54000
noncomputable section

variable {P : ℕ → Prop} {i j k r a b : ℕ}

def g (P : ℕ → Prop) (j : ℕ) := mark (line P j)
abbrev A (P : ℕ → Prop) := total (g P)
abbrev D (P : ℕ → Prop) := total (changeAt P)

theorem mono (f : ℕ → ℕ) : Monotone (total f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total]
  omega

theorem bit (P : ℕ → Prop) (n : ℕ) : g P n=0 ∨ g P n=1 := by
  unfold g mark
  split <;> omega

theorem small (P : ℕ → Prop) (n : ℕ) : g P n ≤ 1 := by
  have:=bit P n
  omega

theorem bounded (P : ℕ → Prop) (h : j ≤ k) : A P k+j ≤ A P j+k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have t : A P (k+1)=A P k+g P k := rfl
    have:=small P k
    omega

theorem contact (P : ℕ → Prop) (ij : i ≤ j) (eq : D P i=D P j) :
    g P i=g P j := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    have v : D P i ≤ D P j := mono _ h
    have e : D P i=D P j+changeAt P j := eq
    have z : changeAt P j=0 := by omega
    have l : line P j ↔ line P (j+1) := (PowerBoundaryQuartet.equal ..).mp z
    refine (ih (by omega)).trans ?_
    unfold g
    rw [propext l]

theorem flat (P : ℕ → Prop) (eq : D P i=D P (i+k)) :
    A P (i+k)=A P i + k*g P i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have x : D P i ≤ D P (i+k) := mono _ (by omega)
    have y : D P (i+k) ≤ D P (i+(k+1)) := mono _ (by omega)
    have fe : D P i=D P (i+k) := le_antisymm x (y.trans_eq eq.symm)
    have h:=contact P (show i ≤ i+k by omega) fe
    rw [←Nat.add_assoc,show A P (i+k+1)=A P (i+k)+g P (i+k) from rfl,
      ih fe,←h,Nat.succ_mul,Nat.add_assoc]

theorem block (P : ℕ → Prop) (ir : i ≤ r) (rk : r ≤ i+k) :
    |((A P (i+k):ℝ)-A P i)-(k:ℝ)*g P r| ≤
      (k:ℝ)*((D P (i+k):ℝ)-D P i) := by
  have x : D P i ≤ D P r := mono _ ir
  have y : D P r ≤ D P (i+k) := mono _ rk
  by_cases h : D P i=D P (i+k)
  · rw [flat P h,←contact P ir (by omega),←h]
    push_cast
    simp
  have z : (1:ℝ) ≤ (D P (i+k):ℝ)-D P i := by
    have u : (D P i:ℝ)+1 ≤ D P (i+k) := by exact_mod_cast (show D P i+1 ≤ D P (i+k) by omega)
    linarith
  apply le_trans _ (show (k:ℝ) ≤ k*((D P (i+k):ℝ)-D P i) from le_mul_of_one_le_right (by positivity) z)
  have v : (A P i:ℝ) ≤ A P (i+k) := by exact_mod_cast (show A P i≤A P (i+k) from mono _ (by omega))
  have w : (A P (i+k):ℝ) ≤ A P i + (k:ℝ) := by
    have e:=bounded P (show i ≤ i+k by omega)
    exact_mod_cast (show A P (i+k) ≤ A P i+k by omega)
  have f : (k:ℝ)*g P r ≤ (k:ℝ) :=
    mul_le_of_le_one_right (by positivity) (by exact_mod_cast small P r)
  have l : 0 ≤ (k:ℝ)*g P r := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sample (P : ℕ → Prop) (f : ℕ → ℕ)
    (each : ∀ s, ∃ r, k*s ≤ r ∧ r ≤ k*s+k ∧ g P r=f s)
    (h : a ≤ b) :
    |((A P (k*b):ℝ)-A P (k*a))-(k:ℝ)*((total f b:ℝ)-total f a)| ≤
      (k:ℝ)*((D P (k*b):ℝ)-D P (k*a)) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    obtain ⟨r,h,q,e⟩:=each b
    have z:=block P h q
    rw [e] at z
    rw [Nat.mul_succ,show total f (b+1)=total f b+f b from rfl,Nat.cast_add]
    convert (abs_add_le _ _).trans (add_le_add ih z) using 1 <;> ring_nf

theorem triple (inv : Inv P) (n : ℕ) : g P (6*n+1)=g P (2*n) := by
  have p : ¬Even (1+3*(2*n)) := by rintro ⟨x,e⟩;omega
  have h:=inv (1+3*(2*n))
  rw [shortcutStep,ite_eq_right p,show (3*(1+3*(2*n))+1)/2=2+9*n by omega] at h
  have l : line P (6*n+1) ↔ line P (2*n) := by
    unfold line
    rw [show 1+3*(6*n+1)=2*(2+9*n) by omega,PowerBoundaryQuartet.halves inv,h]
  unfold g
  rw [propext l]

theorem quadruple (inv : Inv P) (h : a ≤ b) :
    |((A P (4*b):ℝ)-A P (4*a))-4*((A P b:ℝ)-A P a)| ≤
      4*((D P (4*b):ℝ)-D P (4*a)) := by
  have sample4 (s : ℕ) : ∃ r, 4*s≤r ∧ r≤4*s+4 ∧ g P r=g P s := by
    refine ⟨4*s+1,by omega,by omega,?_⟩
    unfold g
    rw [propext (PowerBoundaryQuartet.four inv s)]
  simpa only [Nat.cast_ofNat] using sample P _ sample4 h

theorem three (inv : Inv P) (n : ℕ) :
    |(A P (6*n):ℝ)-3*(A P (2*n):ℝ)| ≤ 12*(D P (6*n):ℝ) := by
  let f (i : ℕ) := g P (2*i)
  have s:=sample (k:=6) P f (fun i => ⟨6*i+1,by omega,by omega,triple inv i⟩)
    (show 0≤n by omega)
  have t:=sample (k:=2) P f (fun i => ⟨2*i,by omega,by omega,rfl⟩) (show 0≤n by omega)
  simp only [A,D,total,Nat.cast_zero,sub_zero,Nat.cast_ofNat] at s t
  have d : (D P (2*n):ℝ) ≤ D P (6*n) := by
    exact_mod_cast (show D P (2*n) ≤ D P (6*n) from mono _ (by omega))
  rw [abs_le] at s t ⊢
  unfold A D at *
  constructor <;> linarith

#print axioms mono
#print axioms bit
#print axioms small
#print axioms bounded
#print axioms contact
#print axioms flat
#print axioms block
#print axioms sample
#print axioms triple
#print axioms quadruple
#print axioms three
end
end CollatzConjecture.PowerBoundaryVariation
