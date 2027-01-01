import Collatz.Ledger.PowerMenuBill
import Collatz.Ledger.PowerMenuHigh

/-!
# Two uses of ordinary steps
A block transmits a uniform bound. On a specific binary class of
agreement, the same induction deletes the remaining bill of that class.
-/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PowerPairTransfer (Inv)
open PairedWalk (State avg lo hi grades rad rad_sq rad_nn)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 22000000

variable {P : ℕ → Prop} {x y : Arm} {n N l Q : ℕ} {B C : ℝ} {s : State}

def Bound (P : ℕ → Prop) (B : ℝ) (Q : ℕ) (C : ℝ) (n : ℕ) :=
  ∀ ⦃x y : Arm⦄ ⦃s : State⦄, either x y s → bill P x y n ≤ C*cost B Q s

def Forks (P : ℕ → Prop) (x y : Arm) (s : State) :=
  ∃ u v w z : Arm, either u v (lo s) ∧ either w z (hi s) ∧
    (∀ n, bill P x y (n+1) ≤ 1+(bill P u v n + bill P w z n)/2) ∧
    ∀ t, Hit P x y (t+1) → Hit P u v t ∨ Hit P w z t

theorem ordered.forks (a : ordered x y s) (inv : Inv P) : Forks P x y s := by
  obtain ⟨i,j,r,e,o⟩:=split x
  refine ⟨x.child 0 i,y.child 0 i,x.child 0 j,y.child 0 j,.inl (even_child a e),
    odd_child a o,fun n=>bill_children inv n r,fun t h=>?_⟩
  have d:=hit_succ x y inv h
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d
  exact d.symm

theorem either.forks (a : either x y s) (inv : Inv P) : Forks P x y s := by
  rcases a with a|a
  · exact a.forks inv
  obtain ⟨u,v,w,z,f,g,c,d⟩:=a.forks inv
  refine ⟨u,v,w,z,f,g,fun n=>?_,fun t h=>?_⟩
  · rw [bill_symm P x y]
    exact c n
  obtain ⟨i,r,e⟩:=h
  exact d t ⟨i,r,fun n=>(e n).symm⟩

theorem roll (inv : Inv P) (base : Bound P B Q C n) (a : either x y s) (l : ℕ) :
    bill P x y (n+l) ≤ l+C*avg l (cost B Q) s := by
  induction l generalizing x y s with
  | zero => simpa only [Nat.add_zero,Nat.cast_zero,zero_add,avg] using base a
  | succ l ih =>
    obtain ⟨u,v,w,z,f,g,c,_⟩:=a.forks inv
    rw [←Nat.add_assoc,avg,Nat.cast_succ]
    linarith only [c (n+l),ih f,ih g]

theorem hits (inv : Inv P) (cp : 0 ≤ C) (earlier : ∀ i<N, Bound P B Q C i)
    (a : either x y s) (h : Hit P x y l) (j : s.1+l ≤ Q) (k : n+l ≤ N) :
    bill P x y (n+l) ≤ l+C*(cost B Q s+102*l-B/2^l) := by
  induction l generalizing x y s with
  | zero =>
    rw [hit_zero x y h]
    simpa using mul_nonneg cp (sub_nonneg.mpr (mincost s B Q))
  | succ l ih =>
    obtain ⟨u,v,w,z,f,g,c,d⟩:=a.forks inv
    have r:=mul_le_mul_of_nonneg_left (ordinary B (s:=s) (Q:=Q) (by omega)) cp
    simp only [avg] at r
    have t:=grades s
    have u₀:=earlier (n+l) (by omega) f
    have w₀:=earlier (n+l) (by omega) g
    rw [←Nat.add_assoc,Nat.cast_succ,pow_succ,←div_div]
    rcases d l h with hl|hr
    · have b:=ih f hl (by omega) (by omega)
      linarith only [r,b,w₀,c (n+l),Nat.cast_nonneg (α:=ℝ) l,
        mul_nonneg cp (Nat.cast_nonneg (α:=ℝ) l)]
    have b:=ih g hr (by omega) (by omega)
    linarith only [r,b,u₀,c (n+l),Nat.cast_nonneg (α:=ℝ) l,
        mul_nonneg cp (Nat.cast_nonneg (α:=ℝ) l)]

def Limit (d : ℕ) := ∀ c : ℤ, |c| ≤ (10:ℤ)^20 → duration 0 c ≤ d

theorem exists_limit : ∃ d, Limit d := by
  obtain ⟨d,w⟩:=uniform_duration 0 (10^20)
  exact ⟨d,fun c h=>w 0 le_rfl c (by exact_mod_cast h)⟩

theorem box_hit {d : ℕ} (inv : Inv P) (lim : Limit d) (a : ordered x y s) (b : Box s) :
    ∃ l ≤ d, Hit P x y l := by
  have z : (s.2.natAbs:ℝ) ≤ 10^20 := by
    have m:=rad_sq s
    rw [PairedWalk.mass,b.1,pow_zero,div_one] at m
    nlinarith only [b.2,rad_nn s,m]
  have u : |s.2| ≤ (10:ℤ)^20 := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast z
  have j:=serves inv x y a.eq
  rw [a.off,b.1] at j
  exact ⟨_,lim _ u,j⟩

#print axioms roll
#print axioms hits
#print axioms box_hit
end
end CollatzConjecture.PowerMenu
