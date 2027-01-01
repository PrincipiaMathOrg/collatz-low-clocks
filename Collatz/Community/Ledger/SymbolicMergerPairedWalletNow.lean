import Collatz.Community.Ledger.SymbolicMergerPairCarryNow
import Collatz.Community.Ledger.SymbolicMergerOrientedCleanupNow

namespace CollatzConjecture.SymbolicMergerPairedWalletNow
open SymbolicMergerClocks SymbolicMergerValuation SymbolicMergerPairCarryNow
open private nu_even from Collatz.Community.Ledger.SymbolicMergerValuation
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

private theorem tau_even (n : ℕ) (hp : 0<n) (he : n%2=0) : 3≤tau n := by
  unfold tau
  rw [if_pos he,nu_even n hp he]
  omega

private theorem pow_mono (a b : ℕ) (h : a≤b) : (2:ℕ)^a≤2^b :=
  Nat.pow_le_pow_right (by decide) h

private theorem pair_cost (l B A F : ℕ) (hl : l≤B) (hB : 6≤B)
    (h : (l≤3 ∧ 8*F≤3*A) ∨ (l≤4 ∧ 16*F≤3*A) ∨ 64*F≤9*A) :
    2^(8*l+101)*F^17≤2^(8*B)*3^34*A^17 := by
  rcases h with ⟨h3,hp⟩|⟨h4,hp⟩|hp
  · have p := Nat.pow_le_pow_left hp 17
    rw [mul_pow,mul_pow,show (8:ℕ)^17=2^51 by decide] at p
    have hfac : (2:ℕ)^(8*l+50)≤2^(8*B)*3^17 := by
      calc
        _ ≤ 2^(8*B+26) := pow_mono _ _ (by omega)
        _ = 2^(8*B)*2^26 := by rw [pow_add]
        _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
    calc
      _ = 2^(8*l+50)*(2^51*F^17) := by rw [←mul_assoc,←pow_add]
      _ ≤ 2^(8*l+50)*(3^17*A^17) := Nat.mul_le_mul_left _ p
      _ ≤ (2^(8*B)*3^17)*(3^17*A^17) := Nat.mul_le_mul_right _ hfac
      _ = _ := by ring
  · have p := Nat.pow_le_pow_left hp 17
    rw [mul_pow,mul_pow,show (16:ℕ)^17=2^68 by decide] at p
    have hfac : (2:ℕ)^(8*l+33)≤2^(8*B)*3^17 := by
      calc
        _ ≤ 2^(8*B+17) := pow_mono _ _ (by omega)
        _ = 2^(8*B)*2^17 := by rw [pow_add]
        _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
    calc
      _ = 2^(8*l+33)*(2^68*F^17) := by rw [←mul_assoc,←pow_add]
      _ ≤ 2^(8*l+33)*(3^17*A^17) := Nat.mul_le_mul_left _ p
      _ ≤ (2^(8*B)*3^17)*(3^17*A^17) := Nat.mul_le_mul_right _ hfac
      _ = _ := by ring
  · have p := Nat.pow_le_pow_left hp 17
    rw [mul_pow,mul_pow,show (64:ℕ)^17=2^102 by decide,
      show (9:ℕ)^17=3^34 by decide] at p
    calc
      _ ≤ 2^(8*B+102)*F^17 := Nat.mul_le_mul_right _ (pow_mono _ _ (by omega))
      _ = 2^(8*B)*(2^102*F^17) := by rw [pow_add];ring
      _ ≤ 2^(8*B)*(3^34*A^17) := Nat.mul_le_mul_left _ p
      _ = _ := by ring

/-- Pair the two consecutive decrements before estimating the carry. -/
theorem paired_decrement (q : ℕ) (e : ℤ) (he : q%2=0) :
    ∃ l : ℕ, l≤tau (q+2)+3 ∧ ∃ f : ℤ,
      2^(8*l+101)*potential q f^17≤
        2^(8*(tau (q+2)+3))*3^34*potential (q+2) e^17 ∧
      ∀ H : ℕ, At q f H → At (q+2) e (H+l) := by
  obtain ⟨i,hi,g,heven,_,back1⟩ := decrement_carry (q+1) e
  obtain ⟨j,hj,f,_,hcarry,back2⟩ := decrement_carry q g
  have ht : tau (q+1)=1 := by unfold tau;rw [if_neg (by omega)]
  have hj2 : j≤2 := by omega
  have hB := tau_even (q+2) (by omega) (by omega)
  change i≤tau (q+2)+1 at hi
  have hl : i+j≤tau (q+2)+3 := by omega
  have hcases := heven (by omega)
  rw [pow_succ (3:ℕ)] at hcases
  have p1 : potential q f=f.natAbs+11*3^q := rfl
  have p2 : potential (q+2) e=e.natAbs+99*3^q := by
    unfold potential
    rw [pow_succ (3:ℕ),pow_succ (3:ℕ)]
    ring
  have hc : (i+j≤3 ∧ 8*potential q f≤3*potential (q+2) e) ∨
      (i+j≤4 ∧ 16*potential q f≤3*potential (q+2) e) ∨
      64*potential q f≤9*potential (q+2) e := by
    rw [p1,p2]
    rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|h2
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inr (by omega))
  refine ⟨i+j,hl,f,pair_cost _ _ _ _ hl (by omega) hc,?_⟩
  intro H h
  have h' := back1 (H+j) (back2 H h)
  simpa [Nat.add_assoc,Nat.add_comm i j] using h'

private theorem combine_pay (l k w v A F G B C n z : ℕ)
    (h1 : 2^(8*l+w)*F^17≤2^(8*B)*3^(17*n)*G^17)
    (h2 : 2^(8*k+v)*G^17≤2^(8*C)*3^(17*z)*A^17) :
    2^(8*(l+k)+(w+v))*F^17≤2^(8*(B+C))*3^(17*(n+z))*A^17 := by
  calc
    _ = (2^(8*l+w)*F^17)*2^(8*k+v) := by
      rw [show 8*(l+k)+(w+v)=8*l+w+(8*k+v) by omega,pow_add];ring
    _ ≤ (2^(8*B)*3^(17*n)*G^17)*2^(8*k+v) := Nat.mul_le_mul_right _ h1
    _ = (2^(8*B)*3^(17*n))*(2^(8*k+v)*G^17) := by ring
    _ ≤ (2^(8*B)*3^(17*n))*(2^(8*C)*3^(17*z)*A^17) := Nat.mul_le_mul_left _ h2
    _ = _ := by
      rw [show 8*(B+C)=8*B+8*C by omega,show 17*(n+z)=17*n+17*z by omega,
        pow_add,pow_add];ring

private theorem reduce_even (n : ℕ) (e : ℤ) :
    ∃ l : ℕ, l≤budget (2*n) ∧ ∃ f : ℤ,
      2^(8*l+101*n)*potential 0 f^17≤2^(8*budget (2*n))*3^(17*(2*n))*potential (2*n) e^17 ∧
      ∀ H : ℕ, At 0 f H → At (2*n) e (H+l) := by
  induction n generalizing e with
  | zero =>
    have hz : budget 0=0 := by have hh := budget_le 0;omega
    exact ⟨0,by simp [hz],e,by simp [hz],by intro H h;simpa using h⟩
  | succ n ih =>
    obtain ⟨k,hk,g,pg,back⟩ := paired_decrement (2*n) e (by omega)
    obtain ⟨l,hl,f,pf,go⟩ := ih g
    have t : tau (2*n+1)=1 := by unfold tau;rw [if_neg (by omega)]
    have hb1 : budget (2*n+1)=budget (2*n)+2 := by
      have h := budget_step (2*n+1) (by omega)
      rw [show 2*n+1-1=2*n by omega,t] at h
      omega
    have hb2 : budget (2*(n+1))=budget (2*n)+(tau (2*n+2)+3) := by
      have h := budget_step (2*n+2) (by omega)
      rw [show 2*n+2-1=2*n+1 by omega,hb1] at h
      rw [show 2*(n+1)=2*n+2 by omega]
      omega
    have hp : 2^(8*k+101)*potential (2*n) g^17≤
        2^(8*(tau (2*n+2)+3))*3^(17*2)*potential (2*n+2) e^17 := by
      simpa using pg
    have pay := combine_pay l k (101*n) 101 (potential (2*n+2) e) (potential 0 f)
      (potential (2*n) g) (budget (2*n)) (tau (2*n+2)+3) (2*n) 2 pf hp
    refine ⟨l+k,by omega,f,?_,?_⟩
    · rw [hb2]
      simpa only [show 101*(n+1)=101*n+101 by omega,show 2*(n+1)=2*n+2 by omega] using pay
    · intro H h
      have h' := back (H+l) (go H h)
      simpa [Nat.add_assoc,show 2*(n+1)=2*n+2 by omega] using h'

private theorem odd_cost (q : ℕ) (e : ℤ) (he : q%2=0) :
    ∃ l : ℕ, l≤2 ∧ ∃ f : ℤ,
      2^(8*l+34)*potential q f^17≤2^16*3^17*potential (q+1) e^17 ∧
      ∀ H : ℕ, At q f H → At (q+1) e (H+l) := by
  obtain ⟨l,hl,f,_,hc,back⟩ := decrement_carry q e
  have ht : tau (q+1)=1 := by unfold tau;rw [if_neg (by omega)]
  have hl2 : l≤2 := by omega
  have hp : 4*potential q f≤3*potential (q+1) e := by
    unfold potential
    rw [pow_succ (3:ℕ)]
    omega
  have p := Nat.pow_le_pow_left hp 17
  rw [mul_pow,mul_pow,show (4:ℕ)^17=2^34 by decide] at p
  refine ⟨l,hl2,f,?_,back⟩
  calc
    _ = 2^(8*l)*(2^34*potential q f^17) := by rw [pow_add];ring
    _ ≤ 2^(8*l)*(3^17*potential (q+1) e^17) := Nat.mul_le_mul_left _ p
    _ ≤ 2^16*(3^17*potential (q+1) e^17) :=
      Nat.mul_le_mul_right _ (pow_mono _ _ (by omega))
    _ = _ := by ring

private theorem reduce_paired (q : ℕ) (e : ℤ) :
    ∃ l : ℕ, l≤budget q ∧ ∃ f : ℤ,
      2^(8*l+101*(q/2)+34*(q%2))*potential 0 f^17≤
        2^(8*budget q)*3^(17*q)*potential q e^17 ∧
      ∀ H : ℕ, At 0 f H → At q e (H+l) := by
  let n := q/2
  by_cases he : q%2=0
  · have hn : q=2*n := by dsimp [n];omega
    rw [hn]
    obtain ⟨l,hl,f,hf,go⟩ := reduce_even n e
    exact ⟨l,hl,f,by simpa only [show (2*n)/2=n by omega,show (2*n)%2=0 by omega,mul_zero,add_zero] using hf,go⟩
  · have hn : q=2*n+1 := by dsimp [n];omega
    rw [hn]
    obtain ⟨k,hk,g,pg,back⟩ := odd_cost (2*n) e (by omega)
    obtain ⟨l,hl,f,pf,go⟩ := reduce_even n g
    have ht : tau (2*n+1)=1 := by unfold tau;rw [if_neg (by omega)]
    have hb : budget (2*n+1)=budget (2*n)+2 := by
      have h := budget_step (2*n+1) (by omega)
      rw [show 2*n+1-1=2*n by omega,ht] at h
      omega
    have pg' : 2^(8*k+34)*potential (2*n) g^17≤2^(8*2)*3^(17*1)*potential (2*n+1) e^17 := by
      simpa using pg
    have pay := combine_pay l k (101*n) 34 (potential (2*n+1) e) (potential 0 f)
      (potential (2*n) g) (budget (2*n)) 2 (2*n) 1 pf pg'
    refine ⟨l+k,by omega,f,?_,?_⟩
    · rw [hb]
      simpa only [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega,mul_one,
        Nat.add_assoc] using pay
    · intro H h
      simpa [Nat.add_assoc] using back (H+l) (go H h)

/-- The paired clock wallet, with a separate oriented zero-gap cleanup. -/
theorem paired_wallet_merger (q : ℕ) (e : ℤ) :
    ∃ H : ℕ, At q e H ∧
      2^(8*H+45*(q/2)+18*(q%2))≤2^39*3^(17*q)*potential q e^17 := by
  obtain ⟨l,hl,f,hf,go⟩ := reduce_paired q e
  let E := q/2
  let ep := q%2
  have hq : q=2*E+ep := by dsimp [E,ep];omega
  have hb : budget q≤7*E+2*ep := by
    by_cases he : q%2=0
    · have h := budget_le q
      dsimp [E,ep] at *
      omega
    · have ht : tau q=1 := by unfold tau;rw [if_neg he]
      have h := budget_step q (by omega)
      rw [ht] at h
      have hh := budget_le (q-1)
      dsimp [E,ep] at *
      omega
  have pay : 2^(8*l+101*E+34*ep)*potential 0 f^17≤
      2^(56*E+16*ep)*3^(17*q)*potential q e^17 := by
    change 2^(8*l+101*E+34*ep)*potential 0 f^17≤_ at hf
    exact hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (pow_mono _ _ (by omega))))
  obtain ⟨h,hh,hc⟩ := SymbolicMergerOrientedCleanupNow.oriented_cleanup_signed f
  have hpot : max 1 (f.natAbs-1)≤potential 0 f := by
    unfold potential
    simp <;> omega
  have hc' : (2:ℕ)^(8*h)≤2^39*potential 0 f^17 :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpot _))
  refine ⟨h+l,go h hh,?_⟩
  change (2:ℕ)^(8*(h+l)+45*E+18*ep)≤2^39*3^(17*q)*potential q e^17
  have hm : (2:ℕ)^(56*E+16*ep)*2^(8*(h+l)+45*E+18*ep)≤
      2^(56*E+16*ep)*(2^39*3^(17*q)*potential q e^17) := by
    calc
      _ = 2^(8*l+101*E+34*ep)*2^(8*h) := by rw [←pow_add,←pow_add];congr 1;omega
      _ ≤ 2^(8*l+101*E+34*ep)*(2^39*potential 0 f^17) := Nat.mul_le_mul_left _ hc'
      _ = 2^39*(2^(8*l+101*E+34*ep)*potential 0 f^17) := by ring
      _ ≤ 2^39*(2^(56*E+16*ep)*3^(17*q)*potential q e^17) := Nat.mul_le_mul_left _ pay
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hm (by positivity)

#print axioms paired_decrement
#print axioms paired_wallet_merger
end CollatzConjecture.SymbolicMergerPairedWalletNow
