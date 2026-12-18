import Collatz.Community.Ledger.PairedWalkDensity

/-!
# A one-step correction when the two parity bits agree

The harmonic height charge has zero drift on the equal-parity steps.
Cap the number of common factors of two by the binary valuation of
3^h-1. Even on this part of the state space one of the two children
loses at least one unit and neither gains.
-/
namespace CollatzConjecture.PowerMenu
open PairedWalk
open scoped Classical
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 16000000

variable {s : State} {k l n : ℕ} {c : ℤ}

def Fits (k : ℕ) (c : ℤ) (n : ℕ) :=
  (2:ℤ)^n ∣ c ∧ (2:ℤ)^n ∣ 3^k-1

theorem Fits.down (f : Fits k c n) (u : l≤n) : Fits k c l :=
  ⟨(pow_dvd_pow _ u).trans f.1,(pow_dvd_pow _ u).trans f.2⟩

theorem limit (k : ℕ) (c : ℤ) : k=0 ∨ ¬Fits k c (2*k+1) := by
  by_cases z : k=0
  · exact Or.inl z
  right
  intro a
  have e : (1:ℤ)<3^k := one_lt_pow₀ (by norm_num) z
  have t : (2:ℤ)^(2*k+1) ≤ 3^k-1 := Int.le_of_dvd (by omega) a.2
  have b : (3:ℤ)^k ≤ 2^(2*k+1) := by
    rw [pow_succ,pow_mul]
    have g : (3:ℤ)^k ≤ (2^2)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    linarith [show (0:ℤ)≤(2^2)^k by positivity]
  omega

theorem stop (k : ℕ) (c : ℤ) : ∃ n : ℕ, k=0 ∨ ¬Fits k c (n+1) :=
  ⟨2*k,limit k c⟩

def cap (s : State) := Nat.find (stop s.1 s.2)

theorem cap_le (s : State) : cap s ≤ 2*s.1 :=
  Nat.find_min' (stop s.1 s.2) (limit s.1 s.2)

theorem cap_stop (p : 0<k) (e : Fits k c (n+1)) : n < cap (k,c) := by
  by_contra! b
  have w : k=0 ∨ ¬Fits k c (cap (k,c)+1) := Nat.find_spec (stop k c)
  exact (w.resolve_left p.ne') (e.down (by omega))

theorem cap_ok (k : ℕ) (c : ℤ) : Fits k c (cap (k,c)) := by
  cases e : cap (k,c) with
  | zero => simp [Fits]
  | succ n =>
    by_contra b
    exact Nat.find_min (stop k c) (show n<cap (k,c) by omega) (Or.inr b)

theorem two_trit (p : 0<k) : (2:ℤ) ∣ 3^k-1 := by
  obtain ⟨r,e⟩:=(show Odd ((3:ℤ)^k) from (show Odd (3:ℤ) by decide).pow)
  exact ⟨r,by omega⟩

theorem loses (p : 0<k) (z : c%2=0) :
    cap (lo (k,c)) + cap (hi (k,c)) + 1 ≤ 2*cap (k,c) := by
  let d:=cap (k,c)
  have dp : 0<d := cap_stop p (n:=0) (by
    rw [show 0+1=1 by rfl]
    exact ⟨by rw [pow_one];omega,by rw [pow_one]; exact two_trit p⟩)
  let a:=cap (k,c/2)
  let b:=cap (k,(3*c+1-3^k)/2)
  have v : ¬ Fits k c (d+1) := (Nat.find_spec (stop k c)).resolve_left p.ne'
  have aa:=cap_ok k (c/2)
  have bb:=cap_ok k ((3*c+1-3^k)/2)
  have j:=child_factors (k:=k) z d
  have t : a≤d := by
    by_contra! r
    have w:=aa.down (show d+1≤a from r)
    exact v ⟨j.1 (w.down (Nat.le_succ d)).1,w.2⟩
  have u : b≤d := by
    by_contra! r
    have w:=bb.down (show d+1≤b from r)
    have e : (2:ℤ)^(d+1) ∣ 3*c := by
      convert dvd_add (j.2 (w.down (Nat.le_succ d)).1) w.2 using 1
      ring
    have l : (2:ℤ)^(d+1) ∣ 3^k*c := by
      rw [show k=k-1+1 by omega,pow_succ (3:ℤ),mul_assoc]
      exact dvd_mul_of_dvd_right e _
    have g : (2:ℤ)^(d+1) ∣ c := by
      convert dvd_sub l (dvd_mul_of_dvd_right w.2 c) using 1
      ring
    exact v ⟨g,w.2⟩
  have m : ¬(a=d ∧ b=d) := by
    rintro ⟨x,y⟩
    have j₁:=j.1 (aa.down (show d≤a by omega)).1
    have j₂:=j.2 (bb.down (show d≤b by omega)).1
    refine v ⟨j₁,?_⟩
    convert dvd_sub (dvd_mul_of_dvd_right j₁ 3) j₂ using 1
    ring
  rw [lo,hi]
  simp only [z,ite_true]
  change a+b+1≤2*d
  omega

#print axioms cap_le
#print axioms cap_ok
#print axioms loses
end
end CollatzConjecture.PowerMenu
