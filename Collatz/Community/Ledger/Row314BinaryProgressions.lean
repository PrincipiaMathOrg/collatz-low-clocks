import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Community.Ledger.MonksWords

namespace CollatzConjecture.Row314BinaryProgressions
open Function

private theorem slope_odd (k a : ℕ) : Odd (shortcutSlope k a) := by
  induction k generalizing a with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [shortcutSlope]
    exact Odd.mul (by split <;> decide) (ih _)

/-- One binary lift at each stage solves an affine congruence with odd slope. -/
private theorem zero_phase (x v : ℕ) (odd : Odd v) (m : ℕ) :
    ∃ r c : ℕ, x+v*r=2^m*c := by
  induction m with
  | zero => exact ⟨0,x,by simp⟩
  | succ m ih =>
    obtain ⟨r,c,eq⟩ := ih
    by_cases even : c%2=0
    · refine ⟨r,c/2,?_⟩
      calc x+v*r = 2^m*c := eq
           _ = 2^m*(2*(c/2)) := congrArg (2^m*·) (by omega)
           _ = 2^(m+1)*(c/2) := by rw [pow_succ]; ring
    · refine ⟨r+2^m,(c+v)/2,?_⟩
      have even' : c+v=2*((c+v)/2) := by have := Nat.odd_iff.mp odd; omega
      calc x+v*(r+2^m) = (x+v*r)+v*2^m := by ring
           _ = 2^m*(c+v) := by rw [eq]; ring
           _ = 2^m*(2*((c+v)/2)) := congrArg (2^m*·) even'
           _ = 2^(m+1)*((c+v)/2) := by rw [pow_succ]; ring

private theorem halves (k l : ℕ) : shortcutStep^[k] (2^k*l)=l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (n : ℕ) : shortcutStep (2*n)=n := by
      simp [shortcutStep]
    rw [iterate_succ_apply,pow_succ,show 2^k*2*l=2*(2^k*l) by ring,step,ih]

/-- Every positive integral affine family has a nonempty binary residue on
    which a single genuine forward clock contracts by any specified factor. -/
theorem arm {A S : ℕ} (ap : 0<A) (sp : 0<S) (K : ℕ) :
    ∃ m r i : ℕ, ∀ t : ℕ, 0<t → t%2^m=r%2^m →
      0<shortcutStep^[i] (A+S*t) ∧ K*shortcutStep^[i] (A+S*t)<A+S*t := by
  obtain ⟨h,w,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd sp.ne'
  let u := shortcutStep^[h] A
  let v := shortcutSlope h A*w
  let m := Nat.log 2 (K*(u+v))+1
  have gain : K*(u+v)<2^m := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  obtain ⟨r,c,eq⟩ := zero_phase u v ((slope_odd h A).mul odd) m
  refine ⟨m,r,m+h,?_⟩
  intro t tp rem
  have phase : (u+v*t)%2^m=0 := calc
    _ = (u+v*r)%2^m := by
      rw [Nat.add_mod u (v*t),Nat.add_mod u (v*r),Nat.mul_mod v t,Nat.mul_mod v r,rem]
    _ = 0 := by rw [eq]; simp
  obtain ⟨l,div⟩ := Nat.dvd_of_mod_eq_zero phase
  have pre : shortcutStep^[h] (A+S*t)=u+v*t := by
    rw [fac,Nat.mul_assoc,shortcutIterate_add_pow]
    dsimp only [u,v]; ring
  have land : shortcutStep^[m+h] (A+S*t)=l := by rw [iterate_add_apply,pre,div,halves]
  refine ⟨Monks.shortcut_iterate_pos (Nat.add_pos_left ap _) _,?_⟩
  rw [land]
  have room : u+v*t≤(u+v)*t := by
    rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right u tp) _
  apply Nat.lt_of_mul_lt_mul_left (a:=2^m)
  calc 2^m*(K*l) = K*(u+v*t) := by rw [div]; ring
       _ ≤ K*((u+v)*t) := Nat.mul_le_mul_left _ room
       _ < 2^m*t := by rw [←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right gain tp
       _ ≤ 2^m*(A+S*t) := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ sp).trans (Nat.le_add_left ..))

theorem progression {A S : ℕ} (ap : 0<A) (sp : 0<S) (K : ℕ) :
    ∃ m r i : ℕ, 0<r ∧ ∀ z : ℕ,
      let b := A+S*(r+2^m*z)
      0<shortcutStep^[i] b ∧ K*shortcutStep^[i] b<b := by
  obtain ⟨m,r,i,step⟩ := arm ap sp K
  let p := 2^m
  refine ⟨m,r+p,i,Nat.add_pos_right _ (Nat.two_pow_pos m),?_⟩
  intro z
  apply step
  · have := Nat.two_pow_pos m; dsimp only [p]; omega
  · dsimp only [p]; rw [show r+2^m+2^m*z=r+2^m*(z+1) by ring,Nat.add_mul_mod_self_left]

/-- The second arm can be contracted inside the first arm's purchased
    progression, so the clocks may differ while the parameter is shared. -/
theorem pair {A S : ℕ} (ap : 0<A) (sp : 0<S) (K : ℕ) :
    ∃ m r i j : ℕ, 0<r ∧ ∀ z : ℕ,
      let b := A+S*(r+2^m*z)
      (0<shortcutStep^[i] b ∧ K*shortcutStep^[i] b<b) ∧
      (0<shortcutStep^[j] (9*b-1) ∧ K*shortcutStep^[j] (9*b-1)<b) := by
  obtain ⟨m,r,i,rp,low⟩ := progression ap sp K
  let U := 9*(A+S*r)-1
  let V := 9*S*2^m
  have up : 0<U := by dsimp only [U]; omega
  have vp : 0<V := by dsimp only [V]; positivity
  obtain ⟨n,s,j,_,high⟩ := progression up vp (9*K)
  refine ⟨m+n,r+2^m*s,i,j,Nat.add_pos_left rp _,?_⟩
  intro z
  let v := s+2^n*z
  let b := A+S*(r+2^m*v)
  have eq : r+2^m*s+2^(m+n)*z=r+2^m*v := by dsimp only [v]; rw [pow_add]; ring
  dsimp only
  rw [eq]
  have above : U+V*v=9*b-1 := by
    dsimp only [U,V,b]
    have apart : 0<9*(A+S*r) := by omega
    rw [show 9*(A+S*(r+2^m*v))=9*(A+S*r)+9*S*2^m*v by ring]; omega
  obtain ⟨jp,cut⟩ := high z
  change 0<shortcutStep^[j] (U+V*v) at jp
  change (9*K)*shortcutStep^[j] (U+V*v)<U+V*v at cut
  rw [above] at jp cut
  rw [Nat.mul_assoc] at cut
  exact ⟨low v,jp,by change K*shortcutStep^[j] (9*b-1)<b; omega⟩

#print axioms arm
#print axioms progression
#print axioms pair
end CollatzConjecture.Row314BinaryProgressions
