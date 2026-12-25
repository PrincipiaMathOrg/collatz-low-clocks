import Collatz.Ledger.OddMergerObstruction
namespace CollatzConjecture.OriginalInverseClockScale
open Function
private theorem numerical {A V E M b y : ℕ} (pos : 0<b) (mp : 0<M)
    (link : A*(9*b-1)≤V*y+E) (a : A≤M) (v : V≤M) (e : E≤M)
    (large : 2299*M≤b) (smaller : 1024*y<2187*b+250) : 9216*A≤2187*V :=by
  by_contra! costly
  have l:=Nat.mul_le_mul_right b (show 2187*V+1≤9216*A by omega)
  have r:=Nat.mul_le_mul_left V smaller.le
  have back:=congrArg (A* ·) (show 9*b-1+1=9*b by omega)
  nlinarith only [l,r,back,link,a,v,e,large,mp]

private theorem both {i j H : ℕ} (l : i≤H) (r : j≤H) : 2^i*3^j≤6^H :=by
  calc
    2^i*3^j ≤ 2^H*3^H := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) (Nat.pow_le_pow_right (by decide) r)
    _ = 6^H :=by rw [←mul_pow];rfl

/-- On this size scale a strict numerical improvement requires a no-larger reciprocal slope. -/
theorem necessary {H b y i j : ℕ} (large : 2299*6^H≤b)
    (yi : i≤H) (bj : j≤H) (join : shortcutStep^[i] y=shortcutStep^[j] (9*b-1))
    (smaller : 1024*y<2187*b+250) :
    9216*(2^i*shortcutSlope j (9*b-1))≤2187*(2^j*shortcutSlope i y) :=by
  let x:=9*b-1
  have lo:=Nat.mul_le_mul_left (2^i) (shortcutSlope_mul_le_shortcutIterate j x)
  have hi:=Nat.mul_le_mul_left (2^j) (shortcutIterate_add_one_bounds i y).2
  change shortcutStep^[i] y=shortcutStep^[j] x at join
  rw [join] at hi
  have link : (2^i*shortcutSlope j x)*x ≤ (2^j*shortcutSlope i y)*y+2^j*3^i :=by
    have mid : 2^i*(2^j*shortcutStep^[j] x)≤2^j*(2^i*(shortcutStep^[j] x+1)) :=by
      rw [Nat.mul_left_comm (2^i) (2^j)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    simpa only [Nat.mul_assoc,Nat.mul_add] using lo.trans (mid.trans hi)
  have mp : 0<(6:ℕ)^H :=by positivity
  exact numerical (by omega) mp link
    ((Nat.mul_le_mul_left _ (shortcutSlope_le_three_pow j x)).trans (both yi bj))
    ((Nat.mul_le_mul_left _ (shortcutSlope_le_three_pow i y)).trans (both bj yi))
    (both bj yi) large smaller
#print axioms necessary
end CollatzConjecture.OriginalInverseClockScale
