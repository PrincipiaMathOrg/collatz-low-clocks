import Collatz.Community.Ledger.RayExitDoubleStep

/-! Original-price-free forward equalities for the exact negative h=2 branches.
The common values include their linear coefficients. See n-76d6280e1e. -/
namespace CollatzConjecture.RayGapDirect
open Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

abbrev b (v : ℕ) := 48158230212370+169075682574336*v
abbrev c (v : ℕ) := 31780771939+111577100832*v
abbrev addr (i : ℕ) := 560860505283524396025273+2^79*i
abbrev endpt (i : ℕ) :=
  188129997925403337229149459026896796+202755595904452569706561330872953769*i

theorem affine {A U C W n : ℕ} (hc : shortcutStep^[n] A = C)
    (hw : shortcutSlope n A * U = W) (i : ℕ) :
    shortcutStep^[n] (A+2^n*(U*i)) = C+W*i := by
  rw [shortcutIterate_add_pow,hc,←Nat.mul_assoc,hw]

theorem merge11 (i : ℕ) :
    shortcutStep^[84] (c (addr i)) = endpt i ∧
    shortcutStep^[84] (9*c (addr i)-1) = endpt i ∧
    shortcutStep^[112] (b (addr i)) = endpt i ∧
    shortcutStep^[112] (9*b (addr i)-1) = endpt i := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [show c (addr i)=c (addr 0)+2^84*(3486784401*i) by unfold c addr;omega]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [show 9*c (addr i)-1=9*c (addr 0)-1+2^84*(31381059609*i) by unfold c addr;omega]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [show b (addr i)=b (addr 0)+2^112*(19683*i) by unfold b addr;omega]
    exact affine (by decide +kernel) (by decide +kernel) i
  · rw [show 9*b (addr i)-1=9*b (addr 0)-1+2^112*(177147*i) by unfold b addr;omega]
    exact affine (by decide +kernel) (by decide +kernel) i


/-- In each block at least one label begins at 3 modulo 4. -/
def allBad : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y => ((x%4==3) || (y%4==3)) &&
      allBad n (shortcutStep^[2] x) (shortcutStep^[2] y)

theorem extend (n x y : ℕ) (h : allBad n x y=true) (u w : ℕ) :
    allBad n (x+2^(2*n)*u) (y+2^(2*n)*w)=true := by
  induction n generalizing x y u w with
  | zero => rfl
  | succ n ih =>
    rw [allBad,Bool.and_eq_true] at h ⊢
    rw [show 2*(n+1)=2+2*n by omega,pow_add,show (2:ℕ)^2=4 by decide]
    constructor
    · simpa only [Nat.mul_assoc,Nat.add_mul_mod_self_left] using h.1
    · rw [Nat.mul_assoc 4 _ u,Nat.mul_assoc 4 _ w,
        show (4:ℕ)=2^2 by decide,shortcutIterate_add_pow,shortcutIterate_add_pow,
        Nat.mul_left_comm (shortcutSlope 2 x),Nat.mul_left_comm (shortcutSlope 2 y)]
      exact ih _ _ h.2 _ _

theorem prefix_extend {n k x y : ℕ}
    (h : allBad n (shortcutStep^[k] x) (shortcutStep^[k] y)=true) (u w : ℕ) :
    allBad n (shortcutStep^[k] (x+2^(k+2*n)*u))
      (shortcutStep^[k] (y+2^(k+2*n)*w))=true := by
  rw [pow_add,Nat.mul_assoc (2^k),Nat.mul_assoc (2^k),shortcutIterate_add_pow,
    shortcutIterate_add_pow,Nat.mul_left_comm (shortcutSlope k x),
    Nat.mul_left_comm (shortcutSlope k y)]
  exact extend _ _ _ h _ _

theorem blocks11 (i : ℕ) :
    allBad 28 (shortcutStep^[28] (9*c (addr i)-1)) (shortcutStep^[28] (c (addr i)))=true := by
  rw [show 9*c (addr i)-1=9*c (addr 0)-1+2^(28+2*28)*(31381059609*i) by unfold c addr;omega,
    show c (addr i)=c (addr 0)+2^(28+2*28)*(3486784401*i) by unfold c addr;omega]
  exact prefix_extend (by decide +kernel) _ _

#print axioms blocks11

#print axioms merge11
end CollatzConjecture.RayGapDirect
