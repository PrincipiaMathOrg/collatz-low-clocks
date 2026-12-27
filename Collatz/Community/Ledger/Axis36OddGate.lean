import Collatz.Ledger.MixedResiduesMore

/-! Gate 4 in b729_521. Under three sibling labels, the entire gate is
equivalent to one comparison of x and 3*x+2. This file handles arbitrary
odd runs and isolates a second, smaller comparison on the main remainder.
The original rank and its source catalogue supply the helper premises. -/
namespace CollatzConjecture.Axis36OddGate
open Function
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
variable {P : ℕ → Prop}

def Agree (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)
def Link (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (3*x+2)
def B (w : ℕ) := 223732944658+130459631616*w
def U (w : ℕ) := 24607790+14348907*w
def N (v : ℕ) := 666755975+1162261467*v

structure Helpers (P : ℕ → Prop) (w : ℕ) : Prop where
  three : Agree P (8848812754+5159780352*w)
  five : Agree P (6991654546+4076863488*w)
  six : Agree P (55933236370+32614907904*w)

private theorem affine (a m x s h : ℕ) (div : 2^h ∣ m)
    (hx : shortcutStep^[h] a = x) (hs : shortcutSlope h a * (m / 2^h) = s)
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (w : ℕ) :
    P (a+m*w) ↔ P (x+s*w) := by
  have follow (t n : ℕ) : P n ↔ P (shortcutStep^[t] n) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have e : shortcutStep^[h] (a+m*w) = x+s*w := by
    rw [show m*w = 2^h*(m/2^h*w) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' div],
        shortcutIterate_add_pow,hx,← Nat.mul_assoc,hs]
  exact (follow h _).trans (iff_of_eq (congrArg P e))

/-- These are equalities of labels, without any choice of comparison clock. -/
theorem arms (inv : ∀ z, P z ↔ P (shortcutStep z)) (w : ℕ) (h : Helpers P w) :
    (P (B w) ↔ P (U w)) ∧
    (P (9*B w-1) ↔ P (3*U w+2)) ∧
    (P (9*B w-1) ↔ P (9*U w+2)) ∧
    (P (9*B w-1) ↔ P (243*U w+20)) := by
  obtain ⟨a,b,c⟩ := h
  unfold B U
  unfold Agree at a b c
  rw [show 9*(8848812754+5159780352*w)-1=79639314785+46438023168*w by omega] at a
  have l3 := affine 8848812754 5159780352 24607790 14348907 18 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  have r3 := affine 79639314785 46438023168 17939078900 10460353203 18 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  rw [show 9*(223732944658+130459631616*w)-1=2013596501921+1174136684544*w by omega]
  have l4 := affine 223732944658 130459631616 17939078900 10460353203 29 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  have r4 := affine 2013596501921 1174136684544 221470112 129140163 29 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  rw [show 9*(6991654546+4076863488*w)-1=62924890913+36691771392*w by omega] at b
  have l5 := affine 6991654546 4076863488 221470112 129140163 24 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  have r5 := affine 62924890913 36691771392 5979692990 3486784401 24 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  rw [show 9*(55933236370+32614907904*w)-1=503399127329+293534171136*w by omega] at c
  have l6 := affine 55933236370 32614907904 73823372 43046721 27 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  have r6 := affine 503399127329 293534171136 5979692990 3486784401 27 (by decide)
    (by decide +kernel) (by decide +kernel) inv w
  rw [show 3*(24607790+14348907*w)+2=73823372+43046721*w by omega]
  rw [show 9*(24607790+14348907*w)+2=221470112+129140163*w by omega]
  rw [show 243*(24607790+14348907*w)+20=5979692990+3486784401*w by omega]
  have f := (r4.trans l5.symm).trans (b.trans r5)
  exact ⟨l4.trans (r3.symm.trans (a.symm.trans l3)),
    f.trans (r6.symm.trans (c.symm.trans l6)), r4, f⟩

theorem gate_iff (inv : ∀ z, P z ↔ P (shortcutStep z)) (w : ℕ) (h : Helpers P w) :
    Agree P (B w) ↔ Link P (U w) := by
  obtain ⟨a,b,_⟩ := arms inv w h
  exact iff_congr a b

private theorem halve (inv : ∀ z, P z ↔ P (shortcutStep z))
    {x y : ℕ} (e : x=2*y) : P x ↔ P y := by
  have eq : shortcutStep x = y := by simp only [shortcutStep,Nat.even_iff]; split <;> omega
  exact (inv x).trans (iff_of_eq (congrArg P eq))

private theorem odd (inv : ∀ z, P z ↔ P (shortcutStep z))
    {x y : ℕ} (a : x%2=1) (e : 3*x+1=2*y) : P x ↔ P y := by
  have eq : shortcutStep x = y := by simp only [shortcutStep,Nat.even_iff]; split <;> omega
  exact (inv x).trans (iff_of_eq (congrArg P eq))

theorem strip (inv : ∀ z, P z ↔ P (shortcutStep z)) (r q x y : ℕ)
    (start : x+1=2^r*q) (finish : y+1=3^r*q) : Link P x ↔ Link P y := by
  induction r generalizing q x with
  | zero =>
    simp only [pow_zero,one_mul] at start finish
    rw [show x=y by omega]
  | succ r ih =>
    rw [pow_succ, Nat.mul_assoc] at start finish
    let z := (3*x+1)/2
    have hx : x%2=1 := by
      have e : x+1=(2^r*q)*2 := by rw [start]; ring
      omega
    have ez : 3*x+1=2*z := by dsimp [z]; omega
    have m : z+1=2^r*(3*q) := by
      have e : 2*(2^r*(3*q))=3*(x+1) := by rw [start]; ring
      omega
    exact (iff_congr (odd inv hx ez)
      (odd inv (show (3*x+2)%2=1 by omega) (show 3*(3*x+2)+1=2*(3*z+2) by omega))).trans
        (ih (3*q) z m finish)

theorem paid (inv : ∀ z, P z ↔ P (shortcutStep z)) (t : ℕ) : Link P (4*t+2) := by
  exact (halve inv (show 4*t+2=2*(2*t+1) by omega)).trans
    ((odd inv (show (2*t+1)%2=1 by omega) (show 3*(2*t+1)+1=2*(3*t+2) by omega)).trans
    ((halve inv (show 6*t+4=2*(3*t+2) by omega)).symm.trans
    (halve inv (show 3*(4*t+2)+2=2*(6*t+4) by omega)).symm))

theorem after_iff (inv : ∀ z, P z ↔ P (shortcutStep z)) (t : ℕ) :
    Link P (4*t) ↔ (P t ↔ P (9*t+2)) :=
  iff_congr ((halve inv (show 4*t=2*(2*t) by omega)).trans (halve inv rfl))
    ((halve inv (show 3*(4*t)+2=2*(6*t+1) by omega)).trans
      (odd inv (by omega) (by omega)))

theorem gate_run (inv : ∀ z, P z ↔ P (shortcutStep z)) (w : ℕ) (h : Helpers P w)
    (r q t : ℕ) (start : U w+1=2^r*q) (exit : 3^r*q=4*t+3) :
    Agree P (B w) :=
  (gate_iff inv w h).mpr ((strip inv r q (U w) (4*t+2) start (by omega)).mpr (paid inv t))

theorem gate_after (inv : ∀ z, P z ↔ P (shortcutStep z)) (w : ℕ) (h : Helpers P w)
    (r q t : ℕ) (start : U w+1=2^r*q) (exit : 3^r*q=4*t+1) :
    Agree P (B w) ↔ (P t ↔ P (9*t+2)) :=
  (gate_iff inv w h).trans ((strip inv r q (U w) (4*t) start exit.symm).trans (after_iff inv t))

theorem gate35 (inv : ∀ z, P z ↔ P (shortcutStep z)) (v : ℕ)
    (h : Helpers P (35+64*v)) :
    Agree P (B (35+64*v)) ↔ (P (N v) ↔ P (9*N v+2)) := by
  apply gate_after inv _ h 4 (32926221+57395628*v)
  · unfold U; norm_num; omega
  · unfold N; norm_num; omega

#print axioms gate_run
#print axioms gate35
end CollatzConjecture.Axis36OddGate
