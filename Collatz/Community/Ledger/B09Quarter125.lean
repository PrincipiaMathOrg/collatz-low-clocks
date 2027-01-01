import Collatz.Community.Ledger.B09QuarterRank

/-! Original M9 on the five progressions covering t = 125 mod 243.
The exits use the earlier 2048 interval derived from Paid. -/
namespace CollatzConjecture.B09Quarter125
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank B09PaidQuarter
open B09NestedFork (Op Knows)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))

private theorem bottomPaid {B : ℕ} (e : Below P B) : Paid P B := by
  intro x pos bot lt
  have h : B09M9Descent.free x 576=true := by
    simp only [B09M9Descent.free,decide_eq_true_eq]
    rcases bot with b|b|b
    · exact Or.inl ⟨by decide,Or.inr (Or.inr b)⟩
    · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inr (Or.inr b))⟩)
    · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inl b)⟩)
  have r : rank x=x := by simpa using B09M9Descent.low 0 h
  have hb : B ≤ rank B := by unfold rank; split <;> omega
  exact e x pos (by unfold Bottom at bot; omega) (by omega)

include inv

private theorem leaf (a p v z w : ℕ) (ops : List Op)
    (e : Below P (H (a+p*v)))
    (path : B09M9Descent.walk (J a) (512*p) []
      (27*S a-1,27*3^13*p) ops = some (z,w))
    (pos : 0<z) (lo : 2048*z<H a) (slope : 2048*w≤150994944*p) :
    Q P (H (a+p*v)) := by
  have paid := bottomPaid e
  apply (B09PaidQuarter.reduce inv paid).2.2.2.2.mpr
  have ih : Below P (b9 (J a+512*p*v)) := by
    rw [show J a+512*p*v=J (a+p*v) by unfold J; ring]
    exact e
  have h := B09M9Descent.soundWalk inv (Γ:=[]) ih (by simp [Knows]) path
  change P (27*S a-1+27*3^13*p*v) ↔ P (z+w*v) at h
  rw [show 27*S (a+p*v)-1=27*S a-1+27*3^13*p*v by
    rw [show 27*S (a+p*v)=27*S a+27*3^13*p*v by unfold S; ring]
    have posA : 0 < S a := by unfold S; positivity
    omega]
  refine h.trans (B09BottomDescent.interval inv paid (by positivity) ?_)
  rw [show H (a+p*v)=H a+150994944*p*v by unfold H J b9; ring]
  rw [mul_add,←mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right v slope)

private theorem path125 (v : ℕ) (e : Below P (H (125+729*v))) :
    Q P (H (125+729*v)) :=
  leaf inv 125 729 v 7426316 43046721
    [.row 13337227774 33 2,
     .row 6329973340 24 7] e
    (by decide +kernel) (by decide) (by decide) (by decide)

private theorem path611 (v : ℕ) (e : Below P (H (611+729*v))) :
    Q P (H (611+729*v)) :=
  leaf inv 611 729 v 36124130 43046721
    [.row 32438417662 32 2,
     .row 30791154268 24 7] e
    (by decide +kernel) (by decide) (by decide) (by decide)

private theorem path368 (v : ℕ) (e : Below P (H (368+2187*v))) :
    Q P (H (368+2187*v)) :=
  leaf inv 368 2187 v 21775223 129140163
    [.row 52142708728 35 2,
     .row 18560563804 24 8] e
    (by decide +kernel) (by decide) (by decide) (by decide)

private theorem path1097 (v : ℕ) (e : Below P (H (1097+2187*v))) :
    Q P (H (1097+2187*v)) :=
  leaf inv 1097 2187 v 7202438 14348907
    [.row 77610961918 34 2,
     .row 155221923835 35 2,
     .row 78669828820 15 14,
     .row 124317754552 22 10] e
    (by decide +kernel) (by decide) (by decide) (by decide)

private theorem path1826 (v : ℕ) (e : Below P (H (1826+2187*v))) :
    Q P (H (1826+2187*v)) :=
  leaf inv 1826 2187 v 107868665 129140163
    [.row 64575284734 33 2,
     .row 91944106588 24 8] e
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem close125 (v : ℕ) (e : Below P (H (125+243*v))) :
    Q P (H (125+243*v)) := by
  have cases125 : 125+243*v=125+729*(v/3) ∨
      125+243*v=611+729*(v/3) ∨ 125+243*v=368+2187*(v/9) ∨
      125+243*v=1097+2187*(v/9) ∨ 125+243*v=1826+2187*(v/9) := by omega
  rcases cases125 with h|h|h|h|h
  · rw [h] at e ⊢
    exact path125 inv _ e
  · rw [h] at e ⊢
    exact path611 inv _ e
  · rw [h] at e ⊢
    exact path368 inv _ e
  · rw [h] at e ⊢
    exact path1097 inv _ e
  · rw [h] at e ⊢
    exact path1826 inv _ e

end CollatzConjecture.B09Quarter125
