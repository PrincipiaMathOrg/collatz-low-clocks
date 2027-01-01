import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.BoundedOrbitDensity

/-!
# Entire parity tiles as affine certificates

A word is read from left to right, with true for an odd shortcut.
The endpoint equation implies every prescribed parity. A second
lemma parametrizes all positive lifts of the same certificate.
-/
namespace CollatzConjecture.CenteredTiles
open Function

set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

def coeff : List Bool → ℕ
  | [] => 1
  | true :: w => coeff w * 3
  | false :: w => coeff w

def offset : List Bool → ℕ
  | [] => 0
  | true :: w => coeff w + 2 * offset w
  | false :: w => 2 * offset w

def Applies (w : List Bool) (x z : ℕ) : Prop :=
  coeff w * x + offset w = 2 ^ w.length * z

def Follows : List Bool → ℕ → ℕ → Prop
  | [], x, z => x = z
  | r :: w, x, z => x % 2 = (if r then 1 else 0) ∧ Follows w (shortcutStep x) z

private theorem cop (w : List Bool) : Nat.Coprime 2 (coeff w) := by
  induction w with
  | nil => decide
  | cons a w ih =>
      cases a
      · exact ih
      · exact ih.mul_right (by decide : Nat.Coprime 2 3)

theorem parity (w : List Bool) (x z : ℕ) : Applies w x z ↔ Follows w x z := by
  induction w generalizing x with
  | nil => simp [Applies, coeff, offset, Follows]
  | cons a w ih =>
    cases a
    · rw [Follows, ← ih]
      simp only [Applies, coeff, offset, List.length_cons, pow_succ, Bool.false_eq_true,
        ite_false]
      constructor
      · intro h
        have e : 2 ∣ x := (cop w).dvd_of_dvd_mul_left ⟨2 ^ w.length * z - offset w, by
          rw [show 2 ^ w.length * 2 * z = 2 * (2 ^ w.length * z) by ring] at h
          omega⟩
        have hx := Nat.dvd_iff_mod_eq_zero.mp e
        refine ⟨hx, ?_⟩
        have step : x = 2 * shortcutStep x := by
          rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr hx)]
          omega
        rw [step] at h
        nlinarith only [h]
      · rintro ⟨hx, h⟩
        have step : x = 2 * shortcutStep x := by
          rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr hx)]
          omega
        rw [step]
        nlinarith only [h]
    · rw [Follows, ← ih]
      simp only [Applies, coeff, offset, List.length_cons, pow_succ, ite_true]
      constructor
      · intro h
        have e : 2 ∣ 3 * x + 1 := (cop w).dvd_of_dvd_mul_left
          ⟨2 ^ w.length * z - offset w, by
            rw [show 2 ^ w.length * 2 * z = 2 * (2 ^ w.length * z) by ring] at h
            rw [show coeff w * (3 * x + 1) = coeff w * 3 * x + coeff w by ring]
            omega⟩
        have hx : x % 2 = 1 := by omega
        refine ⟨hx, ?_⟩
        have step : 3 * x + 1 = 2 * shortcutStep x := by
          rw [shortcutStep, ite_eq_right (show ¬Even x by rw [Nat.even_iff]; omega)]
          omega
        nlinarith only [h, congrArg (fun t : ℕ => coeff w * t) step]
      · rintro ⟨hx,h⟩
        have step : 3 * x + 1 = 2 * shortcutStep x := by
          rw [shortcutStep, ite_eq_right (show ¬Even x by rw [Nat.even_iff]; omega)]
          omega
        nlinarith only [h, congrArg (fun t : ℕ => coeff w * t) step]

theorem realizes {w : List Bool} {x z : ℕ} (h : Applies w x z) :
    shortcutStep^[w.length] x = z := by
  have g := (parity w x z).mp h
  clear h
  induction w generalizing x with
  | nil => exact g
  | cons a w ih =>
    rw [List.length_cons, iterate_succ_apply]
    exact ih g.2

theorem parameter {a b d x z : ℕ} (x₀ z₀ : ℕ) (h₀ : a*x₀+b=d*z₀)
    (lt : x₀ < d) (hc : Nat.Coprime d a) (h : a*x+b=d*z) :
    ∃ t : ℕ, x=x₀+d*t ∧ z=z₀+a*t := by
  have le : x₀ ≤ x := by
    by_contra! bad
    have hd : d ∣ x₀-x :=
      hc.dvd_of_dvd_mul_left ⟨z₀-z, by rw [Nat.mul_sub, Nat.mul_sub]; omega⟩
    have := Nat.le_of_dvd (show 0 < x₀-x by omega) hd
    omega
  have hd : d ∣ x-x₀ :=
    hc.dvd_of_dvd_mul_left ⟨z-z₀, by rw [Nat.mul_sub, Nat.mul_sub]; omega⟩
  obtain ⟨t,ht⟩ := hd
  have hx : x=x₀+d*t := by omega
  refine ⟨t,hx,Nat.eq_of_mul_eq_mul_left (show 0<d by omega) ?_⟩
  rw [← h, hx, mul_add d z₀, ← h₀]
  ring

/-- Any infinite chain whose growing source has a smaller linked entrance
and forward transport along actual shortcuts produces a smaller unbounded
start. No agreement between the two orbits is required. -/
theorem transfer {α : Type} (size : α → ℕ) {R : α → α → Prop} {L : α → ℕ → Prop}
    {m : ℕ} {x : ℕ → α}
    (walk : ∀ i, R (x i) (x (i+1)))
    (grow : ∀ u v, R u v → size u < size v)
    (advance : ∀ u v y, R u v → L u y → ∃ z k, shortcutStep^[k] y = z ∧ L v z)
    (proper : ∀ B, ∃ M, ∀ u y, M ≤ size u → L u y → B < y)
    (entry : ∃ i a k y, 0 < a ∧ a < m ∧ shortcutStep^[k] a = y ∧ L (x i) y) :
    ∃ a, 0 < a ∧ a < m ∧ HasUnboundedOrbit a := by
  obtain ⟨i,a,k,y,ha,hm,hy,hl⟩ := entry
  have sync (t : ℕ) : ∃ n z, shortcutStep^[n] a = z ∧ L (x (i+t)) z := by
    induction t with
    | zero => exact ⟨k,y,hy,hl⟩
    | succ t ih =>
      obtain ⟨n,z,hz,hlz⟩ := ih
      obtain ⟨z',k',e,g⟩ := advance _ _ _ (walk (i+t)) hlz
      exact ⟨k'+n,z',by rw [iterate_add_apply,hz,e],g⟩
  have low (t : ℕ) : t ≤ size (x (i+t)) := by
    induction t with
    | zero => omega
    | succ t ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grow _ _ (walk (i+t))))
  refine ⟨a,ha,hm,?_⟩
  intro B
  obtain ⟨M,p⟩ := proper B
  obtain ⟨n,z,hz,hlz⟩ := sync M
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate n a
  exact ⟨j,by rw [hj,hz]; exact p _ _ (low M) hlz⟩

end CollatzConjecture.CenteredTiles

#print axioms CollatzConjecture.CenteredTiles.parity
#print axioms CollatzConjecture.CenteredTiles.realizes
#print axioms CollatzConjecture.CenteredTiles.parameter
#print axioms CollatzConjecture.CenteredTiles.transfer
