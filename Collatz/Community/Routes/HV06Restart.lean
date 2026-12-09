import Mathlib

namespace HV06Restart

/-- Affine iteration along a finite list of shortcut parity bits. -/
def factor : Bool → ℚ
  | true => 3/2
  | false => 1/2

def slope : List Bool → ℚ
  | [] => 1
  | b :: w => factor b * slope w

def offset : List Bool → ℚ
  | [] => 0
  | b :: w => (if b then 1/2 else 0) * slope w + offset w

/-- All suffix slopes at a restart are at most one. -/
def record : List Bool → Prop
  | [] => True
  | b :: w => slope (b :: w) ≤ 1 ∧ record w

theorem slope_pos (w : List Bool) : 0 < slope w := by
  induction w with
  | nil => norm_num [slope]
  | cons b w ih =>
    rw [slope]
    apply mul_pos _ ih
    cases b <;> norm_num [factor]

theorem record_le (w : List Bool) (h : record w) : slope w ≤ 1 := by
  cases w with
  | nil => simp [slope]
  | cons b w => exact h.1

theorem restart_offset (w : List Bool) :
    record w → 0 ≤ offset w ∧ 2 * offset w ≤ (w.length : ℚ) := by
  induction w with
  | nil => simp [offset]
  | cons b w ih =>
    intro h
    obtain ⟨hl, hu⟩ := ih h.2
    have hp := slope_pos w
    have hr := record_le w h.2
    cases b <;> simp [offset, Nat.cast_add] <;> constructor <;> linarith

theorem restart_fiber (v w : List Bool) (x y : ℚ)
    (hv : record v) (hw : record w) (hs : slope v = slope w)
    (he : slope v * x + offset v = slope w * y + offset w) :
    2 * slope w * (x - y) ≤ (w.length : ℚ) := by
  rw [hs] at he
  have hl := (restart_offset v hv).1
  have hu := (restart_offset w hw).2
  nlinarith

end HV06Restart
