import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314B02WholeParentClocks

open Function

private theorem step_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

private theorem shift (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) =
      shortcutStep^[k] r + shortcutSlope k r * t := by
  induction k generalizing r t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ,
      show r + 2 ^ k * 2 * t = r + 2 * (2 ^ k * t) by ring,
      step_double]
    rw [show (if Even r then 1 else 3) * (2 ^ k * t) =
      2 ^ k * ((if Even r then 1 else 3) * t) by ring]
    rw [ih, shortcutSlope, iterate_succ_apply]
    ring

structure Cell where
  first : Nat
  stride : Nat
  clock : Nat

def rows : List Cell := [
  ⟨3091409, 536870912, 34⟩,
  ⟨7424977, 67108864, 30⟩,
  ⟨37170129, 268435456, 28⟩,
  ⟨40479697, 134217728, 31⟩,
  ⟨118762449, 134217728, 31⟩,
  ⟨250784721, 1073741824, 34⟩,
  ⟨369961937, 536870912, 33⟩,
  ⟨382381009, 274877906944, 40⟩,
  ⟨785886161, 2147483648, 29⟩,
  ⟨1004776401, 8589934592, 32⟩,
  ⟨1087876049, 17179869184, 29⟩,
  ⟨1600072657, 2147483648, 36⟩,
  ⟨1661217745, 2147483648, 36⟩,
  ⟨1922010065, 2147483648, 31⟩,
  ⟨3965168593, 274877906944, 29⟩,
  ⟨4002843601, 8589934592, 33⟩,
  ⟨4090080209, 4294967296, 32⟩,
  ⟨4252142545, 4294967296, 29⟩,
  ⟨5085440977, 8589934592, 36⟩,
  ⟨6323383249, 17179869184, 29⟩,
  ⟨6517926865, 17179869184, 32⟩,
  ⟨10159770577, 68719476736, 29⟩,
  ⟨14079986641, 17179869184, 39⟩,
  ⟨14413573073, 68719476736, 34⟩,
  ⟨14897105873, 17179869184, 39⟩,
  ⟨14927211473, 17179869184, 38⟩,
  ⟨15681571793, 34359738368, 30⟩,
  ⟨16229313489, 68719476736, 29⟩,
  ⟨22623529937, 34359738368, 32⟩,
  ⟨27700505553, 68719476736, 31⟩,
  ⟨43357318097, 68719476736, 35⟩,
  ⟨46808673233, 68719476736, 29⟩,
  ⟨53044431825, 137438953472, 30⟩,
  ⟨55225854929, 137438953472, 30⟩,
  ⟨56555416529, 68719476736, 28⟩,
  ⟨57302002641, 68719476736, 28⟩,
  ⟨64087337937, 68719476736, 29⟩,
  ⟨67575065553, 68719476736, 32⟩,
  ⟨81182624721, 137438953472, 36⟩,
  ⟨95994104785, 274877906944, 30⟩,
  ⟨102967520209, 274877906944, 29⟩,
  ⟨112508701649, 137438953472, 32⟩,
  ⟨115115805649, 137438953472, 33⟩,
  ⟨118534998993, 137438953472, 36⟩,
  ⟨134066678737, 137438953472, 31⟩,
  ⟨140644568017, 274877906944, 29⟩,
  ⟨165176921041, 549755813888, 30⟩,
  ⟨187510008785, 274877906944, 32⟩,
  ⟨213502430161, 274877906944, 39⟩,
  ⟨222967073745, 549755813888, 29⟩,
  ⟨224064736209, 549755813888, 35⟩,
  ⟨236743011281, 549755813888, 33⟩,
  ⟨237291817937, 274877906944, 30⟩,
  ⟨258043136977, 274877906944, 29⟩,
  ⟨281527356369, 549755813888, 32⟩,
  ⟨357232135121, 549755813888, 30⟩,
  ⟨360818617297, 549755813888, 28⟩,
  ⟨378682903505, 549755813888, 28⟩,
  ⟨101705125, 8589934592, 33⟩,
  ⟨144344485, 17179869184, 32⟩,
  ⟨2134295973, 2147483648, 35⟩,
  ⟨3262973349, 8589934592, 36⟩,
  ⟨5931238821, 8589934592, 34⟩,
  ⟨7827924389, 8589934592, 33⟩,
  ⟨11629012389, 17179869184, 35⟩,
  ⟨13171885477, 17179869184, 37⟩,
  ⟨14052402597, 17179869184, 35⟩,
  ⟨27558913445, 68719476736, 36⟩,
  ⟨33243497893, 34359738368, 38⟩,
  ⟨47839028645, 68719476736, 34⟩,
  ⟨48032171429, 68719476736, 31⟩,
  ⟨52338263461, 68719476736, 34⟩,
  ⟨54071985573, 137438953472, 36⟩,
  ⟨60690126245, 68719476736, 35⟩,
  ⟨121713903013, 274877906944, 36⟩,
  ⟨214307612069, 274877906944, 34⟩
]

private def evalWord : Nat → Nat → Nat → Nat × Nat
  | 0, x, s => (x,s)
  | h+1, x, s =>
    if x % 2 = 0 then evalWord h (x/2) s
    else evalWord h ((3*x+1)/2) (3*s)

private theorem eval_ok (h x s : Nat) :
    evalWord h x s = (shortcutStep^[h] x, shortcutSlope h x * s) := by
  induction h generalizing x s with
  | zero => simp [evalWord,shortcutSlope]
  | succ h ih =>
    by_cases hx : Even x
    · simp [evalWord,shortcutSlope,shortcutStep,iterate_succ_apply,hx,Nat.even_iff.mp hx,ih]
    · have odd : x % 2 ≠ 0 := fun he => hx (Nat.even_iff.mpr he)
      simp [evalWord,shortcutSlope,shortcutStep,iterate_succ_apply,hx,odd,ih]
      ring

private def valid (r : Cell) : Bool :=
  let b := 82 + 576*r.first
  let d := 576*r.stride
  (d == 2^r.clock * (d / 2^r.clock)) &&
    (evalWord r.clock b 1 == evalWord r.clock (9*b-1) 9)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem data_ok : rows.all valid = true := by decide

theorem listed_count : rows.length = 76 := rfl

theorem meeting (r : Cell) (hr : r ∈ rows) (v : Nat) :
    let B := 82+576*(r.first+r.stride*v)
    shortcutStep^[r.clock] B = shortcutStep^[r.clock] (9*B-1) := by
  have hv := List.all_eq_true.mp data_ok r hr
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨hd,ev⟩ := hv
  simp only [eval_ok,Nat.mul_one,Prod.mk.injEq] at ev
  obtain ⟨he,hs⟩ := ev
  let b := 82+576*r.first
  let d := 576*r.stride
  let u := d / 2^r.clock
  have hd' : d=2^r.clock*u := hd
  have ha : 82+576*(r.first+r.stride*v) = b+2^r.clock*(u*v) := by
    rw [← Nat.mul_assoc, ← hd']
    dsimp [b,d]
    ring
  have hb : 9*(82+576*(r.first+r.stride*v))-1 = (9*b-1)+2^r.clock*(9*u*v) := by
    rw [ha]
    have pos : 0 < b := by dsimp [b]; omega
    have rearrange : 9*(b+2^r.clock*(u*v)) = 9*b+2^r.clock*(9*u*v) := by ring
    rw [rearrange]
    omega
  dsimp only
  rw [hb,ha,shift,shift]
  change shortcutStep^[r.clock] b + shortcutSlope r.clock b * (u*v) =
         shortcutStep^[r.clock] (9*b-1) + shortcutSlope r.clock (9*b-1) * (9*u*v)
  change shortcutStep^[r.clock] b = shortcutStep^[r.clock] (9*b-1) at he
  change shortcutSlope r.clock b = shortcutSlope r.clock (9*b-1) * 9 at hs
  rw [he, hs]
  ring

private theorem inv_iter {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h n : Nat) : P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))

theorem comparison {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r : Cell) (hr : r ∈ rows) (v : Nat) :
    let B := 82+576*(r.first+r.stride*v)
    P B ↔ P (9*B-1) := by
  let B := 82+576*(r.first+r.stride*v)
  change P B ↔ P (9*B-1)
  have h : shortcutStep^[r.clock] B = shortcutStep^[r.clock] (9*B-1) := meeting r hr v
  calc
    P B ↔ P (shortcutStep^[r.clock] B) := inv_iter inv r.clock B
    _ ↔ P (shortcutStep^[r.clock] (9*B-1)) := by rw [h]
    _ ↔ P (9*B-1) := (inv_iter inv r.clock (9*B-1)).symm

end CollatzConjecture.Row314B02WholeParentClocks
