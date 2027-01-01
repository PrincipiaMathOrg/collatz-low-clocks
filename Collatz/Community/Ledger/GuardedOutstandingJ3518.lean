set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3518.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3518, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3518 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3518.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3518

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 3518: u = 0 + 3518*2 = 7036, B = 4052818, arrivals 92/130. -/
theorem cell0_arrivals :
    iter 92 4052818 = 1 ∧ iter 130 36475361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4052818 ↔ P 36475361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4052818 = iter 129 36475361 := by
  decide +kernel
/-- Cell 1 at j = 3518: u = 1 + 3518*4 = 14073, B = 8106130, arrivals 150/150. -/
theorem cell1_arrivals :
    iter 150 8106130 = 1 ∧ iter 150 72955169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8106130 ↔ P 72955169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 72218. -/
theorem cell1_meet : iter 29 8106130 = iter 29 72955169 := by
  decide +kernel
/-- Cell 2 at j = 3518: u = 7 + 3518*8 = 28151, B = 16215058, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 16215058 = 1 ∧ iter 151 145935521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16215058 ↔ P 145935521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 20. -/
theorem cell2_meet : iter 145 16215058 = iter 145 145935521 := by
  decide +kernel
/-- Cell 3 at j = 3518: u = 11 + 3518*16 = 56299, B = 32428306, arrivals 152/114. -/
theorem cell3_arrivals :
    iter 152 32428306 = 1 ∧ iter 114 291854753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32428306 ↔ P 291854753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 32428306 = iter 151 291854753 := by
  decide +kernel
/-- Cell 4 at j = 3518: u = 19 + 3518*32 = 112595, B = 64854802, arrivals 96/153. -/
theorem cell4_arrivals :
    iter 96 64854802 = 1 ∧ iter 153 583693217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64854802 ↔ P 583693217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64854802 ≠ iter k 583693217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3518: u = 3 + 3518*64 = 225155, B = 129689362, arrivals 173/173. -/
theorem cell5_arrivals :
    iter 173 129689362 = 1 ∧ iter 173 1167204257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129689362 ↔ P 1167204257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 329390. -/
theorem cell5_meet : iter 53 129689362 = iter 53 1167204257 := by
  decide +kernel
/-- Cell 6 at j = 3518: u = 99 + 3518*128 = 450403, B = 259432210, arrivals 117/136. -/
theorem cell6_arrivals :
    iter 117 259432210 = 1 ∧ iter 136 2334889889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259432210 ↔ P 2334889889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 259432210 ≠ iter k 2334889889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3518: u = 35 + 3518*256 = 900643, B = 518770450, arrivals 137/99. -/
theorem cell7_arrivals :
    iter 137 518770450 = 1 ∧ iter 99 4668934049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518770450 ↔ P 4668934049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 518770450 = iter 136 4668934049 := by
  decide +kernel
/-- Cell 8 at j = 3518: u = 419 + 3518*512 = 1801635, B = 1037741842, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1037741842 = 1 ∧ iter 119 9339676577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037741842 ↔ P 9339676577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 116877782. -/
theorem cell8_meet : iter 19 1037741842 = iter 19 9339676577 := by
  decide +kernel
/-- Cell 9 at j = 3518: u = 675 + 3518*1024 = 3603107, B = 2075389714, arrivals 139/169. -/
theorem cell9_arrivals :
    iter 139 2075389714 = 1 ∧ iter 169 18678507425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2075389714 ↔ P 18678507425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2075389714 = iter 168 18678507425 := by
  decide +kernel
/-- Cell 10 at j = 3518: u = 163 + 3518*2048 = 7205027, B = 4150095634, arrivals 102/105. -/
theorem cell10_arrivals :
    iter 102 4150095634 = 1 ∧ iter 105 37350860705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4150095634 ↔ P 37350860705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4150095634 ≠ iter k 37350860705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3518: u = 1187 + 3518*4096 = 14410915, B = 8300687122, arrivals 106/160. -/
theorem cell11_arrivals :
    iter 106 8300687122 = 1 ∧ iter 160 74706184097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8300687122 ↔ P 74706184097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8300687122 = iter 159 74706184097 := by
  decide +kernel
/-- Cell 12 at j = 3518: u = 7331 + 3518*8192 = 28826787, B = 16604229394, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 16604229394 = 1 ∧ iter 123 149438064545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16604229394 ↔ P 149438064545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 78, value 74216. -/
theorem cell12_meet : iter 78 16604229394 = iter 78 149438064545 := by
  decide +kernel
/-- Cell 13 at j = 3518: u = 3235 + 3518*16384 = 57642147, B = 33201876754, arrivals 143/200. -/
theorem cell13_arrivals :
    iter 143 33201876754 = 1 ∧ iter 200 298816890785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33201876754 ↔ P 298816890785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33201876754 ≠ iter k 298816890785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3518: u = 11427 + 3518*32768 = 115289251, B = 66406608658, arrivals 144/163. -/
theorem cell14_arrivals :
    iter 144 66406608658 = 1 ∧ iter 163 597659477921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66406608658 ↔ P 597659477921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66406608658 ≠ iter k 597659477921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3518: u = 27811 + 3518*131072 = 461139107, B = 265616125714, arrivals 184/160. -/
theorem cell16_arrivals :
    iter 184 265616125714 = 1 ∧ iter 160 2390545131425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265616125714 ↔ P 2390545131425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 265616125714 = iter 183 2390545131425 := by
  decide +kernel
/-- Cell 17 at j = 3518: u = 224419 + 3518*262144 = 922447011, B = 531329478418, arrivals 109/128. -/
theorem cell17_arrivals :
    iter 109 531329478418 = 1 ∧ iter 128 4781965305761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531329478418 ↔ P 4781965305761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 531329478418 ≠ iter k 4781965305761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3518: u = 93347 + 3518*524288 = 1844538531, B = 1062454193938, arrivals 194/216. -/
theorem cell18_arrivals :
    iter 194 1062454193938 = 1 ∧ iter 216 9562087745441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062454193938 ↔ P 9562087745441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 1062454193938 = iter 215 9562087745441 := by
  decide +kernel
/-- Cell 28 at j = 3518: u = 409824419 + 3518*452984832 = 1594010463395, B = 918150026915602, arrivals 134/167. -/
theorem cell28_arrivals :
    iter 134 918150026915602 = 1 ∧ iter 167 8263350242240417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918150026915602 ↔ P 8263350242240417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 918150026915602 ≠ iter k 8263350242240417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3518: [4, 6, 10, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 64854802 ≠ iter k 583693217 ∧
    iter k 259432210 ≠ iter k 2334889889 ∧
    iter k 4150095634 ≠ iter k 37350860705 ∧
    iter k 33201876754 ≠ iter k 298816890785 ∧
    iter k 66406608658 ≠ iter k 597659477921 ∧
    iter k 531329478418 ≠ iter k 4781965305761 ∧
    iter k 918150026915602 ≠ iter k 8263350242240417 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3518
