set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3147.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3147, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3147 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3147.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3147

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










/-- Cell 0 at j = 3147: u = 0 + 3147*2 = 6294, B = 3625426, arrivals 79/217. -/
theorem cell0_arrivals :
    iter 79 3625426 = 1 ∧ iter 217 32628833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3625426 ↔ P 32628833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 216, value 2. -/
theorem cell0_meet : iter 216 3625426 = iter 216 32628833 := by
  decide +kernel
/-- Cell 1 at j = 3147: u = 1 + 3147*4 = 12589, B = 7251346, arrivals 77/80. -/
theorem cell1_arrivals :
    iter 77 7251346 = 1 ∧ iter 80 65262113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7251346 ↔ P 65262113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7251346 ≠ iter k 65262113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3147: u = 7 + 3147*8 = 25183, B = 14505490, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 14505490 = 1 ∧ iter 97 130549409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14505490 ↔ P 130549409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 2326124. -/
theorem cell2_meet : iter 28 14505490 = iter 28 130549409 := by
  decide +kernel
/-- Cell 3 at j = 3147: u = 11 + 3147*16 = 50363, B = 29009170, arrivals 174/98. -/
theorem cell3_arrivals :
    iter 174 29009170 = 1 ∧ iter 98 261082529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29009170 ↔ P 261082529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 29009170 = iter 173 261082529 := by
  decide +kernel
/-- Cell 4 at j = 3147: u = 19 + 3147*32 = 100723, B = 58016530, arrivals 137/148. -/
theorem cell4_arrivals :
    iter 137 58016530 = 1 ∧ iter 148 522148769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58016530 ↔ P 522148769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58016530 ≠ iter k 522148769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3147: u = 3 + 3147*64 = 201411, B = 116012818, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 116012818 = 1 ∧ iter 165 1044115361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116012818 ↔ P 1044115361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 344. -/
theorem cell5_meet : iter 142 116012818 = iter 142 1044115361 := by
  decide +kernel
/-- Cell 6 at j = 3147: u = 99 + 3147*128 = 402915, B = 232079122, arrivals 196/104. -/
theorem cell6_arrivals :
    iter 196 232079122 = 1 ∧ iter 104 2088712097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232079122 ↔ P 2088712097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 232079122 = iter 195 2088712097 := by
  decide +kernel
/-- Cell 7 at j = 3147: u = 35 + 3147*256 = 805667, B = 464064274, arrivals 140/167. -/
theorem cell7_arrivals :
    iter 140 464064274 = 1 ∧ iter 167 4176578465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464064274 ↔ P 4176578465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 464064274 ≠ iter k 4176578465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3147: u = 419 + 3147*512 = 1611683, B = 928329490, arrivals 141/160. -/
theorem cell8_arrivals :
    iter 141 928329490 = 1 ∧ iter 160 8354965409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928329490 ↔ P 8354965409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 928329490 ≠ iter k 8354965409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3147: u = 675 + 3147*1024 = 3223203, B = 1856565010, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1856565010 = 1 ∧ iter 104 16709085089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1856565010 ↔ P 16709085089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 27911405. -/
theorem cell9_meet : iter 33 1856565010 = iter 33 16709085089 := by
  decide +kernel
/-- Cell 10 at j = 3147: u = 163 + 3147*2048 = 6445219, B = 3712446226, arrivals 173/246. -/
theorem cell10_arrivals :
    iter 173 3712446226 = 1 ∧ iter 246 33412016033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3712446226 ↔ P 33412016033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3712446226 ≠ iter k 33412016033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3147: u = 1187 + 3147*4096 = 12891299, B = 7425388306, arrivals 209/171. -/
theorem cell11_arrivals :
    iter 209 7425388306 = 1 ∧ iter 171 66828494753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7425388306 ↔ P 66828494753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7425388306 = iter 208 66828494753 := by
  decide +kernel
/-- Cell 12 at j = 3147: u = 7331 + 3147*8192 = 25787555, B = 14853631762, arrivals 202/110. -/
theorem cell12_arrivals :
    iter 202 14853631762 = 1 ∧ iter 110 133682685857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14853631762 ↔ P 133682685857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14853631762 = iter 201 133682685857 := by
  decide +kernel
/-- Cell 13 at j = 3147: u = 3235 + 3147*16384 = 51563683, B = 29700681490, arrivals 211/111. -/
theorem cell13_arrivals :
    iter 211 29700681490 = 1 ∧ iter 111 267306133409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29700681490 ↔ P 267306133409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 29700681490 = iter 210 267306133409 := by
  decide +kernel
/-- Cell 14 at j = 3147: u = 11427 + 3147*32768 = 103132323, B = 59404218130, arrivals 109/147. -/
theorem cell14_arrivals :
    iter 109 59404218130 = 1 ∧ iter 147 534637963169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59404218130 ↔ P 534637963169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 59404218130 = iter 146 534637963169 := by
  decide +kernel
/-- Cell 16 at j = 3147: u = 27811 + 3147*131072 = 412511395, B = 237606563602, arrivals 214/103. -/
theorem cell16_arrivals :
    iter 214 237606563602 = 1 ∧ iter 103 2138459072417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237606563602 ↔ P 2138459072417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 237606563602 ≠ iter k 2138459072417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3147: u = 224419 + 3147*262144 = 825191587, B = 475310354194, arrivals 169/234. -/
theorem cell17_arrivals :
    iter 169 475310354194 = 1 ∧ iter 234 4277793187745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475310354194 ↔ P 4277793187745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 475310354194 ≠ iter k 4277793187745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3147: u = 93347 + 3147*524288 = 1650027683, B = 950415945490, arrivals 116/300. -/
theorem cell18_arrivals :
    iter 116 950415945490 = 1 ∧ iter 300 8553743509409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950415945490 ↔ P 8553743509409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 299, value 2. -/
theorem cell18_meet : iter 299 950415945490 = iter 299 8553743509409 := by
  decide +kernel
/-- Cell 28 at j = 3147: u = 409824419 + 3147*452984832 = 1425953090723, B = 821348980256530, arrivals 235/305. -/
theorem cell28_arrivals :
    iter 235 821348980256530 = 1 ∧ iter 305 7392140822308769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821348980256530 ↔ P 7392140822308769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 821348980256530 = iter 304 7392140822308769 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3147: [1, 4, 7, 8, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7251346 ≠ iter k 65262113 ∧
    iter k 58016530 ≠ iter k 522148769 ∧
    iter k 464064274 ≠ iter k 4176578465 ∧
    iter k 928329490 ≠ iter k 8354965409 ∧
    iter k 3712446226 ≠ iter k 33412016033 ∧
    iter k 237606563602 ≠ iter k 2138459072417 ∧
    iter k 475310354194 ≠ iter k 4277793187745 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3147
