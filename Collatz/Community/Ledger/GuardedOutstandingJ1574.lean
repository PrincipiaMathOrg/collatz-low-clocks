set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1574.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1574, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1574 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1574.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1574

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










/-- Cell 0 at j = 1574: u = 0 + 1574*2 = 3148, B = 1813330, arrivals 75/75. -/
theorem cell0_arrivals :
    iter 75 1813330 = 1 ∧ iter 75 16319969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1813330 ↔ P 16319969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 153173. -/
theorem cell0_meet : iter 21 1813330 = iter 21 16319969 := by
  decide +kernel
/-- Cell 1 at j = 1574: u = 1 + 1574*4 = 6297, B = 3627154, arrivals 190/171. -/
theorem cell1_arrivals :
    iter 190 3627154 = 1 ∧ iter 171 32644385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3627154 ↔ P 32644385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3627154 ≠ iter k 32644385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1574: u = 7 + 1574*8 = 12599, B = 7257106, arrivals 88/218. -/
theorem cell2_arrivals :
    iter 88 7257106 = 1 ∧ iter 218 65313953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7257106 ↔ P 65313953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 217, value 2. -/
theorem cell2_meet : iter 217 7257106 = iter 217 65313953 := by
  decide +kernel
/-- Cell 3 at j = 1574: u = 11 + 1574*16 = 25195, B = 14512402, arrivals 81/135. -/
theorem cell3_arrivals :
    iter 81 14512402 = 1 ∧ iter 135 130611617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14512402 ↔ P 130611617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 2. -/
theorem cell3_meet : iter 134 14512402 = iter 134 130611617 := by
  decide +kernel
/-- Cell 4 at j = 1574: u = 19 + 1574*32 = 50387, B = 29022994, arrivals 155/136. -/
theorem cell4_arrivals :
    iter 155 29022994 = 1 ∧ iter 136 261206945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29022994 ↔ P 261206945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29022994 ≠ iter k 261206945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1574: u = 3 + 1574*64 = 100739, B = 58025746, arrivals 137/137. -/
theorem cell5_arrivals :
    iter 137 58025746 = 1 ∧ iter 137 522231713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58025746 ↔ P 522231713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 387713. -/
theorem cell5_meet : iter 31 58025746 = iter 31 522231713 := by
  decide +kernel
/-- Cell 6 at j = 1574: u = 99 + 1574*128 = 201571, B = 116104978, arrivals 138/176. -/
theorem cell6_arrivals :
    iter 138 116104978 = 1 ∧ iter 176 1044944801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116104978 ↔ P 1044944801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 116104978 = iter 175 1044944801 := by
  decide +kernel
/-- Cell 7 at j = 1574: u = 35 + 1574*256 = 402979, B = 232115986, arrivals 139/158. -/
theorem cell7_arrivals :
    iter 139 232115986 = 1 ∧ iter 158 2089043873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232115986 ↔ P 2089043873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 232115986 ≠ iter k 2089043873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1574: u = 419 + 1574*512 = 806307, B = 464432914, arrivals 140/70. -/
theorem cell8_arrivals :
    iter 140 464432914 = 1 ∧ iter 70 4179896225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464432914 ↔ P 4179896225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 2. -/
theorem cell8_meet : iter 139 464432914 = iter 139 4179896225 := by
  decide +kernel
/-- Cell 9 at j = 1574: u = 675 + 1574*1024 = 1612451, B = 928771858, arrivals 160/152. -/
theorem cell9_arrivals :
    iter 160 928771858 = 1 ∧ iter 152 8358946721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928771858 ↔ P 8358946721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 159, value 2. -/
theorem cell9_meet : iter 159 928771858 = iter 159 8358946721 := by
  decide +kernel
/-- Cell 10 at j = 1574: u = 163 + 1574*2048 = 3223715, B = 1856859922, arrivals 245/161. -/
theorem cell10_arrivals :
    iter 245 1856859922 = 1 ∧ iter 161 16711739297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1856859922 ↔ P 16711739297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 244, value 2. -/
theorem cell10_meet : iter 244 1856859922 = iter 244 16711739297 := by
  decide +kernel
/-- Cell 11 at j = 1574: u = 1187 + 1574*4096 = 6448291, B = 3714215698, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 3714215698 = 1 ∧ iter 170 33427941281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3714215698 ↔ P 33427941281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 55839125. -/
theorem cell11_meet : iter 33 3714215698 = iter 33 33427941281 := by
  decide +kernel
/-- Cell 12 at j = 1574: u = 7331 + 1574*8192 = 12901539, B = 7431286546, arrivals 144/144. -/
theorem cell12_arrivals :
    iter 144 7431286546 = 1 ∧ iter 144 66881578913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7431286546 ↔ P 66881578913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 43, value 2945774. -/
theorem cell12_meet : iter 43 7431286546 = iter 43 66881578913 := by
  decide +kernel
/-- Cell 13 at j = 1574: u = 3235 + 1574*16384 = 25791651, B = 14855991058, arrivals 164/145. -/
theorem cell13_arrivals :
    iter 164 14855991058 = 1 ∧ iter 145 133703919521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14855991058 ↔ P 133703919521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14855991058 ≠ iter k 133703919521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1574: u = 11427 + 1574*32768 = 51588259, B = 29714837266, arrivals 230/111. -/
theorem cell14_arrivals :
    iter 230 29714837266 = 1 ∧ iter 111 267433535393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29714837266 ↔ P 267433535393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29714837266 ≠ iter k 267433535393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1574: u = 27811 + 1574*131072 = 206335139, B = 118849040146, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 118849040146 = 1 ∧ iter 148 1069641361313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118849040146 ↔ P 1069641361313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 31407959. -/
theorem cell16_meet : iter 42 118849040146 = iter 42 1069641361313 := by
  decide +kernel
/-- Cell 17 at j = 1574: u = 224419 + 1574*262144 = 412839075, B = 237795307282, arrivals 149/114. -/
theorem cell17_arrivals :
    iter 149 237795307282 = 1 ∧ iter 114 2140157765537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237795307282 ↔ P 2140157765537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 237795307282 ≠ iter k 2140157765537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1574: u = 93347 + 1574*524288 = 825322659, B = 475385851666, arrivals 150/112. -/
theorem cell18_arrivals :
    iter 150 475385851666 = 1 ∧ iter 112 4278472664993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475385851666 ↔ P 4278472664993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 475385851666 = iter 149 4278472664993 := by
  decide +kernel
/-- Cell 28 at j = 1574: u = 409824419 + 1574*452984832 = 713407949987, B = 410922979192594, arrivals 239/258. -/
theorem cell28_arrivals :
    iter 239 410922979192594 = 1 ∧ iter 258 3698306812733345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410922979192594 ↔ P 3698306812733345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 410922979192594 ≠ iter k 3698306812733345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1574: [1, 4, 7, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3627154 ≠ iter k 32644385 ∧
    iter k 29022994 ≠ iter k 261206945 ∧
    iter k 232115986 ≠ iter k 2089043873 ∧
    iter k 14855991058 ≠ iter k 133703919521 ∧
    iter k 29714837266 ≠ iter k 267433535393 ∧
    iter k 237795307282 ≠ iter k 2140157765537 ∧
    iter k 410922979192594 ≠ iter k 3698306812733345 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1574
