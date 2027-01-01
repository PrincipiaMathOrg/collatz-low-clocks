set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 98.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 98, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 98 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 98.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ98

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










/-- Cell 0 at j = 98: u = 0 + 98*2 = 196, B = 112978, arrivals 58/82. -/
theorem cell0_arrivals :
    iter 58 112978 = 1 ∧ iter 82 1016801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112978 ↔ P 1016801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 112978 = iter 81 1016801 := by
  decide +kernel
/-- Cell 1 at j = 98: u = 1 + 98*4 = 393, B = 226450, arrivals 72/102. -/
theorem cell1_arrivals :
    iter 72 226450 = 1 ∧ iter 102 2038049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226450 ↔ P 2038049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 226450 = iter 101 2038049 := by
  decide +kernel
/-- Cell 2 at j = 98: u = 7 + 98*8 = 791, B = 455698, arrivals 73/125. -/
theorem cell2_arrivals :
    iter 73 455698 = 1 ∧ iter 125 4101281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455698 ↔ P 4101281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 455698 = iter 124 4101281 := by
  decide +kernel
/-- Cell 3 at j = 98: u = 11 + 98*16 = 1579, B = 909586, arrivals 77/131. -/
theorem cell3_arrivals :
    iter 77 909586 = 1 ∧ iter 131 8186273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909586 ↔ P 8186273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 909586 = iter 130 8186273 := by
  decide +kernel
/-- Cell 4 at j = 98: u = 19 + 98*32 = 3155, B = 1817362, arrivals 94/151. -/
theorem cell4_arrivals :
    iter 94 1817362 = 1 ∧ iter 151 16356257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1817362 ↔ P 16356257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1817362 ≠ iter k 16356257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 98: u = 3 + 98*64 = 6275, B = 3614482, arrivals 95/63. -/
theorem cell5_arrivals :
    iter 95 3614482 = 1 ∧ iter 63 32530337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3614482 ↔ P 32530337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 2. -/
theorem cell5_meet : iter 94 3614482 = iter 94 32530337 := by
  decide +kernel
/-- Cell 6 at j = 98: u = 99 + 98*128 = 12643, B = 7282450, arrivals 153/80. -/
theorem cell6_arrivals :
    iter 153 7282450 = 1 ∧ iter 80 65542049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7282450 ↔ P 65542049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 7282450 ≠ iter k 65542049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 98: u = 35 + 98*256 = 25123, B = 14470930, arrivals 146/70. -/
theorem cell7_arrivals :
    iter 146 14470930 = 1 ∧ iter 70 130238369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14470930 ↔ P 130238369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 14470930 = iter 145 130238369 := by
  decide +kernel
/-- Cell 8 at j = 98: u = 419 + 98*512 = 50595, B = 29142802, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 29142802 = 1 ∧ iter 128 262285217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29142802 ↔ P 262285217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 692354. -/
theorem cell8_meet : iter 26 29142802 = iter 26 262285217 := by
  decide +kernel
/-- Cell 9 at j = 98: u = 675 + 98*1024 = 101027, B = 58191634, arrivals 156/118. -/
theorem cell9_arrivals :
    iter 156 58191634 = 1 ∧ iter 118 523724705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58191634 ↔ P 523724705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 58191634 = iter 155 523724705 := by
  decide +kernel
/-- Cell 10 at j = 98: u = 163 + 98*2048 = 200867, B = 115699474, arrivals 84/168. -/
theorem cell10_arrivals :
    iter 84 115699474 = 1 ∧ iter 168 1041295265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115699474 ↔ P 1041295265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 115699474 = iter 167 1041295265 := by
  decide +kernel
/-- Cell 11 at j = 98: u = 1187 + 98*4096 = 402595, B = 231894802, arrivals 158/196. -/
theorem cell11_arrivals :
    iter 158 231894802 = 1 ∧ iter 196 2087053217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231894802 ↔ P 2087053217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 231894802 = iter 195 2087053217 := by
  decide +kernel
/-- Cell 12 at j = 98: u = 7331 + 98*8192 = 810147, B = 466644754, arrivals 94/135. -/
theorem cell12_arrivals :
    iter 94 466644754 = 1 ∧ iter 135 4199802785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466644754 ↔ P 4199802785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 466644754 ≠ iter k 4199802785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 98: u = 3235 + 98*16384 = 1608867, B = 926707474, arrivals 160/141. -/
theorem cell13_arrivals :
    iter 160 926707474 = 1 ∧ iter 141 8340367265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926707474 ↔ P 8340367265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 926707474 ≠ iter k 8340367265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 98: u = 11427 + 98*32768 = 3222691, B = 1856270098, arrivals 161/169. -/
theorem cell14_arrivals :
    iter 161 1856270098 = 1 ∧ iter 169 16706430881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1856270098 ↔ P 16706430881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 1856270098 = iter 168 16706430881 := by
  decide +kernel
/-- Cell 16 at j = 98: u = 27811 + 98*131072 = 12872867, B = 7414771474, arrivals 163/106. -/
theorem cell16_arrivals :
    iter 163 7414771474 = 1 ∧ iter 106 66732943265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7414771474 ↔ P 66732943265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7414771474 ≠ iter k 66732943265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 98: u = 224419 + 98*262144 = 25914531, B = 14926769938, arrivals 91/229. -/
theorem cell17_arrivals :
    iter 91 14926769938 = 1 ∧ iter 229 134340929441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14926769938 ↔ P 134340929441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 14926769938 = iter 228 134340929441 := by
  decide +kernel
/-- Cell 18 at j = 98: u = 93347 + 98*524288 = 51473571, B = 29648776978, arrivals 146/249. -/
theorem cell18_arrivals :
    iter 146 29648776978 = 1 ∧ iter 249 266838992801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29648776978 ↔ P 266838992801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 29648776978 ≠ iter k 266838992801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 98: u = 409824419 + 98*452984832 = 44802337955, B = 25806146662162, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 25806146662162 = 1 ∧ iter 235 232255319959457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25806146662162 ↔ P 232255319959457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 109, value 256898. -/
theorem cell28_meet : iter 109 25806146662162 = iter 109 232255319959457 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 98: [4, 6, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1817362 ≠ iter k 16356257 ∧
    iter k 7282450 ≠ iter k 65542049 ∧
    iter k 466644754 ≠ iter k 4199802785 ∧
    iter k 926707474 ≠ iter k 8340367265 ∧
    iter k 7414771474 ≠ iter k 66732943265 ∧
    iter k 29648776978 ≠ iter k 266838992801 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ98
