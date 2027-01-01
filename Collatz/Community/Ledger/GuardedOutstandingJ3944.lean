set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3944.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3944, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3944 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3944.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3944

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










/-- Cell 0 at j = 3944: u = 0 + 3944*2 = 7888, B = 4543570, arrivals 62/92. -/
theorem cell0_arrivals :
    iter 62 4543570 = 1 ∧ iter 92 40892129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4543570 ↔ P 40892129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 4543570 = iter 91 40892129 := by
  decide +kernel
/-- Cell 1 at j = 3944: u = 1 + 3944*4 = 15777, B = 9087634, arrivals 93/120. -/
theorem cell1_arrivals :
    iter 93 9087634 = 1 ∧ iter 120 81788705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9087634 ↔ P 81788705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9087634 ≠ iter k 81788705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3944: u = 7 + 3944*8 = 31559, B = 18178066, arrivals 83/94. -/
theorem cell2_arrivals :
    iter 83 18178066 = 1 ∧ iter 94 163602593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18178066 ↔ P 163602593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18178066 ≠ iter k 163602593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3944: u = 11 + 3944*16 = 63115, B = 36354322, arrivals 252/130. -/
theorem cell3_arrivals :
    iter 252 36354322 = 1 ∧ iter 130 327188897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36354322 ↔ P 327188897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 251, value 2. -/
theorem cell3_meet : iter 251 36354322 = iter 251 327188897 := by
  decide +kernel
/-- Cell 4 at j = 3944: u = 19 + 3944*32 = 126227, B = 72706834, arrivals 131/169. -/
theorem cell4_arrivals :
    iter 131 72706834 = 1 ∧ iter 169 654361505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72706834 ↔ P 654361505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 72706834 = iter 168 654361505 := by
  decide +kernel
/-- Cell 5 at j = 3944: u = 3 + 3944*64 = 252419, B = 145393426, arrivals 151/162. -/
theorem cell5_arrivals :
    iter 151 145393426 = 1 ∧ iter 162 1308540833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145393426 ↔ P 1308540833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145393426 ≠ iter k 1308540833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3944: u = 99 + 3944*128 = 504931, B = 290840338, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 290840338 = 1 ∧ iter 152 2617563041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290840338 ↔ P 2617563041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 20. -/
theorem cell6_meet : iter 146 290840338 = iter 146 2617563041 := by
  decide +kernel
/-- Cell 7 at j = 3944: u = 35 + 3944*256 = 1009699, B = 581586706, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 581586706 = 1 ∧ iter 134 5234280353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581586706 ↔ P 5234280353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58224341. -/
theorem cell7_meet : iter 16 581586706 = iter 16 5234280353 := by
  decide +kernel
/-- Cell 8 at j = 3944: u = 419 + 3944*512 = 2019747, B = 1163374354, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1163374354 = 1 ∧ iter 100 10470369185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163374354 ↔ P 10470369185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 87351599. -/
theorem cell8_meet : iter 18 1163374354 = iter 18 10470369185 := by
  decide +kernel
/-- Cell 9 at j = 3944: u = 675 + 3944*1024 = 4039331, B = 2326654738, arrivals 174/101. -/
theorem cell9_arrivals :
    iter 174 2326654738 = 1 ∧ iter 101 20939892641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2326654738 ↔ P 20939892641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2326654738 ≠ iter k 20939892641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3944: u = 163 + 3944*2048 = 8077475, B = 4652625682, arrivals 221/221. -/
theorem cell10_arrivals :
    iter 221 4652625682 = 1 ∧ iter 221 41873631137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4652625682 ↔ P 41873631137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 249545. -/
theorem cell10_meet : iter 76 4652625682 = iter 76 41873631137 := by
  decide +kernel
/-- Cell 11 at j = 3944: u = 1187 + 3944*4096 = 16155811, B = 9305747218, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 9305747218 = 1 ∧ iter 103 83751724961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9305747218 ↔ P 83751724961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 1541. -/
theorem cell11_meet : iter 78 9305747218 = iter 78 83751724961 := by
  decide +kernel
/-- Cell 12 at j = 3944: u = 7331 + 3944*8192 = 32316579, B = 18614349586, arrivals 139/177. -/
theorem cell12_arrivals :
    iter 139 18614349586 = 1 ∧ iter 177 167529146273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18614349586 ↔ P 167529146273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18614349586 = iter 176 167529146273 := by
  decide +kernel
/-- Cell 13 at j = 3944: u = 3235 + 3944*16384 = 64621731, B = 37222117138, arrivals 178/105. -/
theorem cell13_arrivals :
    iter 178 37222117138 = 1 ∧ iter 105 334999054241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37222117138 ↔ P 334999054241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37222117138 ≠ iter k 334999054241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3944: u = 11427 + 3944*32768 = 129248419, B = 74447089426, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 74447089426 = 1 ∧ iter 217 670023804833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74447089426 ↔ P 670023804833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 373076543. -/
theorem cell14_meet : iter 33 74447089426 = iter 33 670023804833 := by
  decide +kernel
/-- Cell 16 at j = 3944: u = 27811 + 3944*131072 = 516975779, B = 297778048786, arrivals 189/219. -/
theorem cell16_arrivals :
    iter 189 297778048786 = 1 ∧ iter 219 2680002439073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297778048786 ↔ P 2680002439073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 297778048786 = iter 218 2680002439073 := by
  decide +kernel
/-- Cell 17 at j = 3944: u = 224419 + 3944*262144 = 1034120355, B = 595653324562, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 595653324562 = 1 ∧ iter 163 5360879921057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595653324562 ↔ P 5360879921057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 67, value 2493119. -/
theorem cell17_meet : iter 67 595653324562 = iter 67 5360879921057 := by
  decide +kernel
/-- Cell 18 at j = 3944: u = 93347 + 3944*524288 = 2067885219, B = 1191101886226, arrivals 191/259. -/
theorem cell18_arrivals :
    iter 191 1191101886226 = 1 ∧ iter 259 10719916976033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191101886226 ↔ P 10719916976033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1191101886226 = iter 258 10719916976033 := by
  decide +kernel
/-- Cell 28 at j = 3944: u = 409824419 + 3944*452984832 = 1786982001827, B = 1029301633052434, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 1029301633052434 = 1 ∧ iter 264 9263714697471905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029301633052434 ↔ P 9263714697471905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 725363028335. -/
theorem cell28_meet : iter 39 1029301633052434 = iter 39 9263714697471905 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3944: [1, 2, 5, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9087634 ≠ iter k 81788705 ∧
    iter k 18178066 ≠ iter k 163602593 ∧
    iter k 145393426 ≠ iter k 1308540833 ∧
    iter k 2326654738 ≠ iter k 20939892641 ∧
    iter k 37222117138 ≠ iter k 334999054241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3944
