set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2573.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2573, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2573 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2573.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2573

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










/-- Cell 0 at j = 2573: u = 0 + 2573*2 = 5146, B = 2964178, arrivals 120/96. -/
theorem cell0_arrivals :
    iter 120 2964178 = 1 ∧ iter 96 26677601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2964178 ↔ P 26677601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 2964178 = iter 119 26677601 := by
  decide +kernel
/-- Cell 1 at j = 2573: u = 1 + 2573*4 = 10293, B = 5928850, arrivals 97/129. -/
theorem cell1_arrivals :
    iter 97 5928850 = 1 ∧ iter 129 53359649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5928850 ↔ P 53359649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 5928850 = iter 128 53359649 := by
  decide +kernel
/-- Cell 2 at j = 2573: u = 7 + 2573*8 = 20591, B = 11860498, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 11860498 = 1 ∧ iter 84 106744481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11860498 ↔ P 106744481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 11. -/
theorem cell2_meet : iter 74 11860498 = iter 74 106744481 := by
  decide +kernel
/-- Cell 3 at j = 2573: u = 11 + 2573*16 = 41179, B = 23719186, arrivals 123/85. -/
theorem cell3_arrivals :
    iter 123 23719186 = 1 ∧ iter 85 213472673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23719186 ↔ P 213472673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 23719186 = iter 122 213472673 := by
  decide +kernel
/-- Cell 4 at j = 2573: u = 19 + 2573*32 = 82355, B = 47436562, arrivals 67/100. -/
theorem cell4_arrivals :
    iter 67 47436562 = 1 ∧ iter 100 426929057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47436562 ↔ P 426929057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47436562 ≠ iter k 426929057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2573: u = 3 + 2573*64 = 164675, B = 94852882, arrivals 236/171. -/
theorem cell5_arrivals :
    iter 236 94852882 = 1 ∧ iter 171 853675937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94852882 ↔ P 853675937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94852882 ≠ iter k 853675937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2573: u = 99 + 2573*128 = 329443, B = 189759250, arrivals 210/164. -/
theorem cell6_arrivals :
    iter 210 189759250 = 1 ∧ iter 164 1707833249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189759250 ↔ P 1707833249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 189759250 = iter 209 1707833249 := by
  decide +kernel
/-- Cell 7 at j = 2573: u = 35 + 2573*256 = 658723, B = 379424530, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 379424530 = 1 ∧ iter 135 3414820769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379424530 ↔ P 3414820769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 97, value 1721. -/
theorem cell7_meet : iter 97 379424530 = iter 97 3414820769 := by
  decide +kernel
/-- Cell 8 at j = 2573: u = 419 + 2573*512 = 1317795, B = 759050002, arrivals 104/193. -/
theorem cell8_arrivals :
    iter 104 759050002 = 1 ∧ iter 193 6831450017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759050002 ↔ P 6831450017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 759050002 ≠ iter k 6831450017 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2573: u = 675 + 2573*1024 = 2635427, B = 1518006034, arrivals 72/167. -/
theorem cell9_arrivals :
    iter 72 1518006034 = 1 ∧ iter 167 13662054305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1518006034 ↔ P 13662054305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1518006034 ≠ iter k 13662054305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2573: u = 163 + 2573*2048 = 5269667, B = 3035328274, arrivals 195/214. -/
theorem cell10_arrivals :
    iter 195 3035328274 = 1 ∧ iter 214 27317954465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3035328274 ↔ P 27317954465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3035328274 ≠ iter k 27317954465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2573: u = 1187 + 2573*4096 = 10540195, B = 6071152402, arrivals 139/242. -/
theorem cell11_arrivals :
    iter 139 6071152402 = 1 ∧ iter 242 54640371617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6071152402 ↔ P 54640371617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6071152402 ≠ iter k 54640371617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2573: u = 7331 + 2573*8192 = 21085347, B = 12145159954, arrivals 94/197. -/
theorem cell12_arrivals :
    iter 94 12145159954 = 1 ∧ iter 197 109306439585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12145159954 ↔ P 109306439585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12145159954 ≠ iter k 109306439585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2573: u = 3235 + 2573*16384 = 42159267, B = 24283737874, arrivals 263/163. -/
theorem cell13_arrivals :
    iter 263 24283737874 = 1 ∧ iter 163 218553640865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24283737874 ↔ P 218553640865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 262, value 2. -/
theorem cell13_meet : iter 262 24283737874 = iter 262 218553640865 := by
  decide +kernel
/-- Cell 14 at j = 2573: u = 11427 + 2573*32768 = 84323491, B = 48570330898, arrivals 207/424. -/
theorem cell14_arrivals :
    iter 207 48570330898 = 1 ∧ iter 424 437132978081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48570330898 ↔ P 437132978081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48570330898 ≠ iter k 437132978081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2573: u = 27811 + 2573*131072 = 337276067, B = 194271014674, arrivals 166/209. -/
theorem cell16_arrivals :
    iter 166 194271014674 = 1 ∧ iter 209 1748439132065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194271014674 ↔ P 1748439132065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 194271014674 ≠ iter k 1748439132065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2573: u = 224419 + 2573*262144 = 674720931, B = 388639256338, arrivals 113/129. -/
theorem cell17_arrivals :
    iter 113 388639256338 = 1 ∧ iter 129 3497753307041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388639256338 ↔ P 3497753307041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 2. -/
theorem cell17_meet : iter 128 388639256338 = iter 128 3497753307041 := by
  decide +kernel
/-- Cell 18 at j = 2573: u = 93347 + 2573*524288 = 1349086371, B = 777073749778, arrivals 130/241. -/
theorem cell18_arrivals :
    iter 130 777073749778 = 1 ∧ iter 241 6993663748001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777073749778 ↔ P 6993663748001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 777073749778 ≠ iter k 6993663748001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2573: u = 409824419 + 2573*452984832 = 1165939797155, B = 671581323161362, arrivals 189/235. -/
theorem cell28_arrivals :
    iter 189 671581323161362 = 1 ∧ iter 235 6044231908452257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671581323161362 ↔ P 6044231908452257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 671581323161362 = iter 234 6044231908452257 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2573: [4, 5, 8, 9, 10, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 47436562 ≠ iter k 426929057 ∧
    iter k 94852882 ≠ iter k 853675937 ∧
    iter k 759050002 ≠ iter k 6831450017 ∧
    iter k 1518006034 ≠ iter k 13662054305 ∧
    iter k 3035328274 ≠ iter k 27317954465 ∧
    iter k 6071152402 ≠ iter k 54640371617 ∧
    iter k 12145159954 ≠ iter k 109306439585 ∧
    iter k 48570330898 ≠ iter k 437132978081 ∧
    iter k 194271014674 ≠ iter k 1748439132065 ∧
    iter k 777073749778 ≠ iter k 6993663748001 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2573
