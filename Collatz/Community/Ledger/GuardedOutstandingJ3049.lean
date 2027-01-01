set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3049.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3049, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3049 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3049.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3049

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










/-- Cell 0 at j = 3049: u = 0 + 3049*2 = 6098, B = 3512530, arrivals 87/125. -/
theorem cell0_arrivals :
    iter 87 3512530 = 1 ∧ iter 125 31612769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3512530 ↔ P 31612769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3512530 = iter 124 31612769 := by
  decide +kernel
/-- Cell 1 at j = 3049: u = 1 + 3049*4 = 12197, B = 7025554, arrivals 88/53. -/
theorem cell1_arrivals :
    iter 88 7025554 = 1 ∧ iter 53 63229985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7025554 ↔ P 63229985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7025554 ≠ iter k 63229985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3049: u = 7 + 3049*8 = 24399, B = 14053906, arrivals 89/200. -/
theorem cell2_arrivals :
    iter 89 14053906 = 1 ∧ iter 200 126485153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14053906 ↔ P 126485153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14053906 ≠ iter k 126485153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3049: u = 11 + 3049*16 = 48795, B = 28106002, arrivals 128/136. -/
theorem cell3_arrivals :
    iter 128 28106002 = 1 ∧ iter 136 252954017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28106002 ↔ P 252954017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 28106002 = iter 135 252954017 := by
  decide +kernel
/-- Cell 4 at j = 3049: u = 19 + 3049*32 = 97587, B = 56210194, arrivals 240/105. -/
theorem cell4_arrivals :
    iter 240 56210194 = 1 ∧ iter 105 505891745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56210194 ↔ P 505891745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56210194 ≠ iter k 505891745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3049: u = 3 + 3049*64 = 195139, B = 112400146, arrivals 195/160. -/
theorem cell5_arrivals :
    iter 195 112400146 = 1 ∧ iter 160 1011601313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112400146 ↔ P 1011601313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112400146 ≠ iter k 1011601313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3049: u = 99 + 3049*128 = 390371, B = 224853778, arrivals 242/242. -/
theorem cell6_arrivals :
    iter 242 224853778 = 1 ∧ iter 242 2023684001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224853778 ↔ P 2023684001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 85470572. -/
theorem cell6_meet : iter 22 224853778 = iter 22 2023684001 := by
  decide +kernel
/-- Cell 7 at j = 3049: u = 35 + 3049*256 = 780579, B = 449613586, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 449613586 = 1 ∧ iter 162 4046522273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449613586 ↔ P 4046522273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 67518191. -/
theorem cell7_meet : iter 17 449613586 = iter 17 4046522273 := by
  decide +kernel
/-- Cell 8 at j = 3049: u = 419 + 3049*512 = 1561507, B = 899428114, arrivals 198/198. -/
theorem cell8_arrivals :
    iter 198 899428114 = 1 ∧ iter 198 8094853025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899428114 ↔ P 8094853025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 50649959. -/
theorem cell8_meet : iter 20 899428114 = iter 20 8094853025 := by
  decide +kernel
/-- Cell 9 at j = 3049: u = 675 + 3049*1024 = 3122851, B = 1798762258, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1798762258 = 1 ∧ iter 96 16188860321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1798762258 ↔ P 16188860321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 50647313. -/
theorem cell9_meet : iter 21 1798762258 = iter 21 16188860321 := by
  decide +kernel
/-- Cell 10 at j = 3049: u = 163 + 3049*2048 = 6244515, B = 3596840722, arrivals 165/165. -/
theorem cell10_arrivals :
    iter 165 3596840722 = 1 ∧ iter 165 32371566497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3596840722 ↔ P 32371566497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 142742. -/
theorem cell10_meet : iter 59 3596840722 = iter 59 32371566497 := by
  decide +kernel
/-- Cell 11 at j = 3049: u = 1187 + 3049*4096 = 12489891, B = 7194177298, arrivals 201/201. -/
theorem cell11_arrivals :
    iter 201 7194177298 = 1 ∧ iter 201 64747595681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7194177298 ↔ P 64747595681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 96139109. -/
theorem cell11_meet : iter 30 7194177298 = iter 30 64747595681 := by
  decide +kernel
/-- Cell 12 at j = 3049: u = 7331 + 3049*8192 = 24984739, B = 14391209746, arrivals 202/183. -/
theorem cell12_arrivals :
    iter 202 14391209746 = 1 ∧ iter 183 129520887713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14391209746 ↔ P 129520887713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14391209746 ≠ iter k 129520887713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3049: u = 3235 + 3049*16384 = 49958051, B = 28775837458, arrivals 165/203. -/
theorem cell13_arrivals :
    iter 165 28775837458 = 1 ∧ iter 203 258982537121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28775837458 ↔ P 258982537121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 28775837458 = iter 202 258982537121 := by
  decide +kernel
/-- Cell 14 at j = 3049: u = 11427 + 3049*32768 = 99921059, B = 57554530066, arrivals 250/166. -/
theorem cell14_arrivals :
    iter 250 57554530066 = 1 ∧ iter 166 517990770593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57554530066 ↔ P 517990770593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 57554530066 = iter 249 517990770593 := by
  decide +kernel
/-- Cell 16 at j = 3049: u = 27811 + 3049*131072 = 399666339, B = 230207811346, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 230207811346 = 1 ∧ iter 141 2071870302113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230207811346 ↔ P 2071870302113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 71, value 4877921. -/
theorem cell16_meet : iter 71 230207811346 = iter 71 2071870302113 := by
  decide +kernel
/-- Cell 17 at j = 3049: u = 224419 + 3049*262144 = 799501475, B = 460512849682, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 460512849682 = 1 ∧ iter 118 4144615647137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460512849682 ↔ P 4144615647137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 5704625. -/
theorem cell17_meet : iter 48 460512849682 = iter 48 4144615647137 := by
  decide +kernel
/-- Cell 18 at j = 3049: u = 93347 + 3049*524288 = 1598647459, B = 920820936466, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 920820936466 = 1 ∧ iter 208 8287388428193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920820936466 ↔ P 8287388428193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 12180899. -/
theorem cell18_meet : iter 59 920820936466 = iter 59 8287388428193 := by
  decide +kernel
/-- Cell 28 at j = 3049: u = 409824419 + 3049*452984832 = 1381560577187, B = 795778892459794, arrivals 259/213. -/
theorem cell28_arrivals :
    iter 259 795778892459794 = 1 ∧ iter 213 7162010032138145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795778892459794 ↔ P 7162010032138145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 795778892459794 = iter 258 7162010032138145 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3049: [1, 2, 4, 5, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7025554 ≠ iter k 63229985 ∧
    iter k 14053906 ≠ iter k 126485153 ∧
    iter k 56210194 ≠ iter k 505891745 ∧
    iter k 112400146 ≠ iter k 1011601313 ∧
    iter k 14391209746 ≠ iter k 129520887713 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3049
