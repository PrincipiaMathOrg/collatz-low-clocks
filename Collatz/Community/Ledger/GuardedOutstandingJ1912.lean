set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1912.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1912, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1912 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1912.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1912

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










/-- Cell 0 at j = 1912: u = 0 + 1912*2 = 3824, B = 2202706, arrivals 99/99. -/
theorem cell0_arrivals :
    iter 99 2202706 = 1 ∧ iter 99 19824353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2202706 ↔ P 19824353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 558191. -/
theorem cell0_meet : iter 21 2202706 = iter 21 19824353 := by
  decide +kernel
/-- Cell 1 at j = 1912: u = 1 + 1912*4 = 7649, B = 4405906, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 4405906 = 1 ∧ iter 100 39653153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4405906 ↔ P 39653153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 235514. -/
theorem cell1_meet : iter 28 4405906 = iter 28 39653153 := by
  decide +kernel
/-- Cell 2 at j = 1912: u = 7 + 1912*8 = 15303, B = 8814610, arrivals 63/150. -/
theorem cell2_arrivals :
    iter 63 8814610 = 1 ∧ iter 150 79331489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8814610 ↔ P 79331489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8814610 ≠ iter k 79331489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1912: u = 11 + 1912*16 = 30603, B = 17627410, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 17627410 = 1 ∧ iter 102 158646689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17627410 ↔ P 158646689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 40340. -/
theorem cell3_meet : iter 69 17627410 = iter 69 158646689 := by
  decide +kernel
/-- Cell 4 at j = 1912: u = 19 + 1912*32 = 61203, B = 35253010, arrivals 103/141. -/
theorem cell4_arrivals :
    iter 103 35253010 = 1 ∧ iter 141 317277089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35253010 ↔ P 317277089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 35253010 = iter 140 317277089 := by
  decide +kernel
/-- Cell 5 at j = 1912: u = 3 + 1912*64 = 122371, B = 70485778, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 70485778 = 1 ∧ iter 104 634372001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70485778 ↔ P 634372001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 35363. -/
theorem cell5_meet : iter 49 70485778 = iter 49 634372001 := by
  decide +kernel
/-- Cell 6 at j = 1912: u = 99 + 1912*128 = 244835, B = 141025042, arrivals 227/105. -/
theorem cell6_arrivals :
    iter 227 141025042 = 1 ∧ iter 105 1269225377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141025042 ↔ P 1269225377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 226, value 2. -/
theorem cell6_meet : iter 226 141025042 = iter 226 1269225377 := by
  decide +kernel
/-- Cell 7 at j = 1912: u = 35 + 1912*256 = 489507, B = 281956114, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 281956114 = 1 ∧ iter 133 2537605025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281956114 ↔ P 2537605025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28227449. -/
theorem cell7_meet : iter 16 281956114 = iter 16 2537605025 := by
  decide +kernel
/-- Cell 8 at j = 1912: u = 419 + 1912*512 = 979363, B = 564113170, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 564113170 = 1 ∧ iter 107 5077018529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564113170 ↔ P 5077018529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 42356261. -/
theorem cell8_meet : iter 18 564113170 = iter 18 5077018529 := by
  decide +kernel
/-- Cell 9 at j = 1912: u = 675 + 1912*1024 = 1958563, B = 1128132370, arrivals 108/211. -/
theorem cell9_arrivals :
    iter 108 1128132370 = 1 ∧ iter 211 10153191329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128132370 ↔ P 10153191329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1128132370 ≠ iter k 10153191329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1912: u = 163 + 1912*2048 = 3915939, B = 2255580946, arrivals 71/193. -/
theorem cell10_arrivals :
    iter 71 2255580946 = 1 ∧ iter 193 20300228513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2255580946 ↔ P 20300228513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2255580946 = iter 192 20300228513 := by
  decide +kernel
/-- Cell 11 at j = 1912: u = 1187 + 1912*4096 = 7832739, B = 4511657746, arrivals 156/110. -/
theorem cell11_arrivals :
    iter 156 4511657746 = 1 ∧ iter 110 40604919713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4511657746 ↔ P 40604919713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4511657746 = iter 155 40604919713 := by
  decide +kernel
/-- Cell 12 at j = 1912: u = 7331 + 1912*8192 = 15670435, B = 9026170642, arrivals 214/195. -/
theorem cell12_arrivals :
    iter 214 9026170642 = 1 ∧ iter 195 81235535777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9026170642 ↔ P 81235535777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9026170642 ≠ iter k 81235535777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1912: u = 3235 + 1912*16384 = 31329443, B = 18045759250, arrivals 139/196. -/
theorem cell13_arrivals :
    iter 139 18045759250 = 1 ∧ iter 196 162411833249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18045759250 ↔ P 162411833249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18045759250 ≠ iter k 162411833249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1912: u = 11427 + 1912*32768 = 62663843, B = 36094373650, arrivals 140/113. -/
theorem cell14_arrivals :
    iter 140 36094373650 = 1 ∧ iter 113 324849362849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36094373650 ↔ P 324849362849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36094373650 ≠ iter k 324849362849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1912: u = 27811 + 1912*131072 = 250637475, B = 144367185682, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 144367185682 = 1 ∧ iter 145 1299304671137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144367185682 ↔ P 1299304671137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 1154. -/
theorem cell16_meet : iter 122 144367185682 = iter 122 1299304671137 := by
  decide +kernel
/-- Cell 17 at j = 1912: u = 224419 + 1912*262144 = 501443747, B = 288831598354, arrivals 116/219. -/
theorem cell17_arrivals :
    iter 116 288831598354 = 1 ∧ iter 219 2599484385185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288831598354 ↔ P 2599484385185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 288831598354 ≠ iter k 2599484385185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1912: u = 93347 + 1912*524288 = 1002532003, B = 577458433810, arrivals 144/163. -/
theorem cell18_arrivals :
    iter 144 577458433810 = 1 ∧ iter 163 5197125904289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577458433810 ↔ P 5197125904289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 577458433810 ≠ iter k 5197125904289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1912: u = 409824419 + 1912*452984832 = 866516823203, B = 499113690165010, arrivals 160/263. -/
theorem cell28_arrivals :
    iter 160 499113690165010 = 1 ∧ iter 263 4492023211485089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499113690165010 ↔ P 4492023211485089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 499113690165010 ≠ iter k 4492023211485089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1912: [2, 9, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8814610 ≠ iter k 79331489 ∧
    iter k 1128132370 ≠ iter k 10153191329 ∧
    iter k 9026170642 ≠ iter k 81235535777 ∧
    iter k 18045759250 ≠ iter k 162411833249 ∧
    iter k 36094373650 ≠ iter k 324849362849 ∧
    iter k 288831598354 ≠ iter k 2599484385185 ∧
    iter k 577458433810 ≠ iter k 5197125904289 ∧
    iter k 499113690165010 ≠ iter k 4492023211485089 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1912
