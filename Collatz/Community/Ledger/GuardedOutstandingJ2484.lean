set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2484.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2484, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2484 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2484.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2484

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










/-- Cell 0 at j = 2484: u = 0 + 2484*2 = 4968, B = 2861650, arrivals 101/85. -/
theorem cell0_arrivals :
    iter 101 2861650 = 1 ∧ iter 85 25754849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2861650 ↔ P 25754849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2861650 = iter 100 25754849 := by
  decide +kernel
/-- Cell 1 at j = 2484: u = 1 + 2484*4 = 9937, B = 5723794, arrivals 113/86. -/
theorem cell1_arrivals :
    iter 113 5723794 = 1 ∧ iter 86 51514145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5723794 ↔ P 51514145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5723794 ≠ iter k 51514145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2484: u = 7 + 2484*8 = 19879, B = 11450386, arrivals 160/87. -/
theorem cell2_arrivals :
    iter 160 11450386 = 1 ∧ iter 87 103053473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11450386 ↔ P 103053473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11450386 ≠ iter k 103053473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2484: u = 11 + 2484*16 = 39755, B = 22898962, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 22898962 = 1 ∧ iter 104 206090657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22898962 ↔ P 206090657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 5508170. -/
theorem cell3_meet : iter 29 22898962 = iter 29 206090657 := by
  decide +kernel
/-- Cell 4 at j = 2484: u = 19 + 2484*32 = 79507, B = 45796114, arrivals 86/105. -/
theorem cell4_arrivals :
    iter 86 45796114 = 1 ∧ iter 105 412165025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45796114 ↔ P 412165025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45796114 ≠ iter k 412165025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2484: u = 3 + 2484*64 = 158979, B = 91571986, arrivals 155/109. -/
theorem cell5_arrivals :
    iter 155 91571986 = 1 ∧ iter 109 824147873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91571986 ↔ P 824147873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 91571986 = iter 154 824147873 := by
  decide +kernel
/-- Cell 6 at j = 2484: u = 99 + 2484*128 = 318051, B = 183197458, arrivals 91/183. -/
theorem cell6_arrivals :
    iter 91 183197458 = 1 ∧ iter 183 1648777121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183197458 ↔ P 1648777121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 183197458 = iter 182 1648777121 := by
  decide +kernel
/-- Cell 7 at j = 2484: u = 35 + 2484*256 = 635939, B = 366300946, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 366300946 = 1 ∧ iter 100 3296708513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366300946 ↔ P 3296708513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36671456. -/
theorem cell7_meet : iter 16 366300946 = iter 16 3296708513 := by
  decide +kernel
/-- Cell 8 at j = 2484: u = 419 + 2484*512 = 1272227, B = 732802834, arrivals 158/166. -/
theorem cell8_arrivals :
    iter 158 732802834 = 1 ∧ iter 166 6595225505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732802834 ↔ P 6595225505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 732802834 = iter 165 6595225505 := by
  decide +kernel
/-- Cell 9 at j = 2484: u = 675 + 2484*1024 = 2544291, B = 1465511698, arrivals 270/148. -/
theorem cell9_arrivals :
    iter 270 1465511698 = 1 ∧ iter 148 13189605281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1465511698 ↔ P 13189605281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 269, value 2. -/
theorem cell9_meet : iter 269 1465511698 = iter 269 13189605281 := by
  decide +kernel
/-- Cell 10 at j = 2484: u = 163 + 2484*2048 = 5087395, B = 2930339602, arrivals 114/206. -/
theorem cell10_arrivals :
    iter 114 2930339602 = 1 ∧ iter 206 26373056417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2930339602 ↔ P 26373056417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 2930339602 = iter 205 26373056417 := by
  decide +kernel
/-- Cell 11 at j = 2484: u = 1187 + 2484*4096 = 10175651, B = 5861175058, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 5861175058 = 1 ∧ iter 112 52750575521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5861175058 ↔ P 52750575521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 61886882. -/
theorem cell11_meet : iter 24 5861175058 = iter 24 52750575521 := by
  decide +kernel
/-- Cell 12 at j = 2484: u = 7331 + 2484*8192 = 20356259, B = 11725205266, arrivals 97/151. -/
theorem cell12_arrivals :
    iter 97 11725205266 = 1 ∧ iter 151 105526847393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11725205266 ↔ P 105526847393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11725205266 = iter 150 105526847393 := by
  decide +kernel
/-- Cell 13 at j = 2484: u = 3235 + 2484*16384 = 40701091, B = 23443828498, arrivals 152/182. -/
theorem cell13_arrivals :
    iter 152 23443828498 = 1 ∧ iter 182 210994456481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23443828498 ↔ P 210994456481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 23443828498 = iter 181 210994456481 := by
  decide +kernel
/-- Cell 14 at j = 2484: u = 11427 + 2484*32768 = 81407139, B = 46890512146, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 46890512146 = 1 ∧ iter 164 422014609313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46890512146 ↔ P 422014609313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 24783293. -/
theorem cell14_meet : iter 41 46890512146 = iter 41 422014609313 := by
  decide +kernel
/-- Cell 16 at j = 2484: u = 27811 + 2484*131072 = 325610659, B = 187551739666, arrivals 155/117. -/
theorem cell16_arrivals :
    iter 155 187551739666 = 1 ∧ iter 117 1687965656993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187551739666 ↔ P 1687965656993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 187551739666 = iter 154 1687965656993 := by
  decide +kernel
/-- Cell 17 at j = 2484: u = 224419 + 2484*262144 = 651390115, B = 375200706322, arrivals 118/259. -/
theorem cell17_arrivals :
    iter 118 375200706322 = 1 ∧ iter 259 3376806356897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375200706322 ↔ P 3376806356897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 375200706322 ≠ iter k 3376806356897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2484: u = 93347 + 2484*524288 = 1302424739, B = 750196649746, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 750196649746 = 1 ∧ iter 157 6751769847713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750196649746 ↔ P 6751769847713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 29370773. -/
theorem cell18_meet : iter 40 750196649746 = iter 40 6751769847713 := by
  decide +kernel
/-- Cell 28 at j = 2484: u = 409824419 + 2484*452984832 = 1125624147107, B = 648359508733714, arrivals 349/200. -/
theorem cell28_arrivals :
    iter 349 648359508733714 = 1 ∧ iter 200 5835235578603425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648359508733714 ↔ P 5835235578603425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 648359508733714 ≠ iter k 5835235578603425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2484: [1, 2, 4, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5723794 ≠ iter k 51514145 ∧
    iter k 11450386 ≠ iter k 103053473 ∧
    iter k 45796114 ≠ iter k 412165025 ∧
    iter k 375200706322 ≠ iter k 3376806356897 ∧
    iter k 648359508733714 ≠ iter k 5835235578603425 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2484
