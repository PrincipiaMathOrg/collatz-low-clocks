set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 984.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 984, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 984 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 984.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ984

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










/-- Cell 0 at j = 984: u = 0 + 984*2 = 1968, B = 1133650, arrivals 87/63. -/
theorem cell0_arrivals :
    iter 87 1133650 = 1 ∧ iter 63 10202849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133650 ↔ P 10202849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 2. -/
theorem cell0_meet : iter 86 1133650 = iter 86 10202849 := by
  decide +kernel
/-- Cell 1 at j = 984: u = 1 + 984*4 = 3937, B = 2267794, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 2267794 = 1 ∧ iter 88 20410145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2267794 ↔ P 20410145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 641. -/
theorem cell1_meet : iter 53 2267794 = iter 53 20410145 := by
  decide +kernel
/-- Cell 2 at j = 984: u = 7 + 984*8 = 7879, B = 4538386, arrivals 146/165. -/
theorem cell2_arrivals :
    iter 146 4538386 = 1 ∧ iter 165 40845473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4538386 ↔ P 40845473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4538386 ≠ iter k 40845473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 984: u = 11 + 984*16 = 15755, B = 9074962, arrivals 204/204. -/
theorem cell3_arrivals :
    iter 204 9074962 = 1 ∧ iter 204 81674657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9074962 ↔ P 81674657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 2523251. -/
theorem cell3_meet : iter 70 9074962 = iter 70 81674657 := by
  decide +kernel
/-- Cell 4 at j = 984: u = 19 + 984*32 = 31507, B = 18148114, arrivals 148/102. -/
theorem cell4_arrivals :
    iter 148 18148114 = 1 ∧ iter 102 163333025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18148114 ↔ P 163333025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 18148114 = iter 147 163333025 := by
  decide +kernel
/-- Cell 5 at j = 984: u = 3 + 984*64 = 62979, B = 36275986, arrivals 130/92. -/
theorem cell5_arrivals :
    iter 130 36275986 = 1 ∧ iter 92 326483873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36275986 ↔ P 326483873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 36275986 = iter 129 326483873 := by
  decide +kernel
/-- Cell 6 at j = 984: u = 99 + 984*128 = 126051, B = 72605458, arrivals 112/215. -/
theorem cell6_arrivals :
    iter 112 72605458 = 1 ∧ iter 215 653449121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72605458 ↔ P 653449121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 72605458 ≠ iter k 653449121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 984: u = 35 + 984*256 = 251939, B = 145116946, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 145116946 = 1 ∧ iter 170 1306052513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145116946 ↔ P 1306052513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14528081. -/
theorem cell7_meet : iter 16 145116946 = iter 16 1306052513 := by
  decide +kernel
/-- Cell 8 at j = 984: u = 419 + 984*512 = 504227, B = 290434834, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 290434834 = 1 ∧ iter 171 2613913505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290434834 ↔ P 2613913505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 21807209. -/
theorem cell8_meet : iter 18 290434834 = iter 18 2613913505 := by
  decide +kernel
/-- Cell 9 at j = 984: u = 675 + 984*1024 = 1008291, B = 580775698, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 580775698 = 1 ∧ iter 172 5226981281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580775698 ↔ P 5226981281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 61, value 51860. -/
theorem cell9_meet : iter 61 580775698 = iter 61 5226981281 := by
  decide +kernel
/-- Cell 10 at j = 984: u = 163 + 984*2048 = 2015395, B = 1160867602, arrivals 173/154. -/
theorem cell10_arrivals :
    iter 173 1160867602 = 1 ∧ iter 154 10447808417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160867602 ↔ P 10447808417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1160867602 ≠ iter k 10447808417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 984: u = 1187 + 984*4096 = 4031651, B = 2322231058, arrivals 166/98. -/
theorem cell11_arrivals :
    iter 166 2322231058 = 1 ∧ iter 98 20900079521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2322231058 ↔ P 20900079521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 2322231058 = iter 165 20900079521 := by
  decide +kernel
/-- Cell 12 at j = 984: u = 7331 + 984*8192 = 8068259, B = 4647317266, arrivals 118/213. -/
theorem cell12_arrivals :
    iter 118 4647317266 = 1 ∧ iter 213 41825855393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4647317266 ↔ P 41825855393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4647317266 ≠ iter k 41825855393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 984: u = 3235 + 984*16384 = 16125091, B = 9288052498, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 9288052498 = 1 ∧ iter 176 83592472481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9288052498 ↔ P 83592472481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 81911. -/
theorem cell13_meet : iter 58 9288052498 = iter 58 83592472481 := by
  decide +kernel
/-- Cell 14 at j = 984: u = 11427 + 984*32768 = 32255139, B = 18578960146, arrivals 242/223. -/
theorem cell14_arrivals :
    iter 242 18578960146 = 1 ∧ iter 223 167210641313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18578960146 ↔ P 167210641313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18578960146 ≠ iter k 167210641313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 984: u = 27811 + 984*131072 = 129002659, B = 74305531666, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 74305531666 = 1 ∧ iter 114 668749784993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74305531666 ↔ P 668749784993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 5522780. -/
theorem cell16_meet : iter 47 74305531666 = iter 47 668749784993 := by
  decide +kernel
/-- Cell 17 at j = 984: u = 224419 + 984*262144 = 258174115, B = 148708290322, arrivals 104/180. -/
theorem cell17_arrivals :
    iter 104 148708290322 = 1 ∧ iter 180 1338374612897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148708290322 ↔ P 1338374612897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 148708290322 = iter 179 1338374612897 := by
  decide +kernel
/-- Cell 18 at j = 984: u = 93347 + 984*524288 = 515992739, B = 297211817746, arrivals 154/227. -/
theorem cell18_arrivals :
    iter 154 297211817746 = 1 ∧ iter 227 2674906359713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297211817746 ↔ P 2674906359713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 297211817746 ≠ iter k 2674906359713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 984: u = 409824419 + 984*452984832 = 446146899107, B = 256980613885714, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 256980613885714 = 1 ∧ iter 186 2312825524971425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256980613885714 ↔ P 2312825524971425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 90548887871. -/
theorem cell28_meet : iter 40 256980613885714 = iter 40 2312825524971425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 984: [2, 6, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4538386 ≠ iter k 40845473 ∧
    iter k 72605458 ≠ iter k 653449121 ∧
    iter k 1160867602 ≠ iter k 10447808417 ∧
    iter k 4647317266 ≠ iter k 41825855393 ∧
    iter k 18578960146 ≠ iter k 167210641313 ∧
    iter k 297211817746 ≠ iter k 2674906359713 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ984
