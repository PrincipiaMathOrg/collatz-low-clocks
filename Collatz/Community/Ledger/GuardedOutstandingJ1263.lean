set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1263.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1263, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1263 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1263.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1263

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










/-- Cell 0 at j = 1263: u = 0 + 1263*2 = 2526, B = 1455058, arrivals 54/176. -/
theorem cell0_arrivals :
    iter 54 1455058 = 1 ∧ iter 176 13095521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1455058 ↔ P 13095521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 1455058 = iter 175 13095521 := by
  decide +kernel
/-- Cell 1 at j = 1263: u = 1 + 1263*4 = 5053, B = 2910610, arrivals 139/177. -/
theorem cell1_arrivals :
    iter 139 2910610 = 1 ∧ iter 177 26195489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2910610 ↔ P 26195489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 2910610 = iter 176 26195489 := by
  decide +kernel
/-- Cell 2 at j = 1263: u = 7 + 1263*8 = 10111, B = 5824018, arrivals 116/94. -/
theorem cell2_arrivals :
    iter 116 5824018 = 1 ∧ iter 94 52416161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5824018 ↔ P 52416161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 5824018 = iter 115 52416161 := by
  decide +kernel
/-- Cell 3 at j = 1263: u = 11 + 1263*16 = 20219, B = 11646226, arrivals 103/57. -/
theorem cell3_arrivals :
    iter 103 11646226 = 1 ∧ iter 57 104816033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11646226 ↔ P 104816033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 11646226 = iter 102 104816033 := by
  decide +kernel
/-- Cell 4 at j = 1263: u = 19 + 1263*32 = 40435, B = 23290642, arrivals 96/123. -/
theorem cell4_arrivals :
    iter 96 23290642 = 1 ∧ iter 123 209615777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23290642 ↔ P 209615777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23290642 ≠ iter k 209615777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1263: u = 3 + 1263*64 = 80835, B = 46561042, arrivals 97/181. -/
theorem cell5_arrivals :
    iter 97 46561042 = 1 ∧ iter 181 419049377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46561042 ↔ P 419049377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 46561042 = iter 180 419049377 := by
  decide +kernel
/-- Cell 6 at j = 1263: u = 99 + 1263*128 = 161763, B = 93175570, arrivals 120/136. -/
theorem cell6_arrivals :
    iter 120 93175570 = 1 ∧ iter 136 838580129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93175570 ↔ P 838580129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 93175570 = iter 135 838580129 := by
  decide +kernel
/-- Cell 7 at j = 1263: u = 35 + 1263*256 = 323363, B = 186257170, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 186257170 = 1 ∧ iter 80 1676314529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186257170 ↔ P 1676314529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 41955185. -/
theorem cell7_meet : iter 18 186257170 = iter 18 1676314529 := by
  decide +kernel
/-- Cell 8 at j = 1263: u = 419 + 1263*512 = 647075, B = 372715282, arrivals 119/138. -/
theorem cell8_arrivals :
    iter 119 372715282 = 1 ∧ iter 138 3354437537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372715282 ↔ P 3354437537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 372715282 ≠ iter k 3354437537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1263: u = 675 + 1263*1024 = 1293987, B = 745336594, arrivals 109/123. -/
theorem cell9_arrivals :
    iter 109 745336594 = 1 ∧ iter 123 6708029345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745336594 ↔ P 6708029345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 745336594 = iter 122 6708029345 := by
  decide +kernel
/-- Cell 10 at j = 1263: u = 163 + 1263*2048 = 2586787, B = 1489989394, arrivals 64/110. -/
theorem cell10_arrivals :
    iter 64 1489989394 = 1 ∧ iter 110 13409904545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1489989394 ↔ P 13409904545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 2. -/
theorem cell10_meet : iter 109 1489989394 = iter 109 13409904545 := by
  decide +kernel
/-- Cell 11 at j = 1263: u = 1187 + 1263*4096 = 5174435, B = 2980474642, arrivals 195/187. -/
theorem cell11_arrivals :
    iter 195 2980474642 = 1 ∧ iter 187 26824271777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2980474642 ↔ P 26824271777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 2980474642 = iter 194 26824271777 := by
  decide +kernel
/-- Cell 12 at j = 1263: u = 7331 + 1263*8192 = 10353827, B = 5963804434, arrivals 104/126. -/
theorem cell12_arrivals :
    iter 104 5963804434 = 1 ∧ iter 126 53674239905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5963804434 ↔ P 53674239905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 5963804434 = iter 125 53674239905 := by
  decide +kernel
/-- Cell 13 at j = 1263: u = 3235 + 1263*16384 = 20696227, B = 11921026834, arrivals 105/151. -/
theorem cell13_arrivals :
    iter 105 11921026834 = 1 ∧ iter 151 107289241505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11921026834 ↔ P 107289241505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 11921026834 = iter 150 107289241505 := by
  decide +kernel
/-- Cell 14 at j = 1263: u = 11427 + 1263*32768 = 41397411, B = 23844908818, arrivals 198/152. -/
theorem cell14_arrivals :
    iter 198 23844908818 = 1 ∧ iter 152 214604179361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23844908818 ↔ P 214604179361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 23844908818 = iter 197 214604179361 := by
  decide +kernel
/-- Cell 16 at j = 1263: u = 27811 + 1263*131072 = 165571747, B = 95369326354, arrivals 108/192. -/
theorem cell16_arrivals :
    iter 108 95369326354 = 1 ∧ iter 192 858323937185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95369326354 ↔ P 858323937185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 95369326354 = iter 191 858323937185 := by
  decide +kernel
/-- Cell 17 at j = 1263: u = 224419 + 1263*262144 = 331312291, B = 190835879698, arrivals 147/147. -/
theorem cell17_arrivals :
    iter 147 190835879698 = 1 ∧ iter 147 1717522917281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190835879698 ↔ P 1717522917281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 38, value 29885483. -/
theorem cell17_meet : iter 38 190835879698 = iter 38 1717522917281 := by
  decide +kernel
/-- Cell 18 at j = 1263: u = 93347 + 1263*524288 = 662269091, B = 381466996498, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 381466996498 = 1 ∧ iter 148 3433202968481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381466996498 ↔ P 3433202968481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 53282. -/
theorem cell18_meet : iter 83 381466996498 = iter 83 3433202968481 := by
  decide +kernel
/-- Cell 28 at j = 1263: u = 409824419 + 1263*452984832 = 572529667235, B = 329777088327442, arrivals 115/115. -/
theorem cell28_arrivals :
    iter 115 329777088327442 = 1 ∧ iter 115 2967993794946977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329777088327442 ↔ P 2967993794946977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 98043097472. -/
theorem cell28_meet : iter 45 329777088327442 = iter 45 2967993794946977 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1263: [4, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23290642 ≠ iter k 209615777 ∧
    iter k 372715282 ≠ iter k 3354437537 :=
  ⟨cell4_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ1263
