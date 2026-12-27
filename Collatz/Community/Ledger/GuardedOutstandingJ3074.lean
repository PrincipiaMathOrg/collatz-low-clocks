set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3074.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3074, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3074 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3074.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3074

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










/-- Cell 0 at j = 3074: u = 0 + 3074*2 = 6148, B = 3541330, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3541330 = 1 ∧ iter 87 31871969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3541330 ↔ P 31871969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 106481. -/
theorem cell0_meet : iter 32 3541330 = iter 32 31871969 := by
  decide +kernel
/-- Cell 1 at j = 3074: u = 1 + 3074*4 = 12297, B = 7083154, arrivals 69/172. -/
theorem cell1_arrivals :
    iter 69 7083154 = 1 ∧ iter 172 63748385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7083154 ↔ P 63748385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7083154 ≠ iter k 63748385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3074: u = 7 + 3074*8 = 24599, B = 14169106, arrivals 173/89. -/
theorem cell2_arrivals :
    iter 173 14169106 = 1 ∧ iter 89 127521953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14169106 ↔ P 127521953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 14169106 = iter 172 127521953 := by
  decide +kernel
/-- Cell 3 at j = 3074: u = 11 + 3074*16 = 49195, B = 28336402, arrivals 174/109. -/
theorem cell3_arrivals :
    iter 174 28336402 = 1 ∧ iter 109 255027617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28336402 ↔ P 255027617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28336402 ≠ iter k 255027617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3074: u = 19 + 3074*32 = 98387, B = 56670994, arrivals 129/121. -/
theorem cell4_arrivals :
    iter 129 56670994 = 1 ∧ iter 121 510038945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56670994 ↔ P 510038945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 56670994 = iter 128 510038945 := by
  decide +kernel
/-- Cell 5 at j = 3074: u = 3 + 3074*64 = 196739, B = 113321746, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 113321746 = 1 ∧ iter 195 1019895713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113321746 ↔ P 1019895713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 909650. -/
theorem cell5_meet : iter 45 113321746 = iter 45 1019895713 := by
  decide +kernel
/-- Cell 6 at j = 3074: u = 99 + 3074*128 = 393571, B = 226696978, arrivals 150/234. -/
theorem cell6_arrivals :
    iter 150 226696978 = 1 ∧ iter 234 2040272801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226696978 ↔ P 2040272801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 233, value 2. -/
theorem cell6_meet : iter 233 226696978 = iter 233 2040272801 := by
  decide +kernel
/-- Cell 7 at j = 3074: u = 35 + 3074*256 = 786979, B = 453299986, arrivals 121/75. -/
theorem cell7_arrivals :
    iter 121 453299986 = 1 ∧ iter 75 4079699873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453299986 ↔ P 4079699873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 453299986 = iter 120 4079699873 := by
  decide +kernel
/-- Cell 8 at j = 3074: u = 419 + 3074*512 = 1574307, B = 906800914, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 906800914 = 1 ∧ iter 125 8161208225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906800914 ↔ P 8161208225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 32314664. -/
theorem cell8_meet : iter 27 906800914 = iter 27 8161208225 := by
  decide +kernel
/-- Cell 9 at j = 3074: u = 675 + 3074*1024 = 3148451, B = 1813507858, arrivals 161/180. -/
theorem cell9_arrivals :
    iter 161 1813507858 = 1 ∧ iter 180 16321570721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1813507858 ↔ P 16321570721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1813507858 ≠ iter k 16321570721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3074: u = 163 + 3074*2048 = 6295715, B = 3626331922, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 3626331922 = 1 ∧ iter 97 32636987297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3626331922 ↔ P 32636987297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 67, value 5060. -/
theorem cell10_meet : iter 67 3626331922 = iter 67 32636987297 := by
  decide +kernel
/-- Cell 11 at j = 3074: u = 1187 + 3074*4096 = 12592291, B = 7253159698, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7253159698 = 1 ∧ iter 117 65278437281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7253159698 ↔ P 65278437281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 1703801. -/
theorem cell11_meet : iter 39 7253159698 = iter 39 65278437281 := by
  decide +kernel
/-- Cell 12 at j = 3074: u = 7331 + 3074*8192 = 25189539, B = 14509174546, arrivals 129/202. -/
theorem cell12_arrivals :
    iter 129 14509174546 = 1 ∧ iter 202 130582570913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14509174546 ↔ P 130582570913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14509174546 ≠ iter k 130582570913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3074: u = 3235 + 3074*16384 = 50367651, B = 29011767058, arrivals 130/203. -/
theorem cell13_arrivals :
    iter 130 29011767058 = 1 ∧ iter 203 261105903521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29011767058 ↔ P 261105903521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29011767058 ≠ iter k 261105903521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3074: u = 11427 + 3074*32768 = 100740259, B = 58026389266, arrivals 101/250. -/
theorem cell14_arrivals :
    iter 101 58026389266 = 1 ∧ iter 250 522237503393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58026389266 ↔ P 522237503393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58026389266 ≠ iter k 522237503393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3074: u = 27811 + 3074*131072 = 402943139, B = 232095248146, arrivals 206/206. -/
theorem cell16_arrivals :
    iter 206 232095248146 = 1 ∧ iter 206 2088857233313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232095248146 ↔ P 2088857233313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 344621756. -/
theorem cell16_meet : iter 30 232095248146 = iter 30 2088857233313 := by
  decide +kernel
/-- Cell 17 at j = 3074: u = 224419 + 3074*262144 = 806055075, B = 464287723282, arrivals 207/169. -/
theorem cell17_arrivals :
    iter 207 464287723282 = 1 ∧ iter 169 4178589509537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464287723282 ↔ P 4178589509537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 464287723282 = iter 206 4178589509537 := by
  decide +kernel
/-- Cell 18 at j = 3074: u = 93347 + 3074*524288 = 1611754659, B = 928370683666, arrivals 208/254. -/
theorem cell18_arrivals :
    iter 208 928370683666 = 1 ∧ iter 254 8355336152993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928370683666 ↔ P 8355336152993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 928370683666 = iter 253 8355336152993 := by
  decide +kernel
/-- Cell 28 at j = 3074: u = 409824419 + 3074*452984832 = 1392885197987, B = 802301874040594, arrivals 221/289. -/
theorem cell28_arrivals :
    iter 221 802301874040594 = 1 ∧ iter 289 7220716866365345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802301874040594 ↔ P 7220716866365345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 288, value 2. -/
theorem cell28_meet : iter 288 802301874040594 = iter 288 7220716866365345 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3074: [1, 3, 9, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7083154 ≠ iter k 63748385 ∧
    iter k 28336402 ≠ iter k 255027617 ∧
    iter k 1813507858 ≠ iter k 16321570721 ∧
    iter k 14509174546 ≠ iter k 130582570913 ∧
    iter k 29011767058 ≠ iter k 261105903521 ∧
    iter k 58026389266 ≠ iter k 522237503393 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3074
