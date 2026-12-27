set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3227.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3227, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3227 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3227.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3227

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










/-- Cell 0 at j = 3227: u = 0 + 3227*2 = 6454, B = 3717586, arrivals 122/95. -/
theorem cell0_arrivals :
    iter 122 3717586 = 1 ∧ iter 95 33458273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3717586 ↔ P 33458273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3717586 ≠ iter k 33458273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3227: u = 1 + 3227*4 = 12909, B = 7435666, arrivals 58/96. -/
theorem cell1_arrivals :
    iter 58 7435666 = 1 ∧ iter 96 66920993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7435666 ↔ P 66920993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 7435666 = iter 95 66920993 := by
  decide +kernel
/-- Cell 2 at j = 3227: u = 7 + 3227*8 = 25823, B = 14874130, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 14874130 = 1 ∧ iter 97 133867169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14874130 ↔ P 133867169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 533. -/
theorem cell2_meet : iter 75 14874130 = iter 75 133867169 := by
  decide +kernel
/-- Cell 3 at j = 3227: u = 11 + 3227*16 = 51643, B = 29746450, arrivals 128/98. -/
theorem cell3_arrivals :
    iter 128 29746450 = 1 ∧ iter 98 267718049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29746450 ↔ P 267718049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 29746450 = iter 127 267718049 := by
  decide +kernel
/-- Cell 4 at j = 3227: u = 19 + 3227*32 = 103283, B = 59491090, arrivals 183/99. -/
theorem cell4_arrivals :
    iter 183 59491090 = 1 ∧ iter 99 535419809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59491090 ↔ P 535419809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 59491090 = iter 182 535419809 := by
  decide +kernel
/-- Cell 5 at j = 3227: u = 3 + 3227*64 = 206531, B = 118961938, arrivals 130/146. -/
theorem cell5_arrivals :
    iter 130 118961938 = 1 ∧ iter 146 1070657441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118961938 ↔ P 1070657441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 118961938 = iter 145 1070657441 := by
  decide +kernel
/-- Cell 6 at j = 3227: u = 99 + 3227*128 = 413155, B = 237977362, arrivals 212/204. -/
theorem cell6_arrivals :
    iter 212 237977362 = 1 ∧ iter 204 2141796257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237977362 ↔ P 2141796257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 237977362 = iter 211 2141796257 := by
  decide +kernel
/-- Cell 7 at j = 3227: u = 35 + 3227*256 = 826147, B = 475860754, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 475860754 = 1 ∧ iter 186 4282746785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475860754 ↔ P 4282746785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 2747151389. -/
theorem cell7_meet : iter 26 475860754 = iter 26 4282746785 := by
  decide +kernel
/-- Cell 8 at j = 3227: u = 419 + 3227*512 = 1652643, B = 951922450, arrivals 187/141. -/
theorem cell8_arrivals :
    iter 187 951922450 = 1 ∧ iter 141 8567302049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951922450 ↔ P 8567302049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 951922450 = iter 186 8567302049 := by
  decide +kernel
/-- Cell 9 at j = 3227: u = 675 + 3227*1024 = 3305123, B = 1903750930, arrivals 123/207. -/
theorem cell9_arrivals :
    iter 123 1903750930 = 1 ∧ iter 207 17133758369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1903750930 ↔ P 17133758369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 1903750930 = iter 206 17133758369 := by
  decide +kernel
/-- Cell 10 at j = 3227: u = 163 + 3227*2048 = 6609059, B = 3806818066, arrivals 154/151. -/
theorem cell10_arrivals :
    iter 154 3806818066 = 1 ∧ iter 151 34261362593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3806818066 ↔ P 34261362593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3806818066 ≠ iter k 34261362593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3227: u = 1187 + 3227*4096 = 13218979, B = 7614131986, arrivals 209/106. -/
theorem cell11_arrivals :
    iter 209 7614131986 = 1 ∧ iter 106 68527187873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7614131986 ↔ P 68527187873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7614131986 ≠ iter k 68527187873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3227: u = 7331 + 3227*8192 = 26442915, B = 15231119122, arrivals 275/275. -/
theorem cell12_arrivals :
    iter 275 15231119122 = 1 ∧ iter 275 137080072097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15231119122 ↔ P 137080072097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 84, value 20936843. -/
theorem cell12_meet : iter 84 15231119122 = iter 84 137080072097 := by
  decide +kernel
/-- Cell 13 at j = 3227: u = 3235 + 3227*16384 = 52874403, B = 30455656210, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 30455656210 = 1 ∧ iter 135 274100905889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30455656210 ↔ P 274100905889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 464113901. -/
theorem cell13_meet : iter 52 30455656210 = iter 52 274100905889 := by
  decide +kernel
/-- Cell 14 at j = 3227: u = 11427 + 3227*32768 = 105753763, B = 60914167570, arrivals 166/212. -/
theorem cell14_arrivals :
    iter 166 60914167570 = 1 ∧ iter 212 548227508129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60914167570 ↔ P 548227508129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 60914167570 = iter 211 548227508129 := by
  decide +kernel
/-- Cell 16 at j = 3227: u = 27811 + 3227*131072 = 422997155, B = 243646361362, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 243646361362 = 1 ∧ iter 111 2192817252257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243646361362 ↔ P 2192817252257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 482364245. -/
theorem cell16_meet : iter 28 243646361362 = iter 28 2192817252257 := by
  decide +kernel
/-- Cell 17 at j = 3227: u = 224419 + 3227*262144 = 846163107, B = 487389949714, arrivals 112/196. -/
theorem cell17_arrivals :
    iter 112 487389949714 = 1 ∧ iter 196 4386509547425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487389949714 ↔ P 4386509547425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 487389949714 = iter 195 4386509547425 := by
  decide +kernel
/-- Cell 18 at j = 3227: u = 93347 + 3227*524288 = 1691970723, B = 974575136530, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 974575136530 = 1 ∧ iter 197 8771176228769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974575136530 ↔ P 8771176228769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 38. -/
theorem cell18_meet : iter 182 974575136530 = iter 182 8771176228769 := by
  decide +kernel
/-- Cell 28 at j = 3227: u = 409824419 + 3227*452984832 = 1462191877283, B = 842222521315090, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 842222521315090 = 1 ∧ iter 221 7580002691835809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842222521315090 ↔ P 7580002691835809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 52817420729. -/
theorem cell28_meet : iter 52 842222521315090 = iter 52 7580002691835809 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3227: [0, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3717586 ≠ iter k 33458273 ∧
    iter k 3806818066 ≠ iter k 34261362593 ∧
    iter k 7614131986 ≠ iter k 68527187873 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3227
