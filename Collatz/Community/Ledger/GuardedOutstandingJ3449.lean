set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3449.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3449, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3449 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3449.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3449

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










/-- Cell 0 at j = 3449: u = 0 + 3449*2 = 6898, B = 3973330, arrivals 65/84. -/
theorem cell0_arrivals :
    iter 65 3973330 = 1 ∧ iter 84 35759969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3973330 ↔ P 35759969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3973330 ≠ iter k 35759969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3449: u = 1 + 3449*4 = 13797, B = 7947154, arrivals 66/142. -/
theorem cell1_arrivals :
    iter 66 7947154 = 1 ∧ iter 142 71524385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7947154 ↔ P 71524385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7947154 = iter 141 71524385 := by
  decide +kernel
/-- Cell 2 at j = 3449: u = 7 + 3449*8 = 27599, B = 15897106, arrivals 124/162. -/
theorem cell2_arrivals :
    iter 124 15897106 = 1 ∧ iter 162 143073953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15897106 ↔ P 143073953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15897106 = iter 161 143073953 := by
  decide +kernel
/-- Cell 3 at j = 3449: u = 11 + 3449*16 = 55195, B = 31792402, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 31792402 = 1 ∧ iter 117 286131617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31792402 ↔ P 286131617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 5735564. -/
theorem cell3_meet : iter 31 31792402 = iter 31 286131617 := by
  decide +kernel
/-- Cell 4 at j = 3449: u = 19 + 3449*32 = 110387, B = 63582994, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 63582994 = 1 ∧ iter 115 572246945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63582994 ↔ P 572246945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 90839. -/
theorem cell4_meet : iter 57 63582994 = iter 57 572246945 := by
  decide +kernel
/-- Cell 5 at j = 3449: u = 3 + 3449*64 = 220739, B = 127145746, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 127145746 = 1 ∧ iter 92 1144311713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127145746 ↔ P 1144311713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 358406. -/
theorem cell5_meet : iter 37 127145746 = iter 37 1144311713 := by
  decide +kernel
/-- Cell 6 at j = 3449: u = 99 + 3449*128 = 441571, B = 254344978, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 254344978 = 1 ∧ iter 90 2289104801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254344978 ↔ P 2289104801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 28646120. -/
theorem cell6_meet : iter 19 254344978 = iter 19 2289104801 := by
  decide +kernel
/-- Cell 7 at j = 3449: u = 35 + 3449*256 = 882979, B = 508595986, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 508595986 = 1 ∧ iter 167 4577363873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508595986 ↔ P 4577363873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 76375541. -/
theorem cell7_meet : iter 17 508595986 = iter 17 4577363873 := by
  decide +kernel
/-- Cell 8 at j = 3449: u = 419 + 3449*512 = 1766307, B = 1017392914, arrivals 95/168. -/
theorem cell8_arrivals :
    iter 95 1017392914 = 1 ∧ iter 168 9156536225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017392914 ↔ P 9156536225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1017392914 ≠ iter k 9156536225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3449: u = 675 + 3449*1024 = 3532451, B = 2034691858, arrivals 131/93. -/
theorem cell9_arrivals :
    iter 131 2034691858 = 1 ∧ iter 93 18312226721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2034691858 ↔ P 18312226721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 2034691858 = iter 130 18312226721 := by
  decide +kernel
/-- Cell 10 at j = 3449: u = 163 + 3449*2048 = 7063715, B = 4068699922, arrivals 97/170. -/
theorem cell10_arrivals :
    iter 97 4068699922 = 1 ∧ iter 170 36618299297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4068699922 ↔ P 36618299297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4068699922 ≠ iter k 36618299297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3449: u = 1187 + 3449*4096 = 14128291, B = 8137895698, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8137895698 = 1 ∧ iter 198 73241061281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8137895698 ↔ P 73241061281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 128889425. -/
theorem cell11_meet : iter 25 8137895698 = iter 25 73241061281 := by
  decide +kernel
/-- Cell 12 at j = 3449: u = 7331 + 3449*8192 = 28261539, B = 16278646546, arrivals 172/134. -/
theorem cell12_arrivals :
    iter 172 16278646546 = 1 ∧ iter 134 146507818913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16278646546 ↔ P 146507818913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 16278646546 = iter 171 146507818913 := by
  decide +kernel
/-- Cell 13 at j = 3449: u = 3235 + 3449*16384 = 56511651, B = 32550711058, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 32550711058 = 1 ∧ iter 135 292956399521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32550711058 ↔ P 292956399521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 5517785. -/
theorem cell13_meet : iter 68 32550711058 = iter 68 292956399521 := by
  decide +kernel
/-- Cell 14 at j = 3449: u = 11427 + 3449*32768 = 113028259, B = 65104277266, arrivals 101/201. -/
theorem cell14_arrivals :
    iter 101 65104277266 = 1 ∧ iter 201 585938495393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65104277266 ↔ P 585938495393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 65104277266 = iter 200 585938495393 := by
  decide +kernel
/-- Cell 16 at j = 3449: u = 27811 + 3449*131072 = 452095139, B = 260406800146, arrivals 103/103. -/
theorem cell16_arrivals :
    iter 103 260406800146 = 1 ∧ iter 103 2343661201313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260406800146 ↔ P 2343661201313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 193329785. -/
theorem cell16_meet : iter 31 260406800146 = iter 31 2343661201313 := by
  decide +kernel
/-- Cell 17 at j = 3449: u = 224419 + 3449*262144 = 904359075, B = 520910827282, arrivals 177/104. -/
theorem cell17_arrivals :
    iter 177 520910827282 = 1 ∧ iter 104 4688197445537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520910827282 ↔ P 4688197445537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 520910827282 ≠ iter k 4688197445537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3449: u = 93347 + 3449*524288 = 1808362659, B = 1041616891666, arrivals 270/270. -/
theorem cell18_arrivals :
    iter 270 1041616891666 = 1 ∧ iter 270 9374552024993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041616891666 ↔ P 9374552024993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 606098. -/
theorem cell18_meet : iter 138 1041616891666 = iter 138 9374552024993 := by
  decide +kernel
/-- Cell 28 at j = 3449: u = 409824419 + 3449*452984832 = 1562754509987, B = 900146597752594, arrivals 294/183. -/
theorem cell28_arrivals :
    iter 294 900146597752594 = 1 ∧ iter 183 8101319379773345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900146597752594 ↔ P 8101319379773345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 900146597752594 ≠ iter k 8101319379773345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3449: [0, 8, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3973330 ≠ iter k 35759969 ∧
    iter k 1017392914 ≠ iter k 9156536225 ∧
    iter k 4068699922 ≠ iter k 36618299297 ∧
    iter k 520910827282 ≠ iter k 4688197445537 ∧
    iter k 900146597752594 ≠ iter k 8101319379773345 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3449
