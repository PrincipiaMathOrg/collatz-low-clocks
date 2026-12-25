set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1163.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1163, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1163 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1163.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1163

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










/-- Cell 0 at j = 1163: u = 0 + 1163*2 = 2326, B = 1339858, arrivals 122/160. -/
theorem cell0_arrivals :
    iter 122 1339858 = 1 ∧ iter 160 12058721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1339858 ↔ P 12058721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 1339858 = iter 159 12058721 := by
  decide +kernel
/-- Cell 1 at j = 1163: u = 1 + 1163*4 = 4653, B = 2680210, arrivals 50/93. -/
theorem cell1_arrivals :
    iter 50 2680210 = 1 ∧ iter 93 24121889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2680210 ↔ P 24121889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2680210 ≠ iter k 24121889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1163: u = 7 + 1163*8 = 9311, B = 5363218, arrivals 81/105. -/
theorem cell2_arrivals :
    iter 81 5363218 = 1 ∧ iter 105 48268961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5363218 ↔ P 48268961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 5363218 = iter 104 48268961 := by
  decide +kernel
/-- Cell 3 at j = 1163: u = 11 + 1163*16 = 18619, B = 10724626, arrivals 52/98. -/
theorem cell3_arrivals :
    iter 52 10724626 = 1 ∧ iter 98 96521633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10724626 ↔ P 96521633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 2. -/
theorem cell3_meet : iter 97 10724626 = iter 97 96521633 := by
  decide +kernel
/-- Cell 4 at j = 1163: u = 19 + 1163*32 = 37235, B = 21447442, arrivals 99/172. -/
theorem cell4_arrivals :
    iter 99 21447442 = 1 ∧ iter 172 193026977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21447442 ↔ P 193026977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21447442 ≠ iter k 193026977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1163: u = 3 + 1163*64 = 74435, B = 42874642, arrivals 173/116. -/
theorem cell5_arrivals :
    iter 173 42874642 = 1 ∧ iter 116 385871777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42874642 ↔ P 385871777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42874642 ≠ iter k 385871777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1163: u = 99 + 1163*128 = 148963, B = 85802770, arrivals 155/120. -/
theorem cell6_arrivals :
    iter 155 85802770 = 1 ∧ iter 120 772224929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85802770 ↔ P 772224929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 85802770 ≠ iter k 772224929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1163: u = 35 + 1163*256 = 297763, B = 171511570, arrivals 110/102. -/
theorem cell7_arrivals :
    iter 110 171511570 = 1 ∧ iter 102 1543604129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171511570 ↔ P 1543604129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 171511570 = iter 109 1543604129 := by
  decide +kernel
/-- Cell 8 at j = 1163: u = 419 + 1163*512 = 595875, B = 343224082, arrivals 157/100. -/
theorem cell8_arrivals :
    iter 157 343224082 = 1 ∧ iter 100 3089016737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343224082 ↔ P 3089016737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 343224082 ≠ iter k 3089016737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1163: u = 675 + 1163*1024 = 1191587, B = 686354194, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 686354194 = 1 ∧ iter 120 6177187745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686354194 ↔ P 6177187745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 827354. -/
theorem cell9_meet : iter 62 686354194 = iter 62 6177187745 := by
  decide +kernel
/-- Cell 10 at j = 1163: u = 163 + 1163*2048 = 2381987, B = 1372024594, arrivals 105/170. -/
theorem cell10_arrivals :
    iter 105 1372024594 = 1 ∧ iter 170 12348221345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1372024594 ↔ P 12348221345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1372024594 ≠ iter k 12348221345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1163: u = 1187 + 1163*4096 = 4764835, B = 2744545042, arrivals 106/125. -/
theorem cell11_arrivals :
    iter 106 2744545042 = 1 ∧ iter 125 24700905377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2744545042 ↔ P 24700905377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2744545042 ≠ iter k 24700905377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1163: u = 7331 + 1163*8192 = 9534627, B = 5491945234, arrivals 161/115. -/
theorem cell12_arrivals :
    iter 161 5491945234 = 1 ∧ iter 115 49427507105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5491945234 ↔ P 49427507105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 5491945234 = iter 160 49427507105 := by
  decide +kernel
/-- Cell 13 at j = 1163: u = 3235 + 1163*16384 = 19057827, B = 10977308434, arrivals 162/127. -/
theorem cell13_arrivals :
    iter 162 10977308434 = 1 ∧ iter 127 98795775905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10977308434 ↔ P 98795775905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10977308434 ≠ iter k 98795775905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1163: u = 11427 + 1163*32768 = 38120611, B = 21957472018, arrivals 174/128. -/
theorem cell14_arrivals :
    iter 174 21957472018 = 1 ∧ iter 128 197617248161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21957472018 ↔ P 197617248161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 21957472018 = iter 173 197617248161 := by
  decide +kernel
/-- Cell 16 at j = 1163: u = 27811 + 1163*131072 = 152464547, B = 87819579154, arrivals 130/165. -/
theorem cell16_arrivals :
    iter 130 87819579154 = 1 ∧ iter 165 790376212385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87819579154 ↔ P 790376212385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 87819579154 ≠ iter k 790376212385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1163: u = 224419 + 1163*262144 = 305097891, B = 175736385298, arrivals 131/261. -/
theorem cell17_arrivals :
    iter 131 175736385298 = 1 ∧ iter 261 1581627467681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175736385298 ↔ P 1581627467681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 260, value 2. -/
theorem cell17_meet : iter 260 175736385298 = iter 260 1581627467681 := by
  decide +kernel
/-- Cell 18 at j = 1163: u = 93347 + 1163*524288 = 609840291, B = 351268007698, arrivals 186/113. -/
theorem cell18_arrivals :
    iter 186 351268007698 = 1 ∧ iter 113 3161412069281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351268007698 ↔ P 3161412069281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 351268007698 ≠ iter k 3161412069281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1163: u = 409824419 + 1163*452984832 = 527231184035, B = 303685162004242, arrivals 210/248. -/
theorem cell28_arrivals :
    iter 210 303685162004242 = 1 ∧ iter 248 2733166458038177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303685162004242 ↔ P 2733166458038177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 303685162004242 = iter 247 2733166458038177 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1163: [1, 4, 5, 6, 8, 10, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2680210 ≠ iter k 24121889 ∧
    iter k 21447442 ≠ iter k 193026977 ∧
    iter k 42874642 ≠ iter k 385871777 ∧
    iter k 85802770 ≠ iter k 772224929 ∧
    iter k 343224082 ≠ iter k 3089016737 ∧
    iter k 1372024594 ≠ iter k 12348221345 ∧
    iter k 2744545042 ≠ iter k 24700905377 ∧
    iter k 10977308434 ≠ iter k 98795775905 ∧
    iter k 87819579154 ≠ iter k 790376212385 ∧
    iter k 351268007698 ≠ iter k 3161412069281 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1163
