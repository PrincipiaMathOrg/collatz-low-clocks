set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 866.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 866, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 866 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 866.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ866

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










/-- Cell 0 at j = 866: u = 0 + 866*2 = 1732, B = 997714, arrivals 77/93. -/
theorem cell0_arrivals :
    iter 77 997714 = 1 ∧ iter 93 8979425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997714 ↔ P 8979425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 2. -/
theorem cell0_meet : iter 92 997714 = iter 92 8979425 := by
  decide +kernel
/-- Cell 1 at j = 866: u = 1 + 866*4 = 3465, B = 1995922, arrivals 64/83. -/
theorem cell1_arrivals :
    iter 64 1995922 = 1 ∧ iter 83 17963297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1995922 ↔ P 17963297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1995922 ≠ iter k 17963297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 866: u = 7 + 866*8 = 6935, B = 3994642, arrivals 57/149. -/
theorem cell2_arrivals :
    iter 57 3994642 = 1 ∧ iter 149 35951777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3994642 ↔ P 35951777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 3994642 = iter 148 35951777 := by
  decide +kernel
/-- Cell 3 at j = 866: u = 11 + 866*16 = 13867, B = 7987474, arrivals 112/150. -/
theorem cell3_arrivals :
    iter 112 7987474 = 1 ∧ iter 150 71887265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7987474 ↔ P 71887265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 7987474 = iter 149 71887265 := by
  decide +kernel
/-- Cell 4 at j = 866: u = 19 + 866*32 = 27731, B = 15973138, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 15973138 = 1 ∧ iter 97 143758241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15973138 ↔ P 143758241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 67, value 16247. -/
theorem cell4_meet : iter 67 15973138 = iter 67 143758241 := by
  decide +kernel
/-- Cell 5 at j = 866: u = 3 + 866*64 = 55427, B = 31926034, arrivals 82/82. -/
theorem cell5_arrivals :
    iter 82 31926034 = 1 ∧ iter 82 287334305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31926034 ↔ P 287334305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 3033902. -/
theorem cell5_meet : iter 24 31926034 = iter 24 287334305 := by
  decide +kernel
/-- Cell 6 at j = 866: u = 99 + 866*128 = 110947, B = 63905554, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 63905554 = 1 ∧ iter 118 575149985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63905554 ↔ P 575149985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 76, value 92546. -/
theorem cell6_meet : iter 76 63905554 = iter 76 575149985 := by
  decide +kernel
/-- Cell 7 at j = 866: u = 35 + 866*256 = 221731, B = 127717138, arrivals 84/154. -/
theorem cell7_arrivals :
    iter 84 127717138 = 1 ∧ iter 154 1149454241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127717138 ↔ P 1149454241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 127717138 = iter 153 1149454241 := by
  decide +kernel
/-- Cell 8 at j = 866: u = 419 + 866*512 = 443811, B = 255635218, arrivals 193/117. -/
theorem cell8_arrivals :
    iter 193 255635218 = 1 ∧ iter 117 2300716961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255635218 ↔ P 2300716961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 192, value 2. -/
theorem cell8_meet : iter 192 255635218 = iter 192 2300716961 := by
  decide +kernel
/-- Cell 9 at j = 866: u = 675 + 866*1024 = 887459, B = 511176466, arrivals 170/156. -/
theorem cell9_arrivals :
    iter 170 511176466 = 1 ∧ iter 156 4600588193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511176466 ↔ P 4600588193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 511176466 = iter 169 4600588193 := by
  decide +kernel
/-- Cell 10 at j = 866: u = 163 + 866*2048 = 1773731, B = 1021669138, arrivals 87/187. -/
theorem cell10_arrivals :
    iter 87 1021669138 = 1 ∧ iter 187 9195022241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021669138 ↔ P 9195022241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 1021669138 = iter 186 9195022241 := by
  decide +kernel
/-- Cell 11 at j = 866: u = 1187 + 866*4096 = 3548323, B = 2043834130, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 2043834130 = 1 ∧ iter 120 18394507169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2043834130 ↔ P 18394507169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 1538075. -/
theorem cell11_meet : iter 50 2043834130 = iter 50 18394507169 := by
  decide +kernel
/-- Cell 12 at j = 866: u = 7331 + 866*8192 = 7101603, B = 4090523410, arrivals 67/140. -/
theorem cell12_arrivals :
    iter 67 4090523410 = 1 ∧ iter 140 36814710689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4090523410 ↔ P 36814710689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4090523410 ≠ iter k 36814710689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 866: u = 3235 + 866*16384 = 14191779, B = 8174464786, arrivals 133/106. -/
theorem cell13_arrivals :
    iter 133 8174464786 = 1 ∧ iter 106 73570183073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8174464786 ↔ P 73570183073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8174464786 ≠ iter k 73570183073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 866: u = 11427 + 866*32768 = 28388515, B = 16351784722, arrivals 161/264. -/
theorem cell14_arrivals :
    iter 161 16351784722 = 1 ∧ iter 264 147166062497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16351784722 ↔ P 147166062497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16351784722 ≠ iter k 147166062497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 866: u = 27811 + 866*131072 = 113536163, B = 65396829970, arrivals 93/163. -/
theorem cell16_arrivals :
    iter 93 65396829970 = 1 ∧ iter 163 588571469729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65396829970 ↔ P 588571469729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 65396829970 = iter 162 588571469729 := by
  decide +kernel
/-- Cell 17 at j = 866: u = 224419 + 866*262144 = 227241123, B = 130890886930, arrivals 126/175. -/
theorem cell17_arrivals :
    iter 126 130890886930 = 1 ∧ iter 175 1178017982369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130890886930 ↔ P 1178017982369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 130890886930 ≠ iter k 1178017982369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 866: u = 93347 + 866*524288 = 454126755, B = 261577010962, arrivals 95/127. -/
theorem cell18_arrivals :
    iter 95 261577010962 = 1 ∧ iter 127 2354193098657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261577010962 ↔ P 2354193098657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 2. -/
theorem cell18_meet : iter 126 261577010962 = iter 126 2354193098657 := by
  decide +kernel
/-- Cell 28 at j = 866: u = 409824419 + 866*452984832 = 392694688931, B = 226192140824338, arrivals 216/208. -/
theorem cell28_arrivals :
    iter 216 226192140824338 = 1 ∧ iter 208 2035729267419041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226192140824338 ↔ P 2035729267419041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 226192140824338 = iter 215 2035729267419041 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 866: [1, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1995922 ≠ iter k 17963297 ∧
    iter k 4090523410 ≠ iter k 36814710689 ∧
    iter k 8174464786 ≠ iter k 73570183073 ∧
    iter k 16351784722 ≠ iter k 147166062497 ∧
    iter k 130890886930 ≠ iter k 1178017982369 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ866
