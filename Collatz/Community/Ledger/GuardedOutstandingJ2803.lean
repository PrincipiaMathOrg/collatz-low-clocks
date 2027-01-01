set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2803.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2803, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2803 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2803.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2803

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










/-- Cell 0 at j = 2803: u = 0 + 2803*2 = 5606, B = 3229138, arrivals 155/117. -/
theorem cell0_arrivals :
    iter 155 3229138 = 1 ∧ iter 117 29062241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3229138 ↔ P 29062241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3229138 = iter 154 29062241 := by
  decide +kernel
/-- Cell 1 at j = 2803: u = 1 + 2803*4 = 11213, B = 6458770, arrivals 80/156. -/
theorem cell1_arrivals :
    iter 80 6458770 = 1 ∧ iter 156 58128929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6458770 ↔ P 58128929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6458770 = iter 155 58128929 := by
  decide +kernel
/-- Cell 2 at j = 2803: u = 7 + 2803*8 = 22431, B = 12920338, arrivals 111/138. -/
theorem cell2_arrivals :
    iter 111 12920338 = 1 ∧ iter 138 116283041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12920338 ↔ P 116283041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12920338 ≠ iter k 116283041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2803: u = 11 + 2803*16 = 44859, B = 25838866, arrivals 150/134. -/
theorem cell3_arrivals :
    iter 150 25838866 = 1 ∧ iter 134 232549793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25838866 ↔ P 232549793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 25838866 = iter 149 232549793 := by
  decide +kernel
/-- Cell 4 at j = 2803: u = 19 + 2803*32 = 89715, B = 51675922, arrivals 121/205. -/
theorem cell4_arrivals :
    iter 121 51675922 = 1 ∧ iter 205 465083297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51675922 ↔ P 465083297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 51675922 = iter 204 465083297 := by
  decide +kernel
/-- Cell 5 at j = 2803: u = 3 + 2803*64 = 179395, B = 103331602, arrivals 206/87. -/
theorem cell5_arrivals :
    iter 206 103331602 = 1 ∧ iter 87 929984417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103331602 ↔ P 929984417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103331602 ≠ iter k 929984417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2803: u = 99 + 2803*128 = 358883, B = 206716690, arrivals 207/161. -/
theorem cell6_arrivals :
    iter 207 206716690 = 1 ∧ iter 161 1860450209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206716690 ↔ P 1860450209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 206, value 2. -/
theorem cell6_meet : iter 206 206716690 = iter 206 1860450209 := by
  decide +kernel
/-- Cell 7 at j = 2803: u = 35 + 2803*256 = 717603, B = 413339410, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 413339410 = 1 ∧ iter 173 3720054689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413339410 ↔ P 3720054689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 139659572. -/
theorem cell7_meet : iter 19 413339410 = iter 19 3720054689 := by
  decide +kernel
/-- Cell 8 at j = 2803: u = 419 + 2803*512 = 1435555, B = 826879762, arrivals 163/155. -/
theorem cell8_arrivals :
    iter 163 826879762 = 1 ∧ iter 155 7441917857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826879762 ↔ P 7441917857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 826879762 = iter 162 7441917857 := by
  decide +kernel
/-- Cell 9 at j = 2803: u = 675 + 2803*1024 = 2870947, B = 1653665554, arrivals 80/248. -/
theorem cell9_arrivals :
    iter 80 1653665554 = 1 ∧ iter 248 14882989985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1653665554 ↔ P 14882989985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 247, value 2. -/
theorem cell9_meet : iter 247 1653665554 = iter 247 14882989985 := by
  decide +kernel
/-- Cell 10 at j = 2803: u = 163 + 2803*2048 = 5740707, B = 3306647314, arrivals 165/173. -/
theorem cell10_arrivals :
    iter 165 3306647314 = 1 ∧ iter 173 29759825825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3306647314 ↔ P 29759825825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3306647314 = iter 172 29759825825 := by
  decide +kernel
/-- Cell 11 at j = 2803: u = 1187 + 2803*4096 = 11482275, B = 6613790482, arrivals 204/269. -/
theorem cell11_arrivals :
    iter 204 6613790482 = 1 ∧ iter 269 59524114337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6613790482 ↔ P 59524114337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6613790482 ≠ iter k 59524114337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2803: u = 7331 + 2803*8192 = 22969507, B = 13230436114, arrivals 94/159. -/
theorem cell12_arrivals :
    iter 94 13230436114 = 1 ∧ iter 159 119073925025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13230436114 ↔ P 119073925025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13230436114 ≠ iter k 119073925025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2803: u = 3235 + 2803*16384 = 45927587, B = 26454290194, arrivals 206/176. -/
theorem cell13_arrivals :
    iter 206 26454290194 = 1 ∧ iter 176 238088611745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26454290194 ↔ P 238088611745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 26454290194 = iter 205 238088611745 := by
  decide +kernel
/-- Cell 14 at j = 2803: u = 11427 + 2803*32768 = 91860131, B = 52911435538, arrivals 215/207. -/
theorem cell14_arrivals :
    iter 215 52911435538 = 1 ∧ iter 207 476202919841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52911435538 ↔ P 476202919841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 52911435538 = iter 214 476202919841 := by
  decide +kernel
/-- Cell 16 at j = 2803: u = 27811 + 2803*131072 = 367422627, B = 211635433234, arrivals 182/217. -/
theorem cell16_arrivals :
    iter 182 211635433234 = 1 ∧ iter 217 1904718899105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211635433234 ↔ P 1904718899105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211635433234 ≠ iter k 1904718899105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2803: u = 224419 + 2803*262144 = 735014051, B = 423368093458, arrivals 148/210. -/
theorem cell17_arrivals :
    iter 148 423368093458 = 1 ∧ iter 210 3810312841121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423368093458 ↔ P 3810312841121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 423368093458 = iter 209 3810312841121 := by
  decide +kernel
/-- Cell 18 at j = 2803: u = 93347 + 2803*524288 = 1469672611, B = 846531424018, arrivals 184/192. -/
theorem cell18_arrivals :
    iter 184 846531424018 = 1 ∧ iter 192 7618782816161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846531424018 ↔ P 7618782816161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 846531424018 = iter 191 7618782816161 := by
  decide +kernel
/-- Cell 28 at j = 2803: u = 409824419 + 2803*452984832 = 1270126308515, B = 731592753704722, arrivals 170/159. -/
theorem cell28_arrivals :
    iter 170 731592753704722 = 1 ∧ iter 159 6584334783342497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731592753704722 ↔ P 6584334783342497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 731592753704722 ≠ iter k 6584334783342497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2803: [2, 5, 11, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12920338 ≠ iter k 116283041 ∧
    iter k 103331602 ≠ iter k 929984417 ∧
    iter k 6613790482 ≠ iter k 59524114337 ∧
    iter k 13230436114 ≠ iter k 119073925025 ∧
    iter k 211635433234 ≠ iter k 1904718899105 ∧
    iter k 731592753704722 ≠ iter k 6584334783342497 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2803
