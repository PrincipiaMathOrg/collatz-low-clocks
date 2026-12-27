set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2028.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2028, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2028 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2028.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2028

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










/-- Cell 0 at j = 2028: u = 0 + 2028*2 = 4056, B = 2336338, arrivals 102/164. -/
theorem cell0_arrivals :
    iter 102 2336338 = 1 ∧ iter 164 21027041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2336338 ↔ P 21027041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 163, value 2. -/
theorem cell0_meet : iter 163 2336338 = iter 163 21027041 := by
  decide +kernel
/-- Cell 1 at j = 2028: u = 1 + 2028*4 = 8113, B = 4673170, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 4673170 = 1 ∧ iter 127 42058529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4673170 ↔ P 42058529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 421544. -/
theorem cell1_meet : iter 32 4673170 = iter 32 42058529 := by
  decide +kernel
/-- Cell 2 at j = 2028: u = 7 + 2028*8 = 16231, B = 9349138, arrivals 101/104. -/
theorem cell2_arrivals :
    iter 101 9349138 = 1 ∧ iter 104 84142241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9349138 ↔ P 84142241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9349138 ≠ iter k 84142241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2028: u = 11 + 2028*16 = 32459, B = 18696466, arrivals 156/194. -/
theorem cell3_arrivals :
    iter 156 18696466 = 1 ∧ iter 194 168268193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18696466 ↔ P 168268193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 18696466 = iter 193 168268193 := by
  decide +kernel
/-- Cell 4 at j = 2028: u = 19 + 2028*32 = 64915, B = 37391122, arrivals 149/149. -/
theorem cell4_arrivals :
    iter 149 37391122 = 1 ∧ iter 149 336520097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37391122 ↔ P 336520097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 474302. -/
theorem cell4_meet : iter 38 37391122 = iter 38 336520097 := by
  decide +kernel
/-- Cell 5 at j = 2028: u = 3 + 2028*64 = 129795, B = 74762002, arrivals 150/107. -/
theorem cell5_arrivals :
    iter 150 74762002 = 1 ∧ iter 107 672858017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74762002 ↔ P 672858017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74762002 ≠ iter k 672858017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2028: u = 99 + 2028*128 = 259683, B = 149577490, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 149577490 = 1 ∧ iter 124 1346197409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149577490 ↔ P 1346197409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 58, value 11873. -/
theorem cell6_meet : iter 58 149577490 = iter 58 1346197409 := by
  decide +kernel
/-- Cell 7 at j = 2028: u = 35 + 2028*256 = 519203, B = 299061010, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 299061010 = 1 ∧ iter 109 2691549089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299061010 ↔ P 2691549089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29939870. -/
theorem cell7_meet : iter 16 299061010 = iter 16 2691549089 := by
  decide +kernel
/-- Cell 8 at j = 2028: u = 419 + 2028*512 = 1038755, B = 598322962, arrivals 134/115. -/
theorem cell8_arrivals :
    iter 134 598322962 = 1 ∧ iter 115 5384906657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598322962 ↔ P 5384906657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 598322962 ≠ iter k 5384906657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2028: u = 675 + 2028*1024 = 2077347, B = 1196551954, arrivals 219/154. -/
theorem cell9_arrivals :
    iter 219 1196551954 = 1 ∧ iter 154 10768967585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196551954 ↔ P 10768967585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1196551954 ≠ iter k 10768967585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2028: u = 163 + 2028*2048 = 4153507, B = 2392420114, arrivals 128/112. -/
theorem cell10_arrivals :
    iter 128 2392420114 = 1 ∧ iter 112 21531781025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2392420114 ↔ P 21531781025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2392420114 = iter 127 21531781025 := by
  decide +kernel
/-- Cell 11 at j = 2028: u = 1187 + 2028*4096 = 8307875, B = 4785336082, arrivals 183/156. -/
theorem cell11_arrivals :
    iter 183 4785336082 = 1 ∧ iter 156 43068024737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4785336082 ↔ P 43068024737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4785336082 ≠ iter k 43068024737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2028: u = 7331 + 2028*8192 = 16620707, B = 9573527314, arrivals 157/203. -/
theorem cell12_arrivals :
    iter 157 9573527314 = 1 ∧ iter 203 86161745825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9573527314 ↔ P 86161745825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 9573527314 = iter 202 86161745825 := by
  decide +kernel
/-- Cell 13 at j = 2028: u = 3235 + 2028*16384 = 33229987, B = 19140472594, arrivals 150/288. -/
theorem cell13_arrivals :
    iter 150 19140472594 = 1 ∧ iter 288 172264253345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19140472594 ↔ P 172264253345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 287, value 2. -/
theorem cell13_meet : iter 287 19140472594 = iter 287 172264253345 := by
  decide +kernel
/-- Cell 14 at j = 2028: u = 11427 + 2028*32768 = 66464931, B = 38283800338, arrivals 270/132. -/
theorem cell14_arrivals :
    iter 270 38283800338 = 1 ∧ iter 132 344554203041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38283800338 ↔ P 344554203041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 269, value 2. -/
theorem cell14_meet : iter 269 38283800338 = iter 269 344554203041 := by
  decide +kernel
/-- Cell 16 at j = 2028: u = 27811 + 2028*131072 = 265841827, B = 153124892434, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 153124892434 = 1 ∧ iter 153 1378124031905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153124892434 ↔ P 1378124031905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 546290426. -/
theorem cell16_meet : iter 43 153124892434 = iter 43 1378124031905 := by
  decide +kernel
/-- Cell 17 at j = 2028: u = 224419 + 2028*262144 = 531852451, B = 306347011858, arrivals 135/189. -/
theorem cell17_arrivals :
    iter 135 306347011858 = 1 ∧ iter 189 2757123106721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306347011858 ↔ P 2757123106721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 306347011858 = iter 188 2757123106721 := by
  decide +kernel
/-- Cell 18 at j = 2028: u = 93347 + 2028*524288 = 1063349411, B = 612489260818, arrivals 144/120. -/
theorem cell18_arrivals :
    iter 144 612489260818 = 1 ∧ iter 120 5512403347361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612489260818 ↔ P 5512403347361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 2. -/
theorem cell18_meet : iter 143 612489260818 = iter 143 5512403347361 := by
  decide +kernel
/-- Cell 28 at j = 2028: u = 409824419 + 2028*452984832 = 919063063715, B = 529380324699922, arrivals 141/214. -/
theorem cell28_arrivals :
    iter 141 529380324699922 = 1 ∧ iter 214 4764422922299297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529380324699922 ↔ P 4764422922299297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 529380324699922 ≠ iter k 4764422922299297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2028: [2, 5, 8, 9, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9349138 ≠ iter k 84142241 ∧
    iter k 74762002 ≠ iter k 672858017 ∧
    iter k 598322962 ≠ iter k 5384906657 ∧
    iter k 1196551954 ≠ iter k 10768967585 ∧
    iter k 4785336082 ≠ iter k 43068024737 ∧
    iter k 529380324699922 ≠ iter k 4764422922299297 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2028
