set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1421.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1421, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1421 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1421.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1421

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










/-- Cell 0 at j = 1421: u = 0 + 1421*2 = 2842, B = 1637074, arrivals 89/127. -/
theorem cell0_arrivals :
    iter 89 1637074 = 1 ∧ iter 127 14733665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1637074 ↔ P 14733665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1637074 = iter 126 14733665 := by
  decide +kernel
/-- Cell 1 at j = 1421: u = 1 + 1421*4 = 5685, B = 3274642, arrivals 98/112. -/
theorem cell1_arrivals :
    iter 98 3274642 = 1 ∧ iter 112 29471777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3274642 ↔ P 29471777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 3274642 = iter 111 29471777 := by
  decide +kernel
/-- Cell 2 at j = 1421: u = 7 + 1421*8 = 11375, B = 6552082, arrivals 110/91. -/
theorem cell2_arrivals :
    iter 110 6552082 = 1 ∧ iter 91 58968737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6552082 ↔ P 58968737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6552082 ≠ iter k 58968737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1421: u = 11 + 1421*16 = 22747, B = 13102354, arrivals 54/114. -/
theorem cell3_arrivals :
    iter 54 13102354 = 1 ∧ iter 114 117921185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13102354 ↔ P 117921185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 13102354 = iter 113 117921185 := by
  decide +kernel
/-- Cell 4 at j = 1421: u = 19 + 1421*32 = 45491, B = 26202898, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 26202898 = 1 ∧ iter 101 235826081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26202898 ↔ P 235826081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 3287. -/
theorem cell4_meet : iter 51 26202898 = iter 51 235826081 := by
  decide +kernel
/-- Cell 5 at j = 1421: u = 3 + 1421*64 = 90947, B = 52385554, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 52385554 = 1 ∧ iter 116 471469985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52385554 ↔ P 471469985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 16859. -/
theorem cell5_meet : iter 75 52385554 = iter 75 471469985 := by
  decide +kernel
/-- Cell 6 at j = 1421: u = 99 + 1421*128 = 181987, B = 104824594, arrivals 84/133. -/
theorem cell6_arrivals :
    iter 84 104824594 = 1 ∧ iter 133 943421345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104824594 ↔ P 943421345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 104824594 ≠ iter k 943421345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1421: u = 35 + 1421*256 = 363811, B = 209555218, arrivals 153/96. -/
theorem cell7_arrivals :
    iter 153 209555218 = 1 ∧ iter 96 1885996961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209555218 ↔ P 1885996961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 209555218 ≠ iter k 1885996961 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1421: u = 419 + 1421*512 = 727971, B = 419311378, arrivals 154/124. -/
theorem cell8_arrivals :
    iter 154 419311378 = 1 ∧ iter 124 3773802401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419311378 ↔ P 3773802401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 419311378 = iter 153 3773802401 := by
  decide +kernel
/-- Cell 9 at j = 1421: u = 675 + 1421*1024 = 1455779, B = 838528786, arrivals 106/144. -/
theorem cell9_arrivals :
    iter 106 838528786 = 1 ∧ iter 144 7546759073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838528786 ↔ P 7546759073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 838528786 = iter 143 7546759073 := by
  decide +kernel
/-- Cell 10 at j = 1421: u = 163 + 1421*2048 = 2910371, B = 1676373778, arrivals 202/183. -/
theorem cell10_arrivals :
    iter 202 1676373778 = 1 ∧ iter 183 15087364001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1676373778 ↔ P 15087364001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1676373778 ≠ iter k 15087364001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1421: u = 1187 + 1421*4096 = 5821603, B = 3353243410, arrivals 146/184. -/
theorem cell11_arrivals :
    iter 146 3353243410 = 1 ∧ iter 184 30179190689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3353243410 ↔ P 30179190689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 3353243410 = iter 183 30179190689 := by
  decide +kernel
/-- Cell 12 at j = 1421: u = 7331 + 1421*8192 = 11648163, B = 6709341970, arrivals 223/223. -/
theorem cell12_arrivals :
    iter 223 6709341970 = 1 ∧ iter 223 60384077729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6709341970 ↔ P 60384077729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 172536257. -/
theorem cell12_meet : iter 56 6709341970 = iter 56 60384077729 := by
  decide +kernel
/-- Cell 13 at j = 1421: u = 3235 + 1421*16384 = 23284899, B = 13412101906, arrivals 186/194. -/
theorem cell13_arrivals :
    iter 186 13412101906 = 1 ∧ iter 194 120708917153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13412101906 ↔ P 120708917153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13412101906 = iter 193 120708917153 := by
  decide +kernel
/-- Cell 14 at j = 1421: u = 11427 + 1421*32768 = 46574755, B = 26827058962, arrivals 195/209. -/
theorem cell14_arrivals :
    iter 195 26827058962 = 1 ∧ iter 209 241443530657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26827058962 ↔ P 241443530657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 26827058962 = iter 208 241443530657 := by
  decide +kernel
/-- Cell 16 at j = 1421: u = 27811 + 1421*131072 = 186281123, B = 107297926930, arrivals 105/211. -/
theorem cell16_arrivals :
    iter 105 107297926930 = 1 ∧ iter 211 965681342369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107297926930 ↔ P 965681342369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 107297926930 = iter 210 965681342369 := by
  decide +kernel
/-- Cell 17 at j = 1421: u = 224419 + 1421*262144 = 372731043, B = 214693080850, arrivals 236/133. -/
theorem cell17_arrivals :
    iter 236 214693080850 = 1 ∧ iter 133 1932237727649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214693080850 ↔ P 1932237727649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 214693080850 ≠ iter k 1932237727649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1421: u = 93347 + 1421*524288 = 745106595, B = 429181398802, arrivals 129/191. -/
theorem cell18_arrivals :
    iter 129 429181398802 = 1 ∧ iter 191 3862632589217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429181398802 ↔ P 3862632589217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 429181398802 = iter 190 3862632589217 := by
  decide +kernel
/-- Cell 28 at j = 1421: u = 409824419 + 1421*452984832 = 644101270691, B = 371002331918098, arrivals 169/234. -/
theorem cell28_arrivals :
    iter 169 371002331918098 = 1 ∧ iter 234 3339020987262881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371002331918098 ↔ P 3339020987262881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 371002331918098 ≠ iter k 3339020987262881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1421: [2, 6, 7, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6552082 ≠ iter k 58968737 ∧
    iter k 104824594 ≠ iter k 943421345 ∧
    iter k 209555218 ≠ iter k 1885996961 ∧
    iter k 1676373778 ≠ iter k 15087364001 ∧
    iter k 214693080850 ≠ iter k 1932237727649 ∧
    iter k 371002331918098 ≠ iter k 3339020987262881 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1421
