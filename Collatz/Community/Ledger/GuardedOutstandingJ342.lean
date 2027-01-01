set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 342.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 342, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 342 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 342.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ342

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










/-- Cell 0 at j = 342: u = 0 + 342*2 = 684, B = 394066, arrivals 98/114. -/
theorem cell0_arrivals :
    iter 98 394066 = 1 ∧ iter 114 3546593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394066 ↔ P 3546593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 394066 = iter 113 3546593 := by
  decide +kernel
/-- Cell 1 at j = 342: u = 1 + 342*4 = 1369, B = 788626, arrivals 99/107. -/
theorem cell1_arrivals :
    iter 99 788626 = 1 ∧ iter 107 7097633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788626 ↔ P 7097633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 788626 = iter 106 7097633 := by
  decide +kernel
/-- Cell 2 at j = 342: u = 7 + 342*8 = 2743, B = 1580050, arrivals 81/119. -/
theorem cell2_arrivals :
    iter 81 1580050 = 1 ∧ iter 119 14220449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1580050 ↔ P 14220449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 1580050 = iter 118 14220449 := by
  decide +kernel
/-- Cell 3 at j = 342: u = 11 + 342*16 = 5483, B = 3158290, arrivals 128/85. -/
theorem cell3_arrivals :
    iter 128 3158290 = 1 ∧ iter 85 28424609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3158290 ↔ P 28424609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3158290 ≠ iter k 28424609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 342: u = 19 + 342*32 = 10963, B = 6314770, arrivals 170/129. -/
theorem cell4_arrivals :
    iter 170 6314770 = 1 ∧ iter 129 56832929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6314770 ↔ P 56832929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6314770 ≠ iter k 56832929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 342: u = 3 + 342*64 = 21891, B = 12609298, arrivals 65/157. -/
theorem cell5_arrivals :
    iter 65 12609298 = 1 ∧ iter 157 113483681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12609298 ↔ P 113483681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 12609298 = iter 156 113483681 := by
  decide +kernel
/-- Cell 6 at j = 342: u = 99 + 342*128 = 43875, B = 25272082, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 25272082 = 1 ∧ iter 158 227448737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25272082 ↔ P 227448737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 721289. -/
theorem cell6_meet : iter 40 25272082 = iter 40 227448737 := by
  decide +kernel
/-- Cell 7 at j = 342: u = 35 + 342*256 = 87587, B = 50450194, arrivals 216/105. -/
theorem cell7_arrivals :
    iter 216 50450194 = 1 ∧ iter 105 454051745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50450194 ↔ P 454051745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 50450194 ≠ iter k 454051745 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 342: u = 419 + 342*512 = 175523, B = 101101330, arrivals 152/179. -/
theorem cell8_arrivals :
    iter 152 101101330 = 1 ∧ iter 179 909911969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101101330 ↔ P 909911969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 101101330 ≠ iter k 909911969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 342: u = 675 + 342*1024 = 350883, B = 202108690, arrivals 123/107. -/
theorem cell9_arrivals :
    iter 123 202108690 = 1 ∧ iter 107 1818978209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202108690 ↔ P 1818978209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 202108690 = iter 122 1818978209 := by
  decide +kernel
/-- Cell 10 at j = 342: u = 163 + 342*2048 = 700579, B = 403533586, arrivals 92/173. -/
theorem cell10_arrivals :
    iter 92 403533586 = 1 ∧ iter 173 3631802273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403533586 ↔ P 3631802273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 403533586 ≠ iter k 3631802273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 342: u = 1187 + 342*4096 = 1402019, B = 807563026, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 807563026 = 1 ∧ iter 109 7268067233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807563026 ↔ P 7268067233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 103, value 20. -/
theorem cell11_meet : iter 103 807563026 = iter 103 7268067233 := by
  decide +kernel
/-- Cell 12 at j = 342: u = 7331 + 342*8192 = 2808995, B = 1617981202, arrivals 137/183. -/
theorem cell12_arrivals :
    iter 137 1617981202 = 1 ∧ iter 183 14561830817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1617981202 ↔ P 14561830817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 1617981202 = iter 182 14561830817 := by
  decide +kernel
/-- Cell 13 at j = 342: u = 3235 + 342*16384 = 5606563, B = 3229380370, arrivals 184/111. -/
theorem cell13_arrivals :
    iter 184 3229380370 = 1 ∧ iter 111 29064423329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3229380370 ↔ P 29064423329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3229380370 ≠ iter k 29064423329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 342: u = 11427 + 342*32768 = 11218083, B = 6461615890, arrivals 128/196. -/
theorem cell14_arrivals :
    iter 128 6461615890 = 1 ∧ iter 196 58154543009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6461615890 ↔ P 58154543009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 6461615890 = iter 195 58154543009 := by
  decide +kernel
/-- Cell 16 at j = 342: u = 27811 + 342*131072 = 44854435, B = 25836154642, arrivals 103/198. -/
theorem cell16_arrivals :
    iter 103 25836154642 = 1 ∧ iter 198 232525391777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25836154642 ↔ P 232525391777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 25836154642 ≠ iter k 232525391777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 342: u = 224419 + 342*262144 = 89877667, B = 51769536274, arrivals 150/169. -/
theorem cell17_arrivals :
    iter 150 51769536274 = 1 ∧ iter 169 465925826465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51769536274 ↔ P 465925826465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 51769536274 ≠ iter k 465925826465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 342: u = 93347 + 342*524288 = 179399843, B = 103334309650, arrivals 100/300. -/
theorem cell18_arrivals :
    iter 100 103334309650 = 1 ∧ iter 300 930008786849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103334309650 ↔ P 930008786849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 299, value 2. -/
theorem cell18_meet : iter 299 103334309650 = iter 299 930008786849 := by
  decide +kernel
/-- Cell 28 at j = 342: u = 409824419 + 342*452984832 = 155330636963, B = 89470446890770, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 89470446890770 = 1 ∧ iter 194 805234022016929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89470446890770 ↔ P 805234022016929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 140, value 482051. -/
theorem cell28_meet : iter 140 89470446890770 = iter 140 805234022016929 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 342: [3, 4, 7, 8, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3158290 ≠ iter k 28424609 ∧
    iter k 6314770 ≠ iter k 56832929 ∧
    iter k 50450194 ≠ iter k 454051745 ∧
    iter k 101101330 ≠ iter k 909911969 ∧
    iter k 403533586 ≠ iter k 3631802273 ∧
    iter k 3229380370 ≠ iter k 29064423329 ∧
    iter k 25836154642 ≠ iter k 232525391777 ∧
    iter k 51769536274 ≠ iter k 465925826465 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ342
