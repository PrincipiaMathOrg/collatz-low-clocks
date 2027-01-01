set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1132.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1132, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1132 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1132.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1132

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










/-- Cell 0 at j = 1132: u = 0 + 1132*2 = 2264, B = 1304146, arrivals 65/87. -/
theorem cell0_arrivals :
    iter 65 1304146 = 1 ∧ iter 87 11737313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1304146 ↔ P 11737313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 2. -/
theorem cell0_meet : iter 86 1304146 = iter 86 11737313 := by
  decide +kernel
/-- Cell 1 at j = 1132: u = 1 + 1132*4 = 4529, B = 2608786, arrivals 66/104. -/
theorem cell1_arrivals :
    iter 66 2608786 = 1 ∧ iter 104 23479073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2608786 ↔ P 23479073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 2608786 = iter 103 23479073 := by
  decide +kernel
/-- Cell 2 at j = 1132: u = 7 + 1132*8 = 9063, B = 5220370, arrivals 143/89. -/
theorem cell2_arrivals :
    iter 143 5220370 = 1 ∧ iter 89 46983329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5220370 ↔ P 46983329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5220370 = iter 142 46983329 := by
  decide +kernel
/-- Cell 3 at j = 1132: u = 11 + 1132*16 = 18123, B = 10438930, arrivals 120/228. -/
theorem cell3_arrivals :
    iter 120 10438930 = 1 ∧ iter 228 93950369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10438930 ↔ P 93950369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 227, value 2. -/
theorem cell3_meet : iter 227 10438930 = iter 227 93950369 := by
  decide +kernel
/-- Cell 4 at j = 1132: u = 19 + 1132*32 = 36243, B = 20876050, arrivals 191/137. -/
theorem cell4_arrivals :
    iter 191 20876050 = 1 ∧ iter 137 187884449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20876050 ↔ P 187884449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 20876050 = iter 190 187884449 := by
  decide +kernel
/-- Cell 5 at j = 1132: u = 3 + 1132*64 = 72451, B = 41731858, arrivals 135/108. -/
theorem cell5_arrivals :
    iter 135 41731858 = 1 ∧ iter 108 375586721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41731858 ↔ P 375586721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41731858 ≠ iter k 375586721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1132: u = 99 + 1132*128 = 144995, B = 83517202, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 83517202 = 1 ∧ iter 109 751654817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83517202 ↔ P 751654817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 35354. -/
theorem cell6_meet : iter 54 83517202 = iter 54 751654817 := by
  decide +kernel
/-- Cell 7 at j = 1132: u = 35 + 1132*256 = 289827, B = 166940434, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 166940434 = 1 ∧ iter 129 1502463905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166940434 ↔ P 1502463905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16712894. -/
theorem cell7_meet : iter 16 166940434 = iter 16 1502463905 := by
  decide +kernel
/-- Cell 8 at j = 1132: u = 419 + 1132*512 = 580003, B = 334081810, arrivals 125/138. -/
theorem cell8_arrivals :
    iter 125 334081810 = 1 ∧ iter 138 3006736289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334081810 ↔ P 3006736289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 334081810 ≠ iter k 3006736289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1132: u = 675 + 1132*1024 = 1159843, B = 668069650, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 668069650 = 1 ∧ iter 112 6012626849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668069650 ↔ P 6012626849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 14300489. -/
theorem cell9_meet : iter 42 668069650 = iter 42 6012626849 := by
  decide +kernel
/-- Cell 10 at j = 1132: u = 163 + 1132*2048 = 2318499, B = 1335455506, arrivals 97/143. -/
theorem cell10_arrivals :
    iter 97 1335455506 = 1 ∧ iter 143 12019099553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1335455506 ↔ P 12019099553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1335455506 = iter 142 12019099553 := by
  decide +kernel
/-- Cell 11 at j = 1132: u = 1187 + 1132*4096 = 4637859, B = 2671406866, arrivals 114/217. -/
theorem cell11_arrivals :
    iter 114 2671406866 = 1 ∧ iter 217 24042661793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2671406866 ↔ P 24042661793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2671406866 ≠ iter k 24042661793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1132: u = 7331 + 1132*8192 = 9280675, B = 5345668882, arrivals 199/142. -/
theorem cell12_arrivals :
    iter 199 5345668882 = 1 ∧ iter 142 48111019937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5345668882 ↔ P 48111019937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5345668882 ≠ iter k 48111019937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1132: u = 3235 + 1132*16384 = 18549923, B = 10684755730, arrivals 116/200. -/
theorem cell13_arrivals :
    iter 116 10684755730 = 1 ∧ iter 200 96162801569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10684755730 ↔ P 96162801569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 10684755730 = iter 199 96162801569 := by
  decide +kernel
/-- Cell 14 at j = 1132: u = 11427 + 1132*32768 = 37104803, B = 21372366610, arrivals 174/201. -/
theorem cell14_arrivals :
    iter 174 21372366610 = 1 ∧ iter 201 192351299489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21372366610 ↔ P 192351299489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21372366610 ≠ iter k 192351299489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1132: u = 27811 + 1132*131072 = 148401315, B = 85479157522, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 85479157522 = 1 ∧ iter 119 769312417697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85479157522 ↔ P 769312417697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 2544176. -/
theorem cell16_meet : iter 61 85479157522 = iter 61 769312417697 := by
  decide +kernel
/-- Cell 17 at j = 1132: u = 224419 + 1132*262144 = 296971427, B = 171055542034, arrivals 242/134. -/
theorem cell17_arrivals :
    iter 242 171055542034 = 1 ∧ iter 134 1539499878305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171055542034 ↔ P 1539499878305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 171055542034 = iter 241 1539499878305 := by
  decide +kernel
/-- Cell 18 at j = 1132: u = 93347 + 1132*524288 = 593587363, B = 341906321170, arrivals 178/170. -/
theorem cell18_arrivals :
    iter 178 341906321170 = 1 ∧ iter 170 3077156890529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341906321170 ↔ P 3077156890529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 341906321170 = iter 177 3077156890529 := by
  decide +kernel
/-- Cell 28 at j = 1132: u = 409824419 + 1132*452984832 = 513188654243, B = 295596664844050, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 295596664844050 = 1 ∧ iter 210 2660369983596449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295596664844050 ↔ P 2660369983596449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 29393084. -/
theorem cell28_meet : iter 93 295596664844050 = iter 93 2660369983596449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1132: [5, 8, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 41731858 ≠ iter k 375586721 ∧
    iter k 334081810 ≠ iter k 3006736289 ∧
    iter k 2671406866 ≠ iter k 24042661793 ∧
    iter k 5345668882 ≠ iter k 48111019937 ∧
    iter k 21372366610 ≠ iter k 192351299489 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1132
