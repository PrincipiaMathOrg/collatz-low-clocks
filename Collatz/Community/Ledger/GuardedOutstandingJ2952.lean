set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2952.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2952, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2952 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2952.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2952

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










/-- Cell 0 at j = 2952: u = 0 + 2952*2 = 5904, B = 3400786, arrivals 125/63. -/
theorem cell0_arrivals :
    iter 125 3400786 = 1 ∧ iter 63 30607073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3400786 ↔ P 30607073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3400786 = iter 124 30607073 := by
  decide +kernel
/-- Cell 1 at j = 2952: u = 1 + 2952*4 = 11809, B = 6802066, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 6802066 = 1 ∧ iter 64 61218593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6802066 ↔ P 61218593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 32357. -/
theorem cell1_meet : iter 41 6802066 = iter 41 61218593 := by
  decide +kernel
/-- Cell 2 at j = 2952: u = 7 + 2952*8 = 23623, B = 13606930, arrivals 165/127. -/
theorem cell2_arrivals :
    iter 165 13606930 = 1 ∧ iter 127 122462369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13606930 ↔ P 122462369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13606930 = iter 164 122462369 := by
  decide +kernel
/-- Cell 3 at j = 2952: u = 11 + 2952*16 = 47243, B = 27212050, arrivals 63/101. -/
theorem cell3_arrivals :
    iter 63 27212050 = 1 ∧ iter 101 244908449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27212050 ↔ P 244908449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 27212050 = iter 100 244908449 := by
  decide +kernel
/-- Cell 4 at j = 2952: u = 19 + 2952*32 = 94483, B = 54422290, arrivals 129/167. -/
theorem cell4_arrivals :
    iter 129 54422290 = 1 ∧ iter 167 489800609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54422290 ↔ P 489800609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 54422290 = iter 166 489800609 := by
  decide +kernel
/-- Cell 5 at j = 2952: u = 3 + 2952*64 = 188931, B = 108824338, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 108824338 = 1 ∧ iter 130 979419041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108824338 ↔ P 979419041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 1090703. -/
theorem cell5_meet : iter 32 108824338 = iter 32 979419041 := by
  decide +kernel
/-- Cell 6 at j = 2952: u = 99 + 2952*128 = 377955, B = 217702162, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 217702162 = 1 ∧ iter 161 1959319457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217702162 ↔ P 1959319457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 9194681. -/
theorem cell6_meet : iter 22 217702162 = iter 22 1959319457 := by
  decide +kernel
/-- Cell 7 at j = 2952: u = 35 + 2952*256 = 755747, B = 435310354, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 435310354 = 1 ∧ iter 94 3917793185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435310354 ↔ P 3917793185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43580189. -/
theorem cell7_meet : iter 16 435310354 = iter 16 3917793185 := by
  decide +kernel
/-- Cell 8 at j = 2952: u = 419 + 2952*512 = 1511843, B = 870821650, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 870821650 = 1 ∧ iter 209 7837394849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870821650 ↔ P 7837394849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 65385371. -/
theorem cell8_meet : iter 18 870821650 = iter 18 7837394849 := by
  decide +kernel
/-- Cell 9 at j = 2952: u = 675 + 2952*1024 = 3023523, B = 1741549330, arrivals 210/210. -/
theorem cell9_arrivals :
    iter 210 1741549330 = 1 ∧ iter 210 15673943969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1741549330 ↔ P 15673943969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 36777287. -/
theorem cell9_meet : iter 23 1741549330 = iter 23 15673943969 := by
  decide +kernel
/-- Cell 10 at j = 2952: u = 163 + 2952*2048 = 6045859, B = 3482414866, arrivals 97/165. -/
theorem cell10_arrivals :
    iter 97 3482414866 = 1 ∧ iter 165 31341733793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3482414866 ↔ P 31341733793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3482414866 = iter 164 31341733793 := by
  decide +kernel
/-- Cell 11 at j = 2952: u = 1187 + 2952*4096 = 12092579, B = 6965325586, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 6965325586 = 1 ∧ iter 147 62687930273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6965325586 ↔ P 62687930273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 77, value 20756. -/
theorem cell11_meet : iter 77 6965325586 = iter 77 62687930273 := by
  decide +kernel
/-- Cell 12 at j = 2952: u = 7331 + 2952*8192 = 24190115, B = 13933506322, arrivals 99/137. -/
theorem cell12_arrivals :
    iter 99 13933506322 = 1 ∧ iter 137 125401556897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13933506322 ↔ P 125401556897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 13933506322 = iter 136 125401556897 := by
  decide +kernel
/-- Cell 13 at j = 2952: u = 3235 + 2952*16384 = 48368803, B = 27860430610, arrivals 138/306. -/
theorem cell13_arrivals :
    iter 138 27860430610 = 1 ∧ iter 306 250743875489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27860430610 ↔ P 250743875489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 305, value 2. -/
theorem cell13_meet : iter 305 27860430610 = iter 305 250743875489 := by
  decide +kernel
/-- Cell 14 at j = 2952: u = 11427 + 2952*32768 = 96742563, B = 55723716370, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 55723716370 = 1 ∧ iter 139 501513447329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55723716370 ↔ P 501513447329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 372330857. -/
theorem cell14_meet : iter 31 55723716370 = iter 31 501513447329 := by
  decide +kernel
/-- Cell 16 at j = 2952: u = 27811 + 2952*131072 = 386952355, B = 222884556562, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 222884556562 = 1 ∧ iter 152 2005961009057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222884556562 ↔ P 2005961009057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 11793539. -/
theorem cell16_meet : iter 57 222884556562 = iter 57 2005961009057 := by
  decide +kernel
/-- Cell 17 at j = 2952: u = 224419 + 2952*262144 = 774073507, B = 445866340114, arrivals 142/275. -/
theorem cell17_arrivals :
    iter 142 445866340114 = 1 ∧ iter 275 4012797061025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445866340114 ↔ P 4012797061025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 445866340114 ≠ iter k 4012797061025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2952: u = 93347 + 2952*524288 = 1547791523, B = 891527917330, arrivals 219/173. -/
theorem cell18_arrivals :
    iter 219 891527917330 = 1 ∧ iter 173 8023751255969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891527917330 ↔ P 8023751255969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 891527917330 = iter 218 8023751255969 := by
  decide +kernel
/-- Cell 28 at j = 2952: u = 409824419 + 2952*452984832 = 1337621048483, B = 770469723926290, arrivals 197/178. -/
theorem cell28_arrivals :
    iter 197 770469723926290 = 1 ∧ iter 178 6934227515336609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770469723926290 ↔ P 6934227515336609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 770469723926290 ≠ iter k 6934227515336609 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 2952: [17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 445866340114 ≠ iter k 4012797061025 ∧
    iter k 770469723926290 ≠ iter k 6934227515336609 :=
  ⟨cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2952
