set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4028.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4028, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4028 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4028.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4028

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










/-- Cell 0 at j = 4028: u = 0 + 4028*2 = 8056, B = 4640338, arrivals 146/192. -/
theorem cell0_arrivals :
    iter 146 4640338 = 1 ∧ iter 192 41763041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4640338 ↔ P 41763041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4640338 = iter 191 41763041 := by
  decide +kernel
/-- Cell 1 at j = 4028: u = 1 + 4028*4 = 16113, B = 9281170, arrivals 71/139. -/
theorem cell1_arrivals :
    iter 71 9281170 = 1 ∧ iter 139 83530529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9281170 ↔ P 83530529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 9281170 = iter 138 83530529 := by
  decide +kernel
/-- Cell 2 at j = 4028: u = 7 + 4028*8 = 32231, B = 18565138, arrivals 137/121. -/
theorem cell2_arrivals :
    iter 137 18565138 = 1 ∧ iter 121 167086241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18565138 ↔ P 167086241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 18565138 = iter 136 167086241 := by
  decide +kernel
/-- Cell 3 at j = 4028: u = 11 + 4028*16 = 64459, B = 37128466, arrivals 195/157. -/
theorem cell3_arrivals :
    iter 195 37128466 = 1 ∧ iter 157 334156193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37128466 ↔ P 334156193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 37128466 = iter 194 334156193 := by
  decide +kernel
/-- Cell 4 at j = 4028: u = 19 + 4028*32 = 128915, B = 74255122, arrivals 169/123. -/
theorem cell4_arrivals :
    iter 169 74255122 = 1 ∧ iter 123 668296097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74255122 ↔ P 668296097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 74255122 = iter 168 668296097 := by
  decide +kernel
/-- Cell 5 at j = 4028: u = 3 + 4028*64 = 257795, B = 148490002, arrivals 97/143. -/
theorem cell5_arrivals :
    iter 97 148490002 = 1 ∧ iter 143 1336410017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148490002 ↔ P 1336410017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 148490002 = iter 142 1336410017 := by
  decide +kernel
/-- Cell 6 at j = 4028: u = 99 + 4028*128 = 515683, B = 297033490, arrivals 133/141. -/
theorem cell6_arrivals :
    iter 133 297033490 = 1 ∧ iter 141 2673301409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297033490 ↔ P 2673301409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 297033490 = iter 140 2673301409 := by
  decide +kernel
/-- Cell 7 at j = 4028: u = 35 + 4028*256 = 1031203, B = 593973010, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 593973010 = 1 ∧ iter 126 5345757089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593973010 ↔ P 5345757089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59464370. -/
theorem cell7_meet : iter 16 593973010 = iter 16 5345757089 := by
  decide +kernel
/-- Cell 8 at j = 4028: u = 419 + 4028*512 = 2062755, B = 1188146962, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1188146962 = 1 ∧ iter 143 10693322657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188146962 ↔ P 10693322657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 101, value 1010. -/
theorem cell8_meet : iter 101 1188146962 = iter 101 10693322657 := by
  decide +kernel
/-- Cell 9 at j = 4028: u = 675 + 4028*1024 = 4125347, B = 2376199954, arrivals 117/128. -/
theorem cell9_arrivals :
    iter 117 2376199954 = 1 ∧ iter 128 21385799585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2376199954 ↔ P 21385799585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2376199954 ≠ iter k 21385799585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4028: u = 163 + 4028*2048 = 8249507, B = 4751716114, arrivals 156/145. -/
theorem cell10_arrivals :
    iter 156 4751716114 = 1 ∧ iter 145 42765445025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4751716114 ↔ P 42765445025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4751716114 ≠ iter k 42765445025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4028: u = 1187 + 4028*4096 = 16499875, B = 9503928082, arrivals 149/146. -/
theorem cell11_arrivals :
    iter 149 9503928082 = 1 ∧ iter 146 85535352737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9503928082 ↔ P 85535352737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9503928082 ≠ iter k 85535352737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4028: u = 7331 + 4028*8192 = 33004707, B = 19010711314, arrivals 147/166. -/
theorem cell12_arrivals :
    iter 147 19010711314 = 1 ∧ iter 166 171096401825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19010711314 ↔ P 171096401825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19010711314 ≠ iter k 171096401825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4028: u = 3235 + 4028*16384 = 65997987, B = 38014840594, arrivals 167/300. -/
theorem cell13_arrivals :
    iter 167 38014840594 = 1 ∧ iter 300 342133565345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38014840594 ↔ P 342133565345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38014840594 ≠ iter k 342133565345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4028: u = 11427 + 4028*32768 = 132000931, B = 76032536338, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 76032536338 = 1 ∧ iter 206 684292827041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76032536338 ↔ P 684292827041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 11456480. -/
theorem cell14_meet : iter 65 76032536338 = iter 65 684292827041 := by
  decide +kernel
/-- Cell 16 at j = 4028: u = 27811 + 4028*131072 = 527985827, B = 304119836434, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 304119836434 = 1 ∧ iter 151 2737078527905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304119836434 ↔ P 2737078527905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 677348930. -/
theorem cell16_meet : iter 31 304119836434 = iter 31 2737078527905 := by
  decide +kernel
/-- Cell 17 at j = 4028: u = 224419 + 4028*262144 = 1056140451, B = 608336899858, arrivals 174/125. -/
theorem cell17_arrivals :
    iter 174 608336899858 = 1 ∧ iter 125 5475032098721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608336899858 ↔ P 5475032098721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 608336899858 ≠ iter k 5475032098721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4028: u = 93347 + 4028*524288 = 2111925411, B = 1216469036818, arrivals 126/172. -/
theorem cell18_arrivals :
    iter 126 1216469036818 = 1 ∧ iter 172 10948221331361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216469036818 ↔ P 10948221331361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1216469036818 = iter 171 10948221331361 := by
  decide +kernel
/-- Cell 28 at j = 4028: u = 409824419 + 4028*452984832 = 1825032727715, B = 1051218851163922, arrivals 242/180. -/
theorem cell28_arrivals :
    iter 242 1051218851163922 = 1 ∧ iter 180 9460969660475297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051218851163922 ↔ P 9460969660475297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 1051218851163922 = iter 241 9460969660475297 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4028: [9, 10, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2376199954 ≠ iter k 21385799585 ∧
    iter k 4751716114 ≠ iter k 42765445025 ∧
    iter k 9503928082 ≠ iter k 85535352737 ∧
    iter k 19010711314 ≠ iter k 171096401825 ∧
    iter k 38014840594 ≠ iter k 342133565345 ∧
    iter k 608336899858 ≠ iter k 5475032098721 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4028
