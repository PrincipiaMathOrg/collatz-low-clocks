set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3619.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3619, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3619 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3619.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3619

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










/-- Cell 0 at j = 3619: u = 0 + 3619*2 = 7238, B = 4169170, arrivals 138/76. -/
theorem cell0_arrivals :
    iter 138 4169170 = 1 ∧ iter 76 37522529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4169170 ↔ P 37522529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4169170 = iter 137 37522529 := by
  decide +kernel
/-- Cell 1 at j = 3619: u = 1 + 3619*4 = 14477, B = 8338834, arrivals 150/139. -/
theorem cell1_arrivals :
    iter 150 8338834 = 1 ∧ iter 139 75049505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8338834 ↔ P 75049505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8338834 ≠ iter k 75049505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3619: u = 7 + 3619*8 = 28959, B = 16680466, arrivals 94/140. -/
theorem cell2_arrivals :
    iter 94 16680466 = 1 ∧ iter 140 150124193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16680466 ↔ P 150124193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16680466 = iter 139 150124193 := by
  decide +kernel
/-- Cell 3 at j = 3619: u = 11 + 3619*16 = 57915, B = 33359122, arrivals 152/133. -/
theorem cell3_arrivals :
    iter 152 33359122 = 1 ∧ iter 133 300232097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33359122 ↔ P 300232097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33359122 ≠ iter k 300232097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3619: u = 19 + 3619*32 = 115827, B = 66716434, arrivals 110/134. -/
theorem cell4_arrivals :
    iter 110 66716434 = 1 ∧ iter 134 600447905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66716434 ↔ P 600447905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66716434 = iter 133 600447905 := by
  decide +kernel
/-- Cell 5 at j = 3619: u = 3 + 3619*64 = 231619, B = 133412626, arrivals 208/111. -/
theorem cell5_arrivals :
    iter 208 133412626 = 1 ∧ iter 111 1200713633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133412626 ↔ P 1200713633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 133412626 ≠ iter k 1200713633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3619: u = 99 + 3619*128 = 463331, B = 266878738, arrivals 144/136. -/
theorem cell6_arrivals :
    iter 144 266878738 = 1 ∧ iter 136 2401908641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266878738 ↔ P 2401908641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 266878738 = iter 143 2401908641 := by
  decide +kernel
/-- Cell 7 at j = 3619: u = 35 + 3619*256 = 926499, B = 533663506, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 533663506 = 1 ∧ iter 137 4802971553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533663506 ↔ P 4802971553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 1002881. -/
theorem cell7_meet : iter 36 533663506 = iter 36 4802971553 := by
  decide +kernel
/-- Cell 8 at j = 3619: u = 419 + 3619*512 = 1853347, B = 1067527954, arrivals 146/138. -/
theorem cell8_arrivals :
    iter 146 1067527954 = 1 ∧ iter 138 9607751585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067527954 ↔ P 9607751585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1067527954 = iter 145 9607751585 := by
  decide +kernel
/-- Cell 9 at j = 3619: u = 675 + 3619*1024 = 3706531, B = 2134961938, arrivals 147/196. -/
theorem cell9_arrivals :
    iter 147 2134961938 = 1 ∧ iter 196 19214657441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2134961938 ↔ P 19214657441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2134961938 ≠ iter k 19214657441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3619: u = 163 + 3619*2048 = 7411875, B = 4269240082, arrivals 116/159. -/
theorem cell10_arrivals :
    iter 116 4269240082 = 1 ∧ iter 159 38423160737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4269240082 ↔ P 38423160737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4269240082 ≠ iter k 38423160737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3619: u = 1187 + 3619*4096 = 14824611, B = 8538976018, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8538976018 = 1 ∧ iter 149 76850784161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8538976018 ↔ P 76850784161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 1226. -/
theorem cell11_meet : iter 121 8538976018 = iter 121 76850784161 := by
  decide +kernel
/-- Cell 12 at j = 3619: u = 7331 + 3619*8192 = 29654179, B = 17080807186, arrivals 88/142. -/
theorem cell12_arrivals :
    iter 88 17080807186 = 1 ∧ iter 142 153727264673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17080807186 ↔ P 153727264673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 17080807186 = iter 141 153727264673 := by
  decide +kernel
/-- Cell 13 at j = 3619: u = 3235 + 3619*16384 = 59296931, B = 34155032338, arrivals 227/151. -/
theorem cell13_arrivals :
    iter 227 34155032338 = 1 ∧ iter 151 307395291041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34155032338 ↔ P 307395291041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 34155032338 = iter 226 307395291041 := by
  decide +kernel
/-- Cell 14 at j = 3619: u = 11427 + 3619*32768 = 118598819, B = 68312919826, arrivals 163/120. -/
theorem cell14_arrivals :
    iter 163 68312919826 = 1 ∧ iter 120 614816278433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68312919826 ↔ P 614816278433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68312919826 ≠ iter k 614816278433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3619: u = 27811 + 3619*131072 = 474377379, B = 273241370386, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 273241370386 = 1 ∧ iter 176 2459172333473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273241370386 ↔ P 2459172333473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 811433423. -/
theorem cell16_meet : iter 29 273241370386 = iter 29 2459172333473 := by
  decide +kernel
/-- Cell 17 at j = 3619: u = 224419 + 3619*262144 = 948923555, B = 546579967762, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 546579967762 = 1 ∧ iter 155 4919219709857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546579967762 ↔ P 4919219709857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 464312. -/
theorem cell17_meet : iter 101 546579967762 = iter 101 4919219709857 := by
  decide +kernel
/-- Cell 18 at j = 3619: u = 93347 + 3619*524288 = 1897491619, B = 1092955172626, arrivals 156/194. -/
theorem cell18_arrivals :
    iter 156 1092955172626 = 1 ∧ iter 194 9836596553633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092955172626 ↔ P 9836596553633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1092955172626 = iter 193 9836596553633 := by
  decide +kernel
/-- Cell 28 at j = 3619: u = 409824419 + 3619*452984832 = 1639761931427, B = 944502872502034, arrivals 153/199. -/
theorem cell28_arrivals :
    iter 153 944502872502034 = 1 ∧ iter 199 8500525852518305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944502872502034 ↔ P 8500525852518305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 944502872502034 = iter 198 8500525852518305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3619: [1, 3, 5, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8338834 ≠ iter k 75049505 ∧
    iter k 33359122 ≠ iter k 300232097 ∧
    iter k 133412626 ≠ iter k 1200713633 ∧
    iter k 2134961938 ≠ iter k 19214657441 ∧
    iter k 4269240082 ≠ iter k 38423160737 ∧
    iter k 68312919826 ≠ iter k 614816278433 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3619
