set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1017.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1017, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1017 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1017.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1017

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










/-- Cell 0 at j = 1017: u = 0 + 1017*2 = 2034, B = 1171666, arrivals 117/201. -/
theorem cell0_arrivals :
    iter 117 1171666 = 1 ∧ iter 201 10544993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171666 ↔ P 10544993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 1171666 = iter 200 10544993 := by
  decide +kernel
/-- Cell 1 at j = 1017: u = 1 + 1017*4 = 4069, B = 2343826, arrivals 53/118. -/
theorem cell1_arrivals :
    iter 53 2343826 = 1 ∧ iter 118 21094433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2343826 ↔ P 21094433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2343826 ≠ iter k 21094433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1017: u = 7 + 1017*8 = 8143, B = 4690450, arrivals 73/103. -/
theorem cell2_arrivals :
    iter 73 4690450 = 1 ∧ iter 103 42214049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4690450 ↔ P 42214049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 4690450 = iter 102 42214049 := by
  decide +kernel
/-- Cell 3 at j = 1017: u = 11 + 1017*16 = 16283, B = 9379090, arrivals 128/136. -/
theorem cell3_arrivals :
    iter 128 9379090 = 1 ∧ iter 136 84411809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9379090 ↔ P 84411809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 9379090 = iter 135 84411809 := by
  decide +kernel
/-- Cell 4 at j = 1017: u = 19 + 1017*32 = 32563, B = 18756370, arrivals 121/91. -/
theorem cell4_arrivals :
    iter 121 18756370 = 1 ∧ iter 91 168807329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18756370 ↔ P 168807329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 18756370 = iter 120 168807329 := by
  decide +kernel
/-- Cell 5 at j = 1017: u = 3 + 1017*64 = 65091, B = 37492498, arrivals 214/92. -/
theorem cell5_arrivals :
    iter 214 37492498 = 1 ∧ iter 92 337432481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37492498 ↔ P 337432481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 37492498 = iter 213 337432481 := by
  decide +kernel
/-- Cell 6 at j = 1017: u = 99 + 1017*128 = 130275, B = 75038482, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 75038482 = 1 ∧ iter 77 675346337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75038482 ↔ P 675346337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 8451362. -/
theorem cell6_meet : iter 19 75038482 = iter 19 675346337 := by
  decide +kernel
/-- Cell 7 at j = 1017: u = 35 + 1017*256 = 260387, B = 149982994, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 149982994 = 1 ∧ iter 108 1349846945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149982994 ↔ P 1349846945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 22522853. -/
theorem cell7_meet : iter 17 149982994 = iter 17 1349846945 := by
  decide +kernel
/-- Cell 8 at j = 1017: u = 419 + 1017*512 = 521123, B = 300166930, arrivals 79/95. -/
theorem cell8_arrivals :
    iter 79 300166930 = 1 ∧ iter 95 2701502369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300166930 ↔ P 2701502369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 94, value 2. -/
theorem cell8_meet : iter 94 300166930 = iter 94 2701502369 := by
  decide +kernel
/-- Cell 9 at j = 1017: u = 675 + 1017*1024 = 1042083, B = 600239890, arrivals 126/80. -/
theorem cell9_arrivals :
    iter 126 600239890 = 1 ∧ iter 80 5402159009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600239890 ↔ P 5402159009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 600239890 = iter 125 5402159009 := by
  decide +kernel
/-- Cell 10 at j = 1017: u = 163 + 1017*2048 = 2082979, B = 1199795986, arrivals 200/97. -/
theorem cell10_arrivals :
    iter 200 1199795986 = 1 ∧ iter 97 10798163873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199795986 ↔ P 10798163873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1199795986 ≠ iter k 10798163873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1017: u = 1187 + 1017*4096 = 4166819, B = 2400087826, arrivals 285/285. -/
theorem cell11_arrivals :
    iter 285 2400087826 = 1 ∧ iter 285 21600790433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2400087826 ↔ P 21600790433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 38013014. -/
theorem cell11_meet : iter 25 2400087826 = iter 25 21600790433 := by
  decide +kernel
/-- Cell 12 at j = 1017: u = 7331 + 1017*8192 = 8338595, B = 4803030802, arrivals 137/202. -/
theorem cell12_arrivals :
    iter 137 4803030802 = 1 ∧ iter 202 43227277217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4803030802 ↔ P 43227277217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4803030802 ≠ iter k 43227277217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1017: u = 3235 + 1017*16384 = 16665763, B = 9599479570, arrivals 146/268. -/
theorem cell13_arrivals :
    iter 146 9599479570 = 1 ∧ iter 268 86395316129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9599479570 ↔ P 86395316129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 9599479570 = iter 267 86395316129 := by
  decide +kernel
/-- Cell 14 at j = 1017: u = 11427 + 1017*32768 = 33336483, B = 19201814290, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 19201814290 = 1 ∧ iter 147 172816328609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19201814290 ↔ P 172816328609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 173. -/
theorem cell14_meet : iter 125 19201814290 = iter 125 172816328609 := by
  decide +kernel
/-- Cell 16 at j = 1017: u = 27811 + 1017*131072 = 133328035, B = 76796948242, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 76796948242 = 1 ∧ iter 133 691172534177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76796948242 ↔ P 691172534177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 104, value 911. -/
theorem cell16_meet : iter 104 76796948242 = iter 104 691172534177 := by
  decide +kernel
/-- Cell 17 at j = 1017: u = 224419 + 1017*262144 = 266824867, B = 153691123474, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 153691123474 = 1 ∧ iter 150 1383220111265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153691123474 ↔ P 1383220111265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 10990991. -/
theorem cell17_meet : iter 74 153691123474 = iter 74 1383220111265 := by
  decide +kernel
/-- Cell 18 at j = 1017: u = 93347 + 1017*524288 = 533294243, B = 307177484050, arrivals 151/227. -/
theorem cell18_arrivals :
    iter 151 307177484050 = 1 ∧ iter 227 2764597356449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307177484050 ↔ P 2764597356449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 307177484050 = iter 226 2764597356449 := by
  decide +kernel
/-- Cell 28 at j = 1017: u = 409824419 + 1017*452984832 = 461095398563, B = 265590949572370, arrivals 289/156. -/
theorem cell28_arrivals :
    iter 289 265590949572370 = 1 ∧ iter 156 2390318546151329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265590949572370 ↔ P 2390318546151329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 265590949572370 ≠ iter k 2390318546151329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1017: [1, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2343826 ≠ iter k 21094433 ∧
    iter k 1199795986 ≠ iter k 10798163873 ∧
    iter k 4803030802 ≠ iter k 43227277217 ∧
    iter k 265590949572370 ≠ iter k 2390318546151329 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1017
