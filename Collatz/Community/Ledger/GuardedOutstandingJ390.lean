set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 390.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 390, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 390 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 390.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ390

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










/-- Cell 0 at j = 390: u = 0 + 390*2 = 780, B = 449362, arrivals 122/187. -/
theorem cell0_arrivals :
    iter 122 449362 = 1 ∧ iter 187 4044257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449362 ↔ P 4044257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 449362 ≠ iter k 4044257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 390: u = 1 + 390*4 = 1561, B = 899218, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 899218 = 1 ∧ iter 77 8092961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899218 ↔ P 8092961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 857. -/
theorem cell1_meet : iter 56 899218 = iter 56 8092961 := by
  decide +kernel
/-- Cell 2 at j = 390: u = 7 + 390*8 = 3127, B = 1801234, arrivals 78/151. -/
theorem cell2_arrivals :
    iter 78 1801234 = 1 ∧ iter 151 16211105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1801234 ↔ P 16211105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1801234 ≠ iter k 16211105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 390: u = 11 + 390*16 = 6251, B = 3600658, arrivals 95/114. -/
theorem cell3_arrivals :
    iter 95 3600658 = 1 ∧ iter 114 32405921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3600658 ↔ P 32405921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3600658 ≠ iter k 32405921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 390: u = 19 + 390*32 = 12499, B = 7199506, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 7199506 = 1 ∧ iter 96 64795553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7199506 ↔ P 64795553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 54119. -/
theorem cell4_meet : iter 34 7199506 = iter 34 64795553 := by
  decide +kernel
/-- Cell 5 at j = 390: u = 3 + 390*64 = 24963, B = 14378770, arrivals 89/65. -/
theorem cell5_arrivals :
    iter 89 14378770 = 1 ∧ iter 65 129408929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14378770 ↔ P 129408929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 2. -/
theorem cell5_meet : iter 88 14378770 = iter 88 129408929 := by
  decide +kernel
/-- Cell 6 at j = 390: u = 99 + 390*128 = 50019, B = 28811026, arrivals 101/136. -/
theorem cell6_arrivals :
    iter 101 28811026 = 1 ∧ iter 136 259299233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28811026 ↔ P 259299233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 28811026 ≠ iter k 259299233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 390: u = 35 + 390*256 = 99875, B = 57528082, arrivals 156/67. -/
theorem cell7_arrivals :
    iter 156 57528082 = 1 ∧ iter 67 517752737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57528082 ↔ P 517752737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 57528082 ≠ iter k 517752737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 390: u = 419 + 390*512 = 200099, B = 115257106, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 115257106 = 1 ∧ iter 84 1037313953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115257106 ↔ P 1037313953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 1825463. -/
theorem cell8_meet : iter 25 115257106 = iter 25 1037313953 := by
  decide +kernel
/-- Cell 9 at j = 390: u = 675 + 390*1024 = 400035, B = 230420242, arrivals 85/139. -/
theorem cell9_arrivals :
    iter 85 230420242 = 1 ∧ iter 139 2073782177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230420242 ↔ P 2073782177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 230420242 = iter 138 2073782177 := by
  decide +kernel
/-- Cell 10 at j = 390: u = 163 + 390*2048 = 798883, B = 460156690, arrivals 197/170. -/
theorem cell10_arrivals :
    iter 197 460156690 = 1 ∧ iter 170 4141410209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460156690 ↔ P 4141410209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 460156690 ≠ iter k 4141410209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 390: u = 1187 + 390*4096 = 1598627, B = 920809234, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 920809234 = 1 ∧ iter 171 8287283105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920809234 ↔ P 8287283105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 114, value 1883. -/
theorem cell11_meet : iter 114 920809234 = iter 114 8287283105 := by
  decide +kernel
/-- Cell 12 at j = 390: u = 7331 + 390*8192 = 3202211, B = 1844473618, arrivals 142/180. -/
theorem cell12_arrivals :
    iter 142 1844473618 = 1 ∧ iter 180 16600262561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1844473618 ↔ P 16600262561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 1844473618 = iter 179 16600262561 := by
  decide +kernel
/-- Cell 13 at j = 390: u = 3235 + 390*16384 = 6392995, B = 3682365202, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 3682365202 = 1 ∧ iter 200 33141286817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3682365202 ↔ P 33141286817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 88, value 105455. -/
theorem cell13_meet : iter 88 3682365202 = iter 88 33141286817 := by
  decide +kernel
/-- Cell 14 at j = 390: u = 11427 + 390*32768 = 12790947, B = 7367585554, arrivals 163/274. -/
theorem cell14_arrivals :
    iter 163 7367585554 = 1 ∧ iter 274 66308269985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7367585554 ↔ P 66308269985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7367585554 ≠ iter k 66308269985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 390: u = 27811 + 390*131072 = 51145891, B = 29460033298, arrivals 119/160. -/
theorem cell16_arrivals :
    iter 119 29460033298 = 1 ∧ iter 160 265140299681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29460033298 ↔ P 265140299681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 29460033298 ≠ iter k 265140299681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 390: u = 224419 + 390*262144 = 102460579, B = 59017293586, arrivals 147/161. -/
theorem cell17_arrivals :
    iter 147 59017293586 = 1 ∧ iter 161 531155642273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59017293586 ↔ P 531155642273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 59017293586 = iter 160 531155642273 := by
  decide +kernel
/-- Cell 18 at j = 390: u = 93347 + 390*524288 = 204565667, B = 117829824274, arrivals 251/197. -/
theorem cell18_arrivals :
    iter 251 117829824274 = 1 ∧ iter 197 1060468418465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117829824274 ↔ P 1060468418465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 117829824274 = iter 250 1060468418465 := by
  decide +kernel
/-- Cell 28 at j = 390: u = 409824419 + 390*452984832 = 177073908899, B = 101994571525906, arrivals 183/221. -/
theorem cell28_arrivals :
    iter 183 101994571525906 = 1 ∧ iter 221 917951143733153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101994571525906 ↔ P 917951143733153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 101994571525906 = iter 220 917951143733153 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 390: [0, 2, 3, 6, 7, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 449362 ≠ iter k 4044257 ∧
    iter k 1801234 ≠ iter k 16211105 ∧
    iter k 3600658 ≠ iter k 32405921 ∧
    iter k 28811026 ≠ iter k 259299233 ∧
    iter k 57528082 ≠ iter k 517752737 ∧
    iter k 460156690 ≠ iter k 4141410209 ∧
    iter k 7367585554 ≠ iter k 66308269985 ∧
    iter k 29460033298 ≠ iter k 265140299681 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ390
