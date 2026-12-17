set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 125.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 125, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 125 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 125.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ125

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










/-- Cell 0 at j = 125: u = 0 + 125*2 = 250, B = 144082, arrivals 57/114. -/
theorem cell0_arrivals :
    iter 57 144082 = 1 ∧ iter 114 1296737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144082 ↔ P 1296737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 144082 ≠ iter k 1296737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 125: u = 1 + 125*4 = 501, B = 288658, arrivals 96/207. -/
theorem cell1_arrivals :
    iter 96 288658 = 1 ∧ iter 207 2597921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288658 ↔ P 2597921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 288658 ≠ iter k 2597921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 125: u = 7 + 125*8 = 1007, B = 580114, arrivals 124/116. -/
theorem cell2_arrivals :
    iter 124 580114 = 1 ∧ iter 116 5221025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580114 ↔ P 5221025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 580114 = iter 123 5221025 := by
  decide +kernel
/-- Cell 3 at j = 125: u = 11 + 125*16 = 2011, B = 1158418, arrivals 68/125. -/
theorem cell3_arrivals :
    iter 68 1158418 = 1 ∧ iter 125 10425761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158418 ↔ P 10425761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1158418 ≠ iter k 10425761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 125: u = 19 + 125*32 = 4019, B = 2315026, arrivals 91/72. -/
theorem cell4_arrivals :
    iter 91 2315026 = 1 ∧ iter 72 20835233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2315026 ↔ P 20835233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2315026 ≠ iter k 20835233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 125: u = 3 + 125*64 = 8003, B = 4609810, arrivals 73/127. -/
theorem cell5_arrivals :
    iter 73 4609810 = 1 ∧ iter 127 41488289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4609810 ↔ P 41488289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 4609810 = iter 126 41488289 := by
  decide +kernel
/-- Cell 6 at j = 125: u = 99 + 125*128 = 16099, B = 9273106, arrivals 71/71. -/
theorem cell6_arrivals :
    iter 71 9273106 = 1 ∧ iter 71 83457953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9273106 ↔ P 83457953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 587477. -/
theorem cell6_meet : iter 23 9273106 = iter 23 83457953 := by
  decide +kernel
/-- Cell 7 at j = 125: u = 35 + 125*256 = 32035, B = 18452242, arrivals 148/213. -/
theorem cell7_arrivals :
    iter 148 18452242 = 1 ∧ iter 213 166070177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18452242 ↔ P 166070177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 18452242 ≠ iter k 166070177 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 125: u = 419 + 125*512 = 64419, B = 37105426, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 37105426 = 1 ∧ iter 111 333948833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37105426 ↔ P 333948833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 330572. -/
theorem cell8_meet : iter 29 37105426 = iter 29 333948833 := by
  decide +kernel
/-- Cell 9 at j = 125: u = 675 + 125*1024 = 128675, B = 74116882, arrivals 150/112. -/
theorem cell9_arrivals :
    iter 150 74116882 = 1 ∧ iter 112 667051937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74116882 ↔ P 667051937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 74116882 = iter 149 667051937 := by
  decide +kernel
/-- Cell 10 at j = 125: u = 163 + 125*2048 = 256163, B = 147549970, arrivals 124/113. -/
theorem cell10_arrivals :
    iter 124 147549970 = 1 ∧ iter 113 1327949729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147549970 ↔ P 1327949729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 147549970 ≠ iter k 1327949729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 125: u = 1187 + 125*4096 = 513187, B = 295595794, arrivals 217/217. -/
theorem cell11_arrivals :
    iter 217 295595794 = 1 ∧ iter 217 2660362145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295595794 ↔ P 2660362145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 1689221. -/
theorem cell11_meet : iter 55 295595794 = iter 55 2660362145 := by
  decide +kernel
/-- Cell 12 at j = 125: u = 7331 + 125*8192 = 1031331, B = 594046738, arrivals 134/199. -/
theorem cell12_arrivals :
    iter 134 594046738 = 1 ∧ iter 199 5346420641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594046738 ↔ P 5346420641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 594046738 ≠ iter k 5346420641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 125: u = 3235 + 125*16384 = 2051235, B = 1181511442, arrivals 146/135. -/
theorem cell13_arrivals :
    iter 146 1181511442 = 1 ∧ iter 135 10633602977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181511442 ↔ P 10633602977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1181511442 ≠ iter k 10633602977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 125: u = 11427 + 125*32768 = 4107427, B = 2365878034, arrivals 182/98. -/
theorem cell14_arrivals :
    iter 182 2365878034 = 1 ∧ iter 98 21292902305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2365878034 ↔ P 21292902305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 2365878034 = iter 181 21292902305 := by
  decide +kernel
/-- Cell 16 at j = 125: u = 27811 + 125*131072 = 16411811, B = 9453203218, arrivals 149/157. -/
theorem cell16_arrivals :
    iter 149 9453203218 = 1 ∧ iter 157 85078828961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9453203218 ↔ P 85078828961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 156, value 2. -/
theorem cell16_meet : iter 156 9453203218 = iter 156 85078828961 := by
  decide +kernel
/-- Cell 17 at j = 125: u = 224419 + 125*262144 = 32992419, B = 19003633426, arrivals 120/120. -/
theorem cell17_arrivals :
    iter 120 19003633426 = 1 ∧ iter 120 171032700833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19003633426 ↔ P 171032700833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 443. -/
theorem cell17_meet : iter 84 19003633426 = iter 84 171032700833 := by
  decide +kernel
/-- Cell 18 at j = 125: u = 93347 + 125*524288 = 65629347, B = 37802503954, arrivals 151/140. -/
theorem cell18_arrivals :
    iter 151 37802503954 = 1 ∧ iter 140 340222535585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37802503954 ↔ P 340222535585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 37802503954 ≠ iter k 340222535585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 125: u = 409824419 + 125*452984832 = 57032928419, B = 32850966769426, arrivals 172/175. -/
theorem cell28_arrivals :
    iter 172 32850966769426 = 1 ∧ iter 175 295658700924833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32850966769426 ↔ P 295658700924833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 32850966769426 ≠ iter k 295658700924833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 125: [0, 1, 3, 4, 7, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 144082 ≠ iter k 1296737 ∧
    iter k 288658 ≠ iter k 2597921 ∧
    iter k 1158418 ≠ iter k 10425761 ∧
    iter k 2315026 ≠ iter k 20835233 ∧
    iter k 18452242 ≠ iter k 166070177 ∧
    iter k 147549970 ≠ iter k 1327949729 ∧
    iter k 594046738 ≠ iter k 5346420641 ∧
    iter k 1181511442 ≠ iter k 10633602977 ∧
    iter k 37802503954 ≠ iter k 340222535585 ∧
    iter k 32850966769426 ≠ iter k 295658700924833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ125
