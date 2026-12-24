set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1828.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1828, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1828 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1828.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1828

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










/-- Cell 0 at j = 1828: u = 0 + 1828*2 = 3656, B = 2105938, arrivals 129/175. -/
theorem cell0_arrivals :
    iter 129 2105938 = 1 ∧ iter 175 18953441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2105938 ↔ P 18953441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2105938 = iter 174 18953441 := by
  decide +kernel
/-- Cell 1 at j = 1828: u = 1 + 1828*4 = 7313, B = 4212370, arrivals 111/103. -/
theorem cell1_arrivals :
    iter 111 4212370 = 1 ∧ iter 103 37911329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4212370 ↔ P 37911329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 4212370 = iter 110 37911329 := by
  decide +kernel
/-- Cell 2 at j = 1828: u = 7 + 1828*8 = 14631, B = 8427538, arrivals 88/177. -/
theorem cell2_arrivals :
    iter 88 8427538 = 1 ∧ iter 177 75847841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8427538 ↔ P 75847841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8427538 ≠ iter k 75847841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1828: u = 11 + 1828*16 = 29259, B = 16853266, arrivals 124/124. -/
theorem cell3_arrivals :
    iter 124 16853266 = 1 ∧ iter 124 151679393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16853266 ↔ P 151679393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 162524. -/
theorem cell3_meet : iter 59 16853266 = iter 59 151679393 := by
  decide +kernel
/-- Cell 4 at j = 1828: u = 19 + 1828*32 = 58515, B = 33704722, arrivals 179/114. -/
theorem cell4_arrivals :
    iter 179 33704722 = 1 ∧ iter 114 303342497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33704722 ↔ P 303342497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33704722 ≠ iter k 303342497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1828: u = 3 + 1828*64 = 116995, B = 67389202, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 67389202 = 1 ∧ iter 107 606502817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67389202 ↔ P 606502817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 569882. -/
theorem cell5_meet : iter 37 67389202 = iter 37 606502817 := by
  decide +kernel
/-- Cell 6 at j = 1828: u = 99 + 1828*128 = 234083, B = 134831890, arrivals 92/181. -/
theorem cell6_arrivals :
    iter 92 134831890 = 1 ∧ iter 181 1213487009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134831890 ↔ P 1213487009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 134831890 ≠ iter k 1213487009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1828: u = 35 + 1828*256 = 468003, B = 269569810, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 269569810 = 1 ∧ iter 98 2426128289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269569810 ↔ P 2426128289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26987420. -/
theorem cell7_meet : iter 16 269569810 = iter 16 2426128289 := by
  decide +kernel
/-- Cell 8 at j = 1828: u = 419 + 1828*512 = 936355, B = 539340562, arrivals 183/183. -/
theorem cell8_arrivals :
    iter 183 539340562 = 1 ∧ iter 183 4854065057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539340562 ↔ P 4854065057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 304409. -/
theorem cell8_meet : iter 52 539340562 = iter 52 4854065057 := by
  decide +kernel
/-- Cell 9 at j = 1828: u = 675 + 1828*1024 = 1872547, B = 1078587154, arrivals 165/146. -/
theorem cell9_arrivals :
    iter 165 1078587154 = 1 ∧ iter 146 9707284385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078587154 ↔ P 9707284385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1078587154 ≠ iter k 9707284385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1828: u = 163 + 1828*2048 = 3743907, B = 2156490514, arrivals 112/204. -/
theorem cell10_arrivals :
    iter 112 2156490514 = 1 ∧ iter 204 19408414625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2156490514 ↔ P 19408414625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 2156490514 = iter 203 19408414625 := by
  decide +kernel
/-- Cell 11 at j = 1828: u = 1187 + 1828*4096 = 7488675, B = 4313476882, arrivals 97/97. -/
theorem cell11_arrivals :
    iter 97 4313476882 = 1 ∧ iter 97 38821291937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4313476882 ↔ P 38821291937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 68317607. -/
theorem cell11_meet : iter 25 4313476882 = iter 25 38821291937 := by
  decide +kernel
/-- Cell 12 at j = 1828: u = 7331 + 1828*8192 = 14982307, B = 8629808914, arrivals 114/187. -/
theorem cell12_arrivals :
    iter 114 8629808914 = 1 ∧ iter 187 77668280225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8629808914 ↔ P 77668280225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8629808914 ≠ iter k 77668280225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1828: u = 3235 + 1828*16384 = 29953187, B = 17253035794, arrivals 215/183. -/
theorem cell13_arrivals :
    iter 215 17253035794 = 1 ∧ iter 183 155277322145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17253035794 ↔ P 155277322145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 17253035794 = iter 214 155277322145 := by
  decide +kernel
/-- Cell 14 at j = 1828: u = 11427 + 1828*32768 = 59911331, B = 34508926738, arrivals 100/170. -/
theorem cell14_arrivals :
    iter 100 34508926738 = 1 ∧ iter 170 310580340641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34508926738 ↔ P 310580340641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 34508926738 = iter 169 310580340641 := by
  decide +kernel
/-- Cell 16 at j = 1828: u = 27811 + 1828*131072 = 239627427, B = 138025398034, arrivals 210/172. -/
theorem cell16_arrivals :
    iter 210 138025398034 = 1 ∧ iter 172 1242228582305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138025398034 ↔ P 1242228582305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 138025398034 = iter 209 1242228582305 := by
  decide +kernel
/-- Cell 17 at j = 1828: u = 224419 + 1828*262144 = 479423651, B = 276148023058, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 276148023058 = 1 ∧ iter 173 2485332207521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276148023058 ↔ P 2485332207521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 102, value 351875. -/
theorem cell17_meet : iter 102 276148023058 = iter 102 2485332207521 := by
  decide +kernel
/-- Cell 18 at j = 1828: u = 93347 + 1828*524288 = 958491811, B = 552091283218, arrivals 242/212. -/
theorem cell18_arrivals :
    iter 242 552091283218 = 1 ∧ iter 212 4968821548961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552091283218 ↔ P 4968821548961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 241, value 2. -/
theorem cell18_meet : iter 241 552091283218 = iter 241 4968821548961 := by
  decide +kernel
/-- Cell 28 at j = 1828: u = 409824419 + 1828*452984832 = 828466097315, B = 477196472053522, arrivals 347/255. -/
theorem cell28_arrivals :
    iter 347 477196472053522 = 1 ∧ iter 255 4294768248481697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477196472053522 ↔ P 4294768248481697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 346, value 2. -/
theorem cell28_meet : iter 346 477196472053522 = iter 346 4294768248481697 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1828: [2, 4, 6, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8427538 ≠ iter k 75847841 ∧
    iter k 33704722 ≠ iter k 303342497 ∧
    iter k 134831890 ≠ iter k 1213487009 ∧
    iter k 1078587154 ≠ iter k 9707284385 ∧
    iter k 8629808914 ≠ iter k 77668280225 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1828
