set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 828.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 828, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 828 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 828.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ828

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










/-- Cell 0 at j = 828: u = 0 + 828*2 = 1656, B = 953938, arrivals 82/101. -/
theorem cell0_arrivals :
    iter 82 953938 = 1 ∧ iter 101 8585441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953938 ↔ P 8585441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 953938 ≠ iter k 8585441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 828: u = 1 + 828*4 = 3313, B = 1908370, arrivals 113/140. -/
theorem cell1_arrivals :
    iter 113 1908370 = 1 ∧ iter 140 17175329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1908370 ↔ P 17175329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1908370 ≠ iter k 17175329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 828: u = 7 + 828*8 = 6631, B = 3819538, arrivals 84/87. -/
theorem cell2_arrivals :
    iter 84 3819538 = 1 ∧ iter 87 34375841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3819538 ↔ P 34375841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3819538 ≠ iter k 34375841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 828: u = 11 + 828*16 = 13259, B = 7637266, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 7637266 = 1 ∧ iter 142 68735393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7637266 ↔ P 68735393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 212591. -/
theorem cell3_meet : iter 86 7637266 = iter 86 68735393 := by
  decide +kernel
/-- Cell 4 at j = 828: u = 19 + 828*32 = 26515, B = 15272722, arrivals 89/143. -/
theorem cell4_arrivals :
    iter 89 15272722 = 1 ∧ iter 143 137454497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15272722 ↔ P 137454497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 15272722 = iter 142 137454497 := by
  decide +kernel
/-- Cell 5 at j = 828: u = 3 + 828*64 = 52995, B = 30525202, arrivals 98/90. -/
theorem cell5_arrivals :
    iter 98 30525202 = 1 ∧ iter 90 274726817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30525202 ↔ P 274726817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 2. -/
theorem cell5_meet : iter 97 30525202 = iter 97 274726817 := by
  decide +kernel
/-- Cell 6 at j = 828: u = 99 + 828*128 = 106083, B = 61103890, arrivals 107/145. -/
theorem cell6_arrivals :
    iter 107 61103890 = 1 ∧ iter 145 549935009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61103890 ↔ P 549935009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 61103890 = iter 144 549935009 := by
  decide +kernel
/-- Cell 7 at j = 828: u = 35 + 828*256 = 212003, B = 122113810, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 122113810 = 1 ∧ iter 108 1099024289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122113810 ↔ P 1099024289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12225170. -/
theorem cell7_meet : iter 16 122113810 = iter 16 1099024289 := by
  decide +kernel
/-- Cell 8 at j = 828: u = 419 + 828*512 = 424355, B = 244428562, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 244428562 = 1 ∧ iter 112 2199857057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244428562 ↔ P 2199857057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 2580869. -/
theorem cell8_meet : iter 24 244428562 = iter 24 2199857057 := by
  decide +kernel
/-- Cell 9 at j = 828: u = 675 + 828*1024 = 848547, B = 488763154, arrivals 78/78. -/
theorem cell9_arrivals :
    iter 78 488763154 = 1 ∧ iter 78 4398868385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488763154 ↔ P 4398868385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 7348016. -/
theorem cell9_meet : iter 33 488763154 = iter 33 4398868385 := by
  decide +kernel
/-- Cell 10 at j = 828: u = 163 + 828*2048 = 1695907, B = 976842514, arrivals 122/206. -/
theorem cell10_arrivals :
    iter 122 976842514 = 1 ∧ iter 206 8791582625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976842514 ↔ P 8791582625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 976842514 = iter 205 8791582625 := by
  decide +kernel
/-- Cell 11 at j = 828: u = 1187 + 828*4096 = 3392675, B = 1954180882, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 1954180882 = 1 ∧ iter 150 17587627937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1954180882 ↔ P 17587627937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 15475331. -/
theorem cell11_meet : iter 26 1954180882 = iter 26 17587627937 := by
  decide +kernel
/-- Cell 12 at j = 828: u = 7331 + 828*8192 = 6790307, B = 3911216914, arrivals 97/116. -/
theorem cell12_arrivals :
    iter 97 3911216914 = 1 ∧ iter 116 35200952225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3911216914 ↔ P 35200952225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3911216914 ≠ iter k 35200952225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 828: u = 3235 + 828*16384 = 13569187, B = 7815851794, arrivals 163/152. -/
theorem cell13_arrivals :
    iter 163 7815851794 = 1 ∧ iter 152 70342666145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7815851794 ↔ P 70342666145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7815851794 ≠ iter k 70342666145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 828: u = 11427 + 828*32768 = 27143331, B = 15634558738, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 15634558738 = 1 ∧ iter 153 140711028641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15634558738 ↔ P 140711028641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 104465909. -/
theorem cell14_meet : iter 31 15634558738 = iter 31 140711028641 := by
  decide +kernel
/-- Cell 16 at j = 828: u = 27811 + 828*131072 = 108555427, B = 62527926034, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 62527926034 = 1 ∧ iter 117 562751334305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62527926034 ↔ P 562751334305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 24536. -/
theorem cell16_meet : iter 72 62527926034 = iter 72 562751334305 := by
  decide +kernel
/-- Cell 17 at j = 828: u = 224419 + 828*262144 = 217279651, B = 125153079058, arrivals 259/240. -/
theorem cell17_arrivals :
    iter 259 125153079058 = 1 ∧ iter 240 1126377711521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125153079058 ↔ P 1126377711521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 125153079058 ≠ iter k 1126377711521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 828: u = 93347 + 828*524288 = 434203811, B = 250101395218, arrivals 320/260. -/
theorem cell18_arrivals :
    iter 320 250101395218 = 1 ∧ iter 260 2250912556961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250101395218 ↔ P 2250912556961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 319, value 2. -/
theorem cell18_meet : iter 319 250101395218 = iter 319 2250912556961 := by
  decide +kernel
/-- Cell 28 at j = 828: u = 409824419 + 828*452984832 = 375481265315, B = 216277208821522, arrivals 265/227. -/
theorem cell28_arrivals :
    iter 265 216277208821522 = 1 ∧ iter 227 1946494879393697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216277208821522 ↔ P 1946494879393697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 216277208821522 = iter 264 1946494879393697 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 828: [0, 1, 2, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 953938 ≠ iter k 8585441 ∧
    iter k 1908370 ≠ iter k 17175329 ∧
    iter k 3819538 ≠ iter k 34375841 ∧
    iter k 3911216914 ≠ iter k 35200952225 ∧
    iter k 7815851794 ≠ iter k 70342666145 ∧
    iter k 125153079058 ≠ iter k 1126377711521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ828
