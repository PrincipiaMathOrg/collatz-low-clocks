set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2244.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2244, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2244 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2244.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2244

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










/-- Cell 0 at j = 2244: u = 0 + 2244*2 = 4488, B = 2585170, arrivals 77/264. -/
theorem cell0_arrivals :
    iter 77 2585170 = 1 ∧ iter 264 23266529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2585170 ↔ P 23266529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2585170 ≠ iter k 23266529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2244: u = 1 + 2244*4 = 8977, B = 5170834, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 5170834 = 1 ∧ iter 105 46537505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5170834 ↔ P 46537505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 209. -/
theorem cell1_meet : iter 78 5170834 = iter 78 46537505 := by
  decide +kernel
/-- Cell 2 at j = 2244: u = 7 + 2244*8 = 17959, B = 10344466, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 10344466 = 1 ∧ iter 106 93100193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10344466 ↔ P 93100193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 1966052. -/
theorem cell2_meet : iter 23 10344466 = iter 23 93100193 := by
  decide +kernel
/-- Cell 3 at j = 2244: u = 11 + 2244*16 = 35915, B = 20687122, arrivals 107/126. -/
theorem cell3_arrivals :
    iter 107 20687122 = 1 ∧ iter 126 186184097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20687122 ↔ P 186184097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20687122 ≠ iter k 186184097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2244: u = 19 + 2244*32 = 71827, B = 41372434, arrivals 119/138. -/
theorem cell4_arrivals :
    iter 119 41372434 = 1 ∧ iter 138 372351905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41372434 ↔ P 372351905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41372434 ≠ iter k 372351905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2244: u = 3 + 2244*64 = 143619, B = 82724626, arrivals 109/193. -/
theorem cell5_arrivals :
    iter 109 82724626 = 1 ∧ iter 193 744521633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82724626 ↔ P 744521633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 82724626 = iter 192 744521633 := by
  decide +kernel
/-- Cell 6 at j = 2244: u = 99 + 2244*128 = 287331, B = 165502738, arrivals 186/140. -/
theorem cell6_arrivals :
    iter 186 165502738 = 1 ∧ iter 140 1489524641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165502738 ↔ P 1489524641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 165502738 = iter 185 1489524641 := by
  decide +kernel
/-- Cell 7 at j = 2244: u = 35 + 2244*256 = 574499, B = 330911506, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 330911506 = 1 ∧ iter 122 2978203553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330911506 ↔ P 2978203553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33128516. -/
theorem cell7_meet : iter 16 330911506 = iter 16 2978203553 := by
  decide +kernel
/-- Cell 8 at j = 2244: u = 419 + 2244*512 = 1149347, B = 662023954, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 662023954 = 1 ∧ iter 112 5958215585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662023954 ↔ P 5958215585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 55, value 3783221. -/
theorem cell8_meet : iter 55 662023954 = iter 55 5958215585 := by
  decide +kernel
/-- Cell 9 at j = 2244: u = 675 + 2244*1024 = 2298531, B = 1323953938, arrivals 211/113. -/
theorem cell9_arrivals :
    iter 211 1323953938 = 1 ∧ iter 113 11915585441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1323953938 ↔ P 11915585441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 210, value 2. -/
theorem cell9_meet : iter 210 1323953938 = iter 210 11915585441 := by
  decide +kernel
/-- Cell 10 at j = 2244: u = 163 + 2244*2048 = 4595875, B = 2647224082, arrivals 190/190. -/
theorem cell10_arrivals :
    iter 190 2647224082 = 1 ∧ iter 190 23825016737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2647224082 ↔ P 23825016737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 93, value 191909. -/
theorem cell10_meet : iter 93 2647224082 = iter 93 23825016737 := by
  decide +kernel
/-- Cell 11 at j = 2244: u = 1187 + 2244*4096 = 9192611, B = 5294944018, arrivals 172/145. -/
theorem cell11_arrivals :
    iter 172 5294944018 = 1 ∧ iter 145 47654496161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5294944018 ↔ P 47654496161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5294944018 ≠ iter k 47654496161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2244: u = 7331 + 2244*8192 = 18390179, B = 10592743186, arrivals 192/146. -/
theorem cell12_arrivals :
    iter 192 10592743186 = 1 ∧ iter 146 95334688673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10592743186 ↔ P 95334688673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10592743186 = iter 191 95334688673 := by
  decide +kernel
/-- Cell 13 at j = 2244: u = 3235 + 2244*16384 = 36768931, B = 21178904338, arrivals 117/201. -/
theorem cell13_arrivals :
    iter 117 21178904338 = 1 ∧ iter 201 190610139041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21178904338 ↔ P 190610139041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21178904338 = iter 200 190610139041 := by
  decide +kernel
/-- Cell 14 at j = 2244: u = 11427 + 2244*32768 = 73542819, B = 42360663826, arrivals 118/137. -/
theorem cell14_arrivals :
    iter 118 42360663826 = 1 ∧ iter 137 381245974433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42360663826 ↔ P 381245974433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42360663826 ≠ iter k 381245974433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2244: u = 27811 + 2244*131072 = 294153379, B = 169432346386, arrivals 242/280. -/
theorem cell16_arrivals :
    iter 242 169432346386 = 1 ∧ iter 280 1524891117473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169432346386 ↔ P 1524891117473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 279, value 2. -/
theorem cell16_meet : iter 279 169432346386 = iter 279 1524891117473 := by
  decide +kernel
/-- Cell 17 at j = 2244: u = 224419 + 2244*262144 = 588475555, B = 338961919762, arrivals 197/224. -/
theorem cell17_arrivals :
    iter 197 338961919762 = 1 ∧ iter 224 3050657277857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338961919762 ↔ P 3050657277857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 338961919762 ≠ iter k 3050657277857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2244: u = 93347 + 2244*524288 = 1176595619, B = 677719076626, arrivals 282/282. -/
theorem cell18_arrivals :
    iter 282 677719076626 = 1 ∧ iter 282 6099471689633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677719076626 ↔ P 6099471689633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 67162214. -/
theorem cell18_meet : iter 45 677719076626 = iter 45 6099471689633 := by
  decide +kernel
/-- Cell 28 at j = 2244: u = 409824419 + 2244*452984832 = 1016907787427, B = 585738885558034, arrivals 260/260. -/
theorem cell28_arrivals :
    iter 260 585738885558034 = 1 ∧ iter 260 5271649970022305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585738885558034 ↔ P 5271649970022305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 18616993139. -/
theorem cell28_meet : iter 72 585738885558034 = iter 72 5271649970022305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2244: [0, 3, 4, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2585170 ≠ iter k 23266529 ∧
    iter k 20687122 ≠ iter k 186184097 ∧
    iter k 41372434 ≠ iter k 372351905 ∧
    iter k 5294944018 ≠ iter k 47654496161 ∧
    iter k 42360663826 ≠ iter k 381245974433 ∧
    iter k 338961919762 ≠ iter k 3050657277857 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2244
