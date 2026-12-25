set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2744.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2744, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2744 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2744.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2744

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










/-- Cell 0 at j = 2744: u = 0 + 2744*2 = 5488, B = 3161170, arrivals 166/101. -/
theorem cell0_arrivals :
    iter 166 3161170 = 1 ∧ iter 101 28450529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3161170 ↔ P 28450529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3161170 ≠ iter k 28450529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2744: u = 1 + 2744*4 = 10977, B = 6322834, arrivals 91/72. -/
theorem cell1_arrivals :
    iter 91 6322834 = 1 ∧ iter 72 56905505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6322834 ↔ P 56905505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6322834 ≠ iter k 56905505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2744: u = 7 + 2744*8 = 21959, B = 12648466, arrivals 73/203. -/
theorem cell2_arrivals :
    iter 73 12648466 = 1 ∧ iter 203 113836193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12648466 ↔ P 113836193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 12648466 = iter 202 113836193 := by
  decide +kernel
/-- Cell 3 at j = 2744: u = 11 + 2744*16 = 43915, B = 25295122, arrivals 88/215. -/
theorem cell3_arrivals :
    iter 88 25295122 = 1 ∧ iter 215 227656097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25295122 ↔ P 227656097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25295122 ≠ iter k 227656097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2744: u = 19 + 2744*32 = 87827, B = 50588434, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 50588434 = 1 ∧ iter 105 455295905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50588434 ↔ P 455295905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 35651. -/
theorem cell4_meet : iter 39 50588434 = iter 39 455295905 := by
  decide +kernel
/-- Cell 5 at j = 2744: u = 3 + 2744*64 = 175619, B = 101156626, arrivals 179/90. -/
theorem cell5_arrivals :
    iter 179 101156626 = 1 ∧ iter 90 910409633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101156626 ↔ P 910409633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101156626 ≠ iter k 910409633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2744: u = 99 + 2744*128 = 351331, B = 202366738, arrivals 91/218. -/
theorem cell6_arrivals :
    iter 91 202366738 = 1 ∧ iter 218 1821300641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202366738 ↔ P 1821300641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 202366738 ≠ iter k 1821300641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2744: u = 35 + 2744*256 = 702499, B = 404639506, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 404639506 = 1 ∧ iter 108 3641755553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404639506 ↔ P 3641755553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40509641. -/
theorem cell7_meet : iter 16 404639506 = iter 16 3641755553 := by
  decide +kernel
/-- Cell 8 at j = 2744: u = 419 + 2744*512 = 1405347, B = 809479954, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 809479954 = 1 ∧ iter 155 7285319585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809479954 ↔ P 7285319585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 60779549. -/
theorem cell8_meet : iter 18 809479954 = iter 18 7285319585 := by
  decide +kernel
/-- Cell 9 at j = 2744: u = 675 + 2744*1024 = 2810531, B = 1618865938, arrivals 148/221. -/
theorem cell9_arrivals :
    iter 148 1618865938 = 1 ∧ iter 221 14569793441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1618865938 ↔ P 14569793441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1618865938 ≠ iter k 14569793441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2744: u = 163 + 2744*2048 = 5619875, B = 3237048082, arrivals 81/195. -/
theorem cell10_arrivals :
    iter 81 3237048082 = 1 ∧ iter 195 29133432737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3237048082 ↔ P 29133432737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3237048082 = iter 194 29133432737 := by
  decide +kernel
/-- Cell 11 at j = 2744: u = 1187 + 2744*4096 = 11240611, B = 6474592018, arrivals 158/96. -/
theorem cell11_arrivals :
    iter 158 6474592018 = 1 ∧ iter 96 58271328161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6474592018 ↔ P 58271328161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 6474592018 = iter 157 58271328161 := by
  decide +kernel
/-- Cell 12 at j = 2744: u = 7331 + 2744*8192 = 22486179, B = 12952039186, arrivals 121/159. -/
theorem cell12_arrivals :
    iter 121 12952039186 = 1 ∧ iter 159 116568352673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12952039186 ↔ P 116568352673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 12952039186 = iter 158 116568352673 := by
  decide +kernel
/-- Cell 13 at j = 2744: u = 3235 + 2744*16384 = 44960931, B = 25897496338, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 25897496338 = 1 ∧ iter 133 233077467041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25897496338 ↔ P 233077467041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 46196129. -/
theorem cell13_meet : iter 44 25897496338 = iter 44 233077467041 := by
  decide +kernel
/-- Cell 14 at j = 2744: u = 11427 + 2744*32768 = 89926819, B = 51797847826, arrivals 161/283. -/
theorem cell14_arrivals :
    iter 161 51797847826 = 1 ∧ iter 283 466180630433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51797847826 ↔ P 466180630433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 282, value 2. -/
theorem cell14_meet : iter 282 51797847826 = iter 282 466180630433 := by
  decide +kernel
/-- Cell 16 at j = 2744: u = 27811 + 2744*131072 = 359689379, B = 207181082386, arrivals 152/182. -/
theorem cell16_arrivals :
    iter 152 207181082386 = 1 ∧ iter 182 1864629741473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207181082386 ↔ P 1864629741473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 207181082386 = iter 181 1864629741473 := by
  decide +kernel
/-- Cell 17 at j = 2744: u = 224419 + 2744*262144 = 719547555, B = 414459391762, arrivals 156/172. -/
theorem cell17_arrivals :
    iter 156 414459391762 = 1 ∧ iter 172 3730134525857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414459391762 ↔ P 3730134525857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 414459391762 = iter 171 3730134525857 := by
  decide +kernel
/-- Cell 18 at j = 2744: u = 93347 + 2744*524288 = 1438739619, B = 828714020626, arrivals 192/219. -/
theorem cell18_arrivals :
    iter 192 828714020626 = 1 ∧ iter 219 7458426185633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828714020626 ↔ P 7458426185633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 828714020626 ≠ iter k 7458426185633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2744: u = 409824419 + 2744*452984832 = 1243400203427, B = 716198517174034, arrivals 162/192. -/
theorem cell28_arrivals :
    iter 162 716198517174034 = 1 ∧ iter 192 6445786654566305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716198517174034 ↔ P 6445786654566305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 191, value 2. -/
theorem cell28_meet : iter 191 716198517174034 = iter 191 6445786654566305 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2744: [0, 1, 3, 5, 6, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3161170 ≠ iter k 28450529 ∧
    iter k 6322834 ≠ iter k 56905505 ∧
    iter k 25295122 ≠ iter k 227656097 ∧
    iter k 101156626 ≠ iter k 910409633 ∧
    iter k 202366738 ≠ iter k 1821300641 ∧
    iter k 1618865938 ≠ iter k 14569793441 ∧
    iter k 828714020626 ≠ iter k 7458426185633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2744
