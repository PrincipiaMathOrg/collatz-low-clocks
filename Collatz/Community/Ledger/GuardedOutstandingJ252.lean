set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 252.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 252, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 252 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 252.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ252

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










/-- Cell 0 at j = 252: u = 0 + 252*2 = 504, B = 290386, arrivals 66/131. -/
theorem cell0_arrivals :
    iter 66 290386 = 1 ∧ iter 131 2613473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290386 ↔ P 2613473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 290386 ≠ iter k 2613473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 252: u = 1 + 252*4 = 1009, B = 581266, arrivals 143/59. -/
theorem cell1_arrivals :
    iter 143 581266 = 1 ∧ iter 59 5231393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581266 ↔ P 5231393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 581266 = iter 142 5231393 := by
  decide +kernel
/-- Cell 2 at j = 252: u = 7 + 252*8 = 2023, B = 1165330, arrivals 79/163. -/
theorem cell2_arrivals :
    iter 79 1165330 = 1 ∧ iter 163 10487969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165330 ↔ P 10487969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 1165330 = iter 162 10487969 := by
  decide +kernel
/-- Cell 3 at j = 252: u = 11 + 252*16 = 4043, B = 2328850, arrivals 145/210. -/
theorem cell3_arrivals :
    iter 145 2328850 = 1 ∧ iter 210 20959649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2328850 ↔ P 20959649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2328850 ≠ iter k 20959649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 252: u = 19 + 252*32 = 8083, B = 4655890, arrivals 62/108. -/
theorem cell4_arrivals :
    iter 62 4655890 = 1 ∧ iter 108 41903009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4655890 ↔ P 41903009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 4655890 = iter 107 41903009 := by
  decide +kernel
/-- Cell 5 at j = 252: u = 3 + 252*64 = 16131, B = 9291538, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 9291538 = 1 ∧ iter 109 83623841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9291538 ↔ P 83623841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 745004. -/
theorem cell5_meet : iter 29 9291538 = iter 29 83623841 := by
  decide +kernel
/-- Cell 6 at j = 252: u = 99 + 252*128 = 32355, B = 18636562, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 18636562 = 1 ∧ iter 121 167729057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18636562 ↔ P 167729057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 590339. -/
theorem cell6_meet : iter 24 18636562 = iter 24 167729057 := by
  decide +kernel
/-- Cell 7 at j = 252: u = 35 + 252*256 = 64547, B = 37179154, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 37179154 = 1 ∧ iter 76 334612385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37179154 ↔ P 334612385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3722114. -/
theorem cell7_meet : iter 16 37179154 = iter 16 334612385 := by
  decide +kernel
/-- Cell 8 at j = 252: u = 419 + 252*512 = 129443, B = 74559250, arrivals 196/123. -/
theorem cell8_arrivals :
    iter 196 74559250 = 1 ∧ iter 123 671033249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74559250 ↔ P 671033249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 74559250 ≠ iter k 671033249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 252: u = 675 + 252*1024 = 258723, B = 149024530, arrivals 113/216. -/
theorem cell9_arrivals :
    iter 113 149024530 = 1 ∧ iter 216 1341220769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149024530 ↔ P 1341220769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 149024530 ≠ iter k 1341220769 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 252: u = 163 + 252*2048 = 516259, B = 297365266, arrivals 79/171. -/
theorem cell10_arrivals :
    iter 79 297365266 = 1 ∧ iter 171 2676287393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297365266 ↔ P 2676287393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 297365266 = iter 170 2676287393 := by
  decide +kernel
/-- Cell 11 at j = 252: u = 1187 + 252*4096 = 1033379, B = 595226386, arrivals 80/172. -/
theorem cell11_arrivals :
    iter 80 595226386 = 1 ∧ iter 172 5357037473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595226386 ↔ P 5357037473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 595226386 = iter 171 5357037473 := by
  decide +kernel
/-- Cell 12 at j = 252: u = 7331 + 252*8192 = 2071715, B = 1193307922, arrivals 173/238. -/
theorem cell12_arrivals :
    iter 173 1193307922 = 1 ∧ iter 238 10739771297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193307922 ↔ P 10739771297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1193307922 ≠ iter k 10739771297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 252: u = 3235 + 252*16384 = 4132003, B = 2380033810, arrivals 193/193. -/
theorem cell13_arrivals :
    iter 193 2380033810 = 1 ∧ iter 193 21420304289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2380033810 ↔ P 21420304289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 171943580. -/
theorem cell13_meet : iter 45 2380033810 = iter 45 21420304289 := by
  decide +kernel
/-- Cell 14 at j = 252: u = 11427 + 252*32768 = 8268963, B = 4762922770, arrivals 221/221. -/
theorem cell14_arrivals :
    iter 221 4762922770 = 1 ∧ iter 221 42866304929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4762922770 ↔ P 42866304929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 20. -/
theorem cell14_meet : iter 215 4762922770 = iter 215 42866304929 := by
  decide +kernel
/-- Cell 16 at j = 252: u = 27811 + 252*131072 = 33057955, B = 19041382162, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 19041382162 = 1 ∧ iter 120 171372439457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19041382162 ↔ P 171372439457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 63614693. -/
theorem cell16_meet : iter 32 19041382162 = iter 32 171372439457 := by
  decide +kernel
/-- Cell 17 at j = 252: u = 224419 + 252*262144 = 66284707, B = 38179991314, arrivals 205/121. -/
theorem cell17_arrivals :
    iter 205 38179991314 = 1 ∧ iter 121 343619921825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38179991314 ↔ P 343619921825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 38179991314 = iter 204 343619921825 := by
  decide +kernel
/-- Cell 18 at j = 252: u = 93347 + 252*524288 = 132213923, B = 76155219730, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 76155219730 = 1 ∧ iter 187 685396977569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76155219730 ↔ P 685396977569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 849998. -/
theorem cell18_meet : iter 64 76155219730 = iter 64 685396977569 := by
  decide +kernel
/-- Cell 28 at j = 252: u = 409824419 + 252*452984832 = 114562002083, B = 65987713199890, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 65987713199890 = 1 ∧ iter 184 593889418799009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65987713199890 ↔ P 593889418799009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 23251224881. -/
theorem cell28_meet : iter 40 65987713199890 = iter 40 593889418799009 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 252: [0, 3, 8, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 290386 ≠ iter k 2613473 ∧
    iter k 2328850 ≠ iter k 20959649 ∧
    iter k 74559250 ≠ iter k 671033249 ∧
    iter k 149024530 ≠ iter k 1341220769 ∧
    iter k 1193307922 ≠ iter k 10739771297 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ252
