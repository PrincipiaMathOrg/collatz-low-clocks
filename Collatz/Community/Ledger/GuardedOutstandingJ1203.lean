set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1203.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1203, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1203 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1203.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1203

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










/-- Cell 0 at j = 1203: u = 0 + 1203*2 = 2406, B = 1385938, arrivals 195/65. -/
theorem cell0_arrivals :
    iter 195 1385938 = 1 ∧ iter 65 12473441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1385938 ↔ P 12473441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 1385938 = iter 194 12473441 := by
  decide +kernel
/-- Cell 1 at j = 1203: u = 1 + 1203*4 = 4813, B = 2772370, arrivals 112/123. -/
theorem cell1_arrivals :
    iter 112 2772370 = 1 ∧ iter 123 24951329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2772370 ↔ P 24951329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2772370 ≠ iter k 24951329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1203: u = 7 + 1203*8 = 9631, B = 5547538, arrivals 97/67. -/
theorem cell2_arrivals :
    iter 97 5547538 = 1 ∧ iter 67 49927841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5547538 ↔ P 49927841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 5547538 = iter 96 49927841 := by
  decide +kernel
/-- Cell 3 at j = 1203: u = 11 + 1203*16 = 19259, B = 11093266, arrivals 98/198. -/
theorem cell3_arrivals :
    iter 98 11093266 = 1 ∧ iter 198 99839393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11093266 ↔ P 99839393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 11093266 = iter 197 99839393 := by
  decide +kernel
/-- Cell 4 at j = 1203: u = 19 + 1203*32 = 38515, B = 22184722, arrivals 126/96. -/
theorem cell4_arrivals :
    iter 126 22184722 = 1 ∧ iter 96 199662497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22184722 ↔ P 199662497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 22184722 = iter 125 199662497 := by
  decide +kernel
/-- Cell 5 at j = 1203: u = 3 + 1203*64 = 76995, B = 44349202, arrivals 200/200. -/
theorem cell5_arrivals :
    iter 200 44349202 = 1 ∧ iter 200 399142817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44349202 ↔ P 399142817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 22862. -/
theorem cell5_meet : iter 87 44349202 = iter 87 399142817 := by
  decide +kernel
/-- Cell 6 at j = 1203: u = 99 + 1203*128 = 154083, B = 88751890, arrivals 101/128. -/
theorem cell6_arrivals :
    iter 101 88751890 = 1 ∧ iter 128 798767009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88751890 ↔ P 798767009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 88751890 ≠ iter k 798767009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1203: u = 35 + 1203*256 = 308003, B = 177409810, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 177409810 = 1 ∧ iter 202 1596688289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177409810 ↔ P 1596688289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 59943422. -/
theorem cell7_meet : iter 19 177409810 = iter 19 1596688289 := by
  decide +kernel
/-- Cell 8 at j = 1203: u = 419 + 1203*512 = 616355, B = 355020562, arrivals 103/203. -/
theorem cell8_arrivals :
    iter 103 355020562 = 1 ∧ iter 203 3195185057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355020562 ↔ P 3195185057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 355020562 = iter 202 3195185057 := by
  decide +kernel
/-- Cell 9 at j = 1203: u = 675 + 1203*1024 = 1232547, B = 709947154, arrivals 66/104. -/
theorem cell9_arrivals :
    iter 66 709947154 = 1 ∧ iter 104 6389524385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709947154 ↔ P 6389524385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 709947154 = iter 103 6389524385 := by
  decide +kernel
/-- Cell 10 at j = 1203: u = 163 + 1203*2048 = 2463907, B = 1419210514, arrivals 132/132. -/
theorem cell10_arrivals :
    iter 132 1419210514 = 1 ∧ iter 132 12772894625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1419210514 ↔ P 12772894625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 93764. -/
theorem cell10_meet : iter 44 1419210514 = iter 44 12772894625 := by
  decide +kernel
/-- Cell 11 at j = 1203: u = 1187 + 1203*4096 = 4928675, B = 2838916882, arrivals 301/301. -/
theorem cell11_arrivals :
    iter 301 2838916882 = 1 ∧ iter 301 25550251937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2838916882 ↔ P 25550251937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 12167516. -/
theorem cell11_meet : iter 57 2838916882 = iter 57 25550251937 := by
  decide +kernel
/-- Cell 12 at j = 1203: u = 7331 + 1203*8192 = 9862307, B = 5680688914, arrivals 107/150. -/
theorem cell12_arrivals :
    iter 107 5680688914 = 1 ∧ iter 150 51126200225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5680688914 ↔ P 51126200225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5680688914 ≠ iter k 51126200225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1203: u = 3235 + 1203*16384 = 19713187, B = 11354795794, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 11354795794 = 1 ∧ iter 135 102193162145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11354795794 ↔ P 102193162145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 11279. -/
theorem cell13_meet : iter 77 11354795794 = iter 77 102193162145 := by
  decide +kernel
/-- Cell 14 at j = 1203: u = 11427 + 1203*32768 = 39431331, B = 22712446738, arrivals 136/182. -/
theorem cell14_arrivals :
    iter 136 22712446738 = 1 ∧ iter 182 204412020641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22712446738 ↔ P 204412020641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 22712446738 = iter 181 204412020641 := by
  decide +kernel
/-- Cell 16 at j = 1203: u = 27811 + 1203*131072 = 157707427, B = 90839478034, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 90839478034 = 1 ∧ iter 138 817555302305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90839478034 ↔ P 817555302305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 22786886. -/
theorem cell16_meet : iter 50 90839478034 = iter 50 817555302305 := by
  decide +kernel
/-- Cell 17 at j = 1203: u = 224419 + 1203*262144 = 315583651, B = 181776183058, arrivals 212/155. -/
theorem cell17_arrivals :
    iter 212 181776183058 = 1 ∧ iter 155 1635985647521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181776183058 ↔ P 1635985647521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 181776183058 ≠ iter k 1635985647521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1203: u = 93347 + 1203*524288 = 630811811, B = 363347603218, arrivals 213/205. -/
theorem cell18_arrivals :
    iter 213 363347603218 = 1 ∧ iter 205 3270128428961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363347603218 ↔ P 3270128428961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 363347603218 = iter 212 3270128428961 := by
  decide +kernel
/-- Cell 28 at j = 1203: u = 409824419 + 1203*452984832 = 545350577315, B = 314121932533522, arrivals 340/229. -/
theorem cell28_arrivals :
    iter 340 314121932533522 = 1 ∧ iter 229 2827097392801697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314121932533522 ↔ P 2827097392801697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 314121932533522 ≠ iter k 2827097392801697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1203: [1, 6, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2772370 ≠ iter k 24951329 ∧
    iter k 88751890 ≠ iter k 798767009 ∧
    iter k 5680688914 ≠ iter k 51126200225 ∧
    iter k 181776183058 ≠ iter k 1635985647521 ∧
    iter k 314121932533522 ≠ iter k 2827097392801697 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1203
