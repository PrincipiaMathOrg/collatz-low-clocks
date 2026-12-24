set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1196.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1196, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1196 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1196.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1196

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










/-- Cell 0 at j = 1196: u = 0 + 1196*2 = 2392, B = 1377874, arrivals 73/168. -/
theorem cell0_arrivals :
    iter 73 1377874 = 1 ∧ iter 168 12400865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1377874 ↔ P 12400865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1377874 ≠ iter k 12400865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1196: u = 1 + 1196*4 = 4785, B = 2756242, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2756242 = 1 ∧ iter 77 24806177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2756242 ↔ P 24806177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 7877. -/
theorem cell1_meet : iter 56 2756242 = iter 56 24806177 := by
  decide +kernel
/-- Cell 2 at j = 1196: u = 7 + 1196*8 = 9575, B = 5515282, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 5515282 = 1 ∧ iter 113 49637537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5515282 ↔ P 49637537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 3503. -/
theorem cell2_meet : iter 55 5515282 = iter 55 49637537 := by
  decide +kernel
/-- Cell 3 at j = 1196: u = 11 + 1196*16 = 19147, B = 11028754, arrivals 114/152. -/
theorem cell3_arrivals :
    iter 114 11028754 = 1 ∧ iter 152 99258785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11028754 ↔ P 99258785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 11028754 = iter 151 99258785 := by
  decide +kernel
/-- Cell 4 at j = 1196: u = 19 + 1196*32 = 38291, B = 22055698, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 22055698 = 1 ∧ iter 115 198501281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22055698 ↔ P 198501281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 698645. -/
theorem cell4_meet : iter 24 22055698 = iter 24 198501281 := by
  decide +kernel
/-- Cell 5 at j = 1196: u = 3 + 1196*64 = 76547, B = 44091154, arrivals 116/173. -/
theorem cell5_arrivals :
    iter 116 44091154 = 1 ∧ iter 173 396820385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44091154 ↔ P 396820385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44091154 ≠ iter k 396820385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1196: u = 99 + 1196*128 = 153187, B = 88235794, arrivals 79/155. -/
theorem cell6_arrivals :
    iter 79 88235794 = 1 ∧ iter 155 794122145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88235794 ↔ P 794122145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 88235794 = iter 154 794122145 := by
  decide +kernel
/-- Cell 7 at j = 1196: u = 35 + 1196*256 = 306211, B = 176377618, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 176377618 = 1 ∧ iter 137 1587398561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176377618 ↔ P 1587398561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17657678. -/
theorem cell7_meet : iter 16 176377618 = iter 16 1587398561 := by
  decide +kernel
/-- Cell 8 at j = 1196: u = 419 + 1196*512 = 612771, B = 352956178, arrivals 157/84. -/
theorem cell8_arrivals :
    iter 157 352956178 = 1 ∧ iter 84 3176605601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352956178 ↔ P 3176605601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 352956178 ≠ iter k 3176605601 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1196: u = 675 + 1196*1024 = 1225379, B = 705818386, arrivals 85/120. -/
theorem cell9_arrivals :
    iter 85 705818386 = 1 ∧ iter 120 6352365473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705818386 ↔ P 6352365473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 705818386 ≠ iter k 6352365473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1196: u = 163 + 1196*2048 = 2449571, B = 1410952978, arrivals 186/121. -/
theorem cell10_arrivals :
    iter 186 1410952978 = 1 ∧ iter 121 12698576801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1410952978 ↔ P 12698576801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1410952978 ≠ iter k 12698576801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1196: u = 1187 + 1196*4096 = 4900003, B = 2822401810, arrivals 149/206. -/
theorem cell11_arrivals :
    iter 149 2822401810 = 1 ∧ iter 206 25401616289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2822401810 ↔ P 25401616289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2822401810 ≠ iter k 25401616289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1196: u = 7331 + 1196*8192 = 9804963, B = 5647658770, arrivals 123/180. -/
theorem cell12_arrivals :
    iter 123 5647658770 = 1 ∧ iter 180 50828928929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5647658770 ↔ P 50828928929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5647658770 ≠ iter k 50828928929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1196: u = 3235 + 1196*16384 = 19598499, B = 11288735506, arrivals 227/200. -/
theorem cell13_arrivals :
    iter 227 11288735506 = 1 ∧ iter 200 101598619553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11288735506 ↔ P 101598619553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11288735506 ≠ iter k 101598619553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1196: u = 11427 + 1196*32768 = 39201955, B = 22580326162, arrivals 152/190. -/
theorem cell14_arrivals :
    iter 152 22580326162 = 1 ∧ iter 190 203222935457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22580326162 ↔ P 203222935457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 22580326162 = iter 189 203222935457 := by
  decide +kernel
/-- Cell 16 at j = 1196: u = 27811 + 1196*131072 = 156789923, B = 90310995730, arrivals 127/211. -/
theorem cell16_arrivals :
    iter 127 90310995730 = 1 ∧ iter 211 812798961569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90310995730 ↔ P 812798961569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 90310995730 = iter 210 812798961569 := by
  decide +kernel
/-- Cell 17 at j = 1196: u = 224419 + 1196*262144 = 313748643, B = 180719218450, arrivals 147/231. -/
theorem cell17_arrivals :
    iter 147 180719218450 = 1 ∧ iter 231 1626472966049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180719218450 ↔ P 1626472966049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 180719218450 = iter 230 1626472966049 := by
  decide +kernel
/-- Cell 18 at j = 1196: u = 93347 + 1196*524288 = 627141795, B = 361233674002, arrivals 278/232. -/
theorem cell18_arrivals :
    iter 278 361233674002 = 1 ∧ iter 232 3251103066017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361233674002 ↔ P 3251103066017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 277, value 2. -/
theorem cell18_meet : iter 277 361233674002 = iter 277 3251103066017 := by
  decide +kernel
/-- Cell 28 at j = 1196: u = 409824419 + 1196*452984832 = 542179683491, B = 312295497690898, arrivals 229/191. -/
theorem cell28_arrivals :
    iter 229 312295497690898 = 1 ∧ iter 191 2810659479218081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312295497690898 ↔ P 2810659479218081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 312295497690898 = iter 228 2810659479218081 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1196: [0, 5, 8, 9, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1377874 ≠ iter k 12400865 ∧
    iter k 44091154 ≠ iter k 396820385 ∧
    iter k 352956178 ≠ iter k 3176605601 ∧
    iter k 705818386 ≠ iter k 6352365473 ∧
    iter k 1410952978 ≠ iter k 12698576801 ∧
    iter k 2822401810 ≠ iter k 25401616289 ∧
    iter k 5647658770 ≠ iter k 50828928929 ∧
    iter k 11288735506 ≠ iter k 101598619553 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1196
