set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3135.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3135, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3135 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3135.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3135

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










/-- Cell 0 at j = 3135: u = 0 + 3135*2 = 6270, B = 3611602, arrivals 63/152. -/
theorem cell0_arrivals :
    iter 63 3611602 = 1 ∧ iter 152 32504417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3611602 ↔ P 32504417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3611602 ≠ iter k 32504417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3135: u = 1 + 3135*4 = 12541, B = 7223698, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 7223698 = 1 ∧ iter 64 65013281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7223698 ↔ P 65013281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 57206. -/
theorem cell1_meet : iter 26 7223698 = iter 26 65013281 := by
  decide +kernel
/-- Cell 2 at j = 3135: u = 7 + 3135*8 = 25087, B = 14450194, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 14450194 = 1 ∧ iter 97 130051745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14450194 ↔ P 130051745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 173. -/
theorem cell2_meet : iter 75 14450194 = iter 75 130051745 := by
  decide +kernel
/-- Cell 3 at j = 3135: u = 11 + 3135*16 = 50171, B = 28898578, arrivals 98/163. -/
theorem cell3_arrivals :
    iter 98 28898578 = 1 ∧ iter 163 260087201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28898578 ↔ P 260087201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28898578 ≠ iter k 260087201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3135: u = 19 + 3135*32 = 100339, B = 57795346, arrivals 194/194. -/
theorem cell4_arrivals :
    iter 194 57795346 = 1 ∧ iter 194 520158113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57795346 ↔ P 520158113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 14141. -/
theorem cell4_meet : iter 96 57795346 = iter 96 520158113 := by
  decide +kernel
/-- Cell 5 at j = 3135: u = 3 + 3135*64 = 200643, B = 115570450, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 115570450 = 1 ∧ iter 157 1040134049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115570450 ↔ P 1040134049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 115570450 = iter 156 1040134049 := by
  decide +kernel
/-- Cell 6 at j = 3135: u = 99 + 3135*128 = 401379, B = 231194386, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 231194386 = 1 ∧ iter 158 2080749473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231194386 ↔ P 2080749473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 122195. -/
theorem cell6_meet : iter 41 231194386 = iter 41 2080749473 := by
  decide +kernel
/-- Cell 7 at j = 3135: u = 35 + 3135*256 = 802595, B = 462294802, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 462294802 = 1 ∧ iter 102 4160653217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462294802 ↔ P 4160653217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 104133782. -/
theorem cell7_meet : iter 18 462294802 = iter 18 4160653217 := by
  decide +kernel
/-- Cell 8 at j = 3135: u = 419 + 3135*512 = 1605539, B = 924790546, arrivals 244/198. -/
theorem cell8_arrivals :
    iter 244 924790546 = 1 ∧ iter 198 8323114913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924790546 ↔ P 8323114913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 243, value 2. -/
theorem cell8_meet : iter 243 924790546 = iter 243 8323114913 := by
  decide +kernel
/-- Cell 9 at j = 3135: u = 675 + 3135*1024 = 3210915, B = 1849487122, arrivals 142/245. -/
theorem cell9_arrivals :
    iter 142 1849487122 = 1 ∧ iter 245 16645384097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1849487122 ↔ P 16645384097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1849487122 ≠ iter k 16645384097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3135: u = 163 + 3135*2048 = 6420643, B = 3698290450, arrivals 124/189. -/
theorem cell10_arrivals :
    iter 124 3698290450 = 1 ∧ iter 189 33284614049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3698290450 ↔ P 33284614049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3698290450 ≠ iter k 33284614049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3135: u = 1187 + 3135*4096 = 12842147, B = 7397076754, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7397076754 = 1 ∧ iter 163 66573690785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7397076754 ↔ P 66573690785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 97, value 47. -/
theorem cell11_meet : iter 97 7397076754 = iter 97 66573690785 := by
  decide +kernel
/-- Cell 12 at j = 3135: u = 7331 + 3135*8192 = 25689251, B = 14797008658, arrivals 107/145. -/
theorem cell12_arrivals :
    iter 107 14797008658 = 1 ∧ iter 145 133173077921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14797008658 ↔ P 133173077921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 14797008658 = iter 144 133173077921 := by
  decide +kernel
/-- Cell 13 at j = 3135: u = 3235 + 3135*16384 = 51367075, B = 29587435282, arrivals 184/249. -/
theorem cell13_arrivals :
    iter 184 29587435282 = 1 ∧ iter 249 266286917537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29587435282 ↔ P 266286917537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29587435282 ≠ iter k 266286917537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3135: u = 11427 + 3135*32768 = 102739107, B = 59177725714, arrivals 177/185. -/
theorem cell14_arrivals :
    iter 177 59177725714 = 1 ∧ iter 185 532599531425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59177725714 ↔ P 532599531425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 59177725714 = iter 184 532599531425 := by
  decide +kernel
/-- Cell 16 at j = 3135: u = 27811 + 3135*131072 = 410938531, B = 236700593938, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 236700593938 = 1 ∧ iter 168 2130305345441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236700593938 ↔ P 2130305345441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 10425386. -/
theorem cell16_meet : iter 43 236700593938 = iter 43 2130305345441 := by
  decide +kernel
/-- Cell 17 at j = 3135: u = 224419 + 3135*262144 = 822045859, B = 473498414866, arrivals 169/196. -/
theorem cell17_arrivals :
    iter 169 473498414866 = 1 ∧ iter 196 4261485733793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473498414866 ↔ P 4261485733793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 473498414866 ≠ iter k 4261485733793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3135: u = 93347 + 3135*524288 = 1643736227, B = 946792066834, arrivals 181/189. -/
theorem cell18_arrivals :
    iter 181 946792066834 = 1 ∧ iter 189 8521128601505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946792066834 ↔ P 8521128601505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 946792066834 = iter 188 8521128601505 := by
  decide +kernel
/-- Cell 28 at j = 3135: u = 409824419 + 3135*452984832 = 1420517272739, B = 818217949097746, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 818217949097746 = 1 ∧ iter 259 7363961541879713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818217949097746 ↔ P 7363961541879713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 72076181357. -/
theorem cell28_meet : iter 42 818217949097746 = iter 42 7363961541879713 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3135: [0, 3, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3611602 ≠ iter k 32504417 ∧
    iter k 28898578 ≠ iter k 260087201 ∧
    iter k 1849487122 ≠ iter k 16645384097 ∧
    iter k 3698290450 ≠ iter k 33284614049 ∧
    iter k 29587435282 ≠ iter k 266286917537 ∧
    iter k 473498414866 ≠ iter k 4261485733793 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3135
