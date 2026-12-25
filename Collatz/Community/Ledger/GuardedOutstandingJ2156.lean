set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2156.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2156, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2156 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2156.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2156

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










/-- Cell 0 at j = 2156: u = 0 + 2156*2 = 4312, B = 2483794, arrivals 61/115. -/
theorem cell0_arrivals :
    iter 61 2483794 = 1 ∧ iter 115 22354145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2483794 ↔ P 22354145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2483794 = iter 114 22354145 := by
  decide +kernel
/-- Cell 1 at j = 2156: u = 1 + 2156*4 = 8625, B = 4968082, arrivals 62/181. -/
theorem cell1_arrivals :
    iter 62 4968082 = 1 ∧ iter 181 44712737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4968082 ↔ P 44712737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4968082 ≠ iter k 44712737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2156: u = 7 + 2156*8 = 17255, B = 9938962, arrivals 63/163. -/
theorem cell2_arrivals :
    iter 63 9938962 = 1 ∧ iter 163 89450657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9938962 ↔ P 89450657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 9938962 = iter 162 89450657 := by
  decide +kernel
/-- Cell 3 at j = 2156: u = 11 + 2156*16 = 34507, B = 19876114, arrivals 145/99. -/
theorem cell3_arrivals :
    iter 145 19876114 = 1 ∧ iter 99 178885025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19876114 ↔ P 178885025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 19876114 = iter 144 178885025 := by
  decide +kernel
/-- Cell 4 at j = 2156: u = 19 + 2156*32 = 69011, B = 39750418, arrivals 100/203. -/
theorem cell4_arrivals :
    iter 100 39750418 = 1 ∧ iter 203 357753761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39750418 ↔ P 357753761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39750418 ≠ iter k 357753761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2156: u = 3 + 2156*64 = 137987, B = 79480594, arrivals 158/112. -/
theorem cell5_arrivals :
    iter 158 79480594 = 1 ∧ iter 112 715325345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79480594 ↔ P 715325345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 79480594 = iter 157 715325345 := by
  decide +kernel
/-- Cell 6 at j = 2156: u = 99 + 2156*128 = 276067, B = 159014674, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 159014674 = 1 ∧ iter 148 1431132065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159014674 ↔ P 1431132065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 45333047. -/
theorem cell6_meet : iter 24 159014674 = iter 24 1431132065 := by
  decide +kernel
/-- Cell 7 at j = 2156: u = 35 + 2156*256 = 551971, B = 317935378, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 317935378 = 1 ∧ iter 187 2861418401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317935378 ↔ P 2861418401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31829438. -/
theorem cell7_meet : iter 16 317935378 = iter 16 2861418401 := by
  decide +kernel
/-- Cell 8 at j = 2156: u = 419 + 2156*512 = 1104291, B = 636071698, arrivals 161/123. -/
theorem cell8_arrivals :
    iter 161 636071698 = 1 ∧ iter 123 5724645281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636071698 ↔ P 5724645281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 636071698 = iter 160 5724645281 := by
  decide +kernel
/-- Cell 9 at j = 2156: u = 675 + 2156*1024 = 2208419, B = 1272049426, arrivals 105/132. -/
theorem cell9_arrivals :
    iter 105 1272049426 = 1 ∧ iter 132 11448444833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1272049426 ↔ P 11448444833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1272049426 ≠ iter k 11448444833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2156: u = 163 + 2156*2048 = 4415651, B = 2543415058, arrivals 71/163. -/
theorem cell10_arrivals :
    iter 71 2543415058 = 1 ∧ iter 163 22890735521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2543415058 ↔ P 22890735521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 2543415058 = iter 162 22890735521 := by
  decide +kernel
/-- Cell 11 at j = 2156: u = 1187 + 2156*4096 = 8832163, B = 5087325970, arrivals 191/191. -/
theorem cell11_arrivals :
    iter 191 5087325970 = 1 ∧ iter 191 45785933729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5087325970 ↔ P 45785933729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 161696. -/
theorem cell11_meet : iter 72 5087325970 = iter 72 45785933729 := by
  decide +kernel
/-- Cell 12 at j = 2156: u = 7331 + 2156*8192 = 17669283, B = 10177507090, arrivals 276/192. -/
theorem cell12_arrivals :
    iter 276 10177507090 = 1 ∧ iter 192 91597563809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10177507090 ↔ P 91597563809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 275, value 2. -/
theorem cell12_meet : iter 275 10177507090 = iter 275 91597563809 := by
  decide +kernel
/-- Cell 13 at j = 2156: u = 3235 + 2156*16384 = 35327139, B = 20348432146, arrivals 193/188. -/
theorem cell13_arrivals :
    iter 193 20348432146 = 1 ∧ iter 188 183135889313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20348432146 ↔ P 183135889313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20348432146 ≠ iter k 183135889313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2156: u = 11427 + 2156*32768 = 70659235, B = 40699719442, arrivals 194/194. -/
theorem cell14_arrivals :
    iter 194 40699719442 = 1 ∧ iter 194 366297474977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40699719442 ↔ P 366297474977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 108900650. -/
theorem cell14_meet : iter 45 40699719442 = iter 45 366297474977 := by
  decide +kernel
/-- Cell 16 at j = 2156: u = 27811 + 2156*131072 = 282619043, B = 162788568850, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 162788568850 = 1 ∧ iter 169 1465097119649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162788568850 ↔ P 1465097119649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 938. -/
theorem cell16_meet : iter 151 162788568850 = iter 151 1465097119649 := by
  decide +kernel
/-- Cell 17 at j = 2156: u = 224419 + 2156*262144 = 565406883, B = 325674364690, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 325674364690 = 1 ∧ iter 178 2931069282209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325674364690 ↔ P 2931069282209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 147, value 371. -/
theorem cell17_meet : iter 147 325674364690 = iter 147 2931069282209 := by
  decide +kernel
/-- Cell 18 at j = 2156: u = 93347 + 2156*524288 = 1130458275, B = 651143966482, arrivals 114/125. -/
theorem cell18_arrivals :
    iter 114 651143966482 = 1 ∧ iter 125 5860295698337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651143966482 ↔ P 5860295698337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 651143966482 ≠ iter k 5860295698337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2156: u = 409824419 + 2156*452984832 = 977045122211, B = 562777990393618, arrivals 176/230. -/
theorem cell28_arrivals :
    iter 176 562777990393618 = 1 ∧ iter 230 5065001913542561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562777990393618 ↔ P 5065001913542561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 562777990393618 = iter 229 5065001913542561 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2156: [1, 4, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4968082 ≠ iter k 44712737 ∧
    iter k 39750418 ≠ iter k 357753761 ∧
    iter k 1272049426 ≠ iter k 11448444833 ∧
    iter k 20348432146 ≠ iter k 183135889313 ∧
    iter k 651143966482 ≠ iter k 5860295698337 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2156
