set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3982.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3982, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3982 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3982.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3982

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










/-- Cell 0 at j = 3982: u = 0 + 3982*2 = 7964, B = 4587346, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4587346 = 1 ∧ iter 81 41286113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4587346 ↔ P 41286113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 413795. -/
theorem cell0_meet : iter 32 4587346 = iter 32 41286113 := by
  decide +kernel
/-- Cell 1 at j = 3982: u = 1 + 3982*4 = 15929, B = 9175186, arrivals 82/166. -/
theorem cell1_arrivals :
    iter 82 9175186 = 1 ∧ iter 166 82576673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9175186 ↔ P 82576673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9175186 = iter 165 82576673 := by
  decide +kernel
/-- Cell 2 at j = 3982: u = 7 + 3982*8 = 31863, B = 18353170, arrivals 232/129. -/
theorem cell2_arrivals :
    iter 232 18353170 = 1 ∧ iter 129 165178529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18353170 ↔ P 165178529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18353170 ≠ iter k 165178529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3982: u = 11 + 3982*16 = 63723, B = 36704530, arrivals 95/130. -/
theorem cell3_arrivals :
    iter 95 36704530 = 1 ∧ iter 130 330340769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36704530 ↔ P 330340769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36704530 ≠ iter k 330340769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3982: u = 19 + 3982*32 = 127443, B = 73407250, arrivals 131/77. -/
theorem cell4_arrivals :
    iter 131 73407250 = 1 ∧ iter 77 660665249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73407250 ↔ P 660665249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 73407250 = iter 130 660665249 := by
  decide +kernel
/-- Cell 5 at j = 3982: u = 3 + 3982*64 = 254851, B = 146794258, arrivals 62/62. -/
theorem cell5_arrivals :
    iter 62 146794258 = 1 ∧ iter 62 1321148321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146794258 ↔ P 1321148321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 183908. -/
theorem cell5_meet : iter 35 146794258 = iter 35 1321148321 := by
  decide +kernel
/-- Cell 6 at j = 3982: u = 99 + 3982*128 = 509795, B = 293642002, arrivals 236/247. -/
theorem cell6_arrivals :
    iter 236 293642002 = 1 ∧ iter 247 2642778017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293642002 ↔ P 2642778017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 293642002 ≠ iter k 2642778017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3982: u = 35 + 3982*256 = 1019427, B = 587190034, arrivals 134/99. -/
theorem cell7_arrivals :
    iter 134 587190034 = 1 ∧ iter 99 5284710305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587190034 ↔ P 5284710305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 587190034 ≠ iter k 5284710305 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3982: u = 419 + 3982*512 = 2039203, B = 1174581010, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1174581010 = 1 ∧ iter 154 10571229089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174581010 ↔ P 10571229089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 132289571. -/
theorem cell8_meet : iter 19 1174581010 = iter 19 10571229089 := by
  decide +kernel
/-- Cell 9 at j = 3982: u = 675 + 3982*1024 = 4078243, B = 2349068050, arrivals 212/212. -/
theorem cell9_arrivals :
    iter 212 2349068050 = 1 ∧ iter 212 21141612449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2349068050 ↔ P 21141612449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 41855573. -/
theorem cell9_meet : iter 28 2349068050 = iter 28 21141612449 := by
  decide +kernel
/-- Cell 10 at j = 3982: u = 163 + 3982*2048 = 8155299, B = 4697452306, arrivals 67/156. -/
theorem cell10_arrivals :
    iter 67 4697452306 = 1 ∧ iter 156 42277070753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4697452306 ↔ P 42277070753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4697452306 ≠ iter k 42277070753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3982: u = 1187 + 3982*4096 = 16311459, B = 9395400466, arrivals 138/176. -/
theorem cell11_arrivals :
    iter 138 9395400466 = 1 ∧ iter 176 84558604193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9395400466 ↔ P 84558604193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9395400466 = iter 175 84558604193 := by
  decide +kernel
/-- Cell 12 at j = 3982: u = 7331 + 3982*8192 = 32627875, B = 18793656082, arrivals 242/104. -/
theorem cell12_arrivals :
    iter 242 18793656082 = 1 ∧ iter 104 169142904737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18793656082 ↔ P 169142904737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 18793656082 = iter 241 169142904737 := by
  decide +kernel
/-- Cell 13 at j = 3982: u = 3235 + 3982*16384 = 65244323, B = 37580730130, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 37580730130 = 1 ∧ iter 140 338226571169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37580730130 ↔ P 338226571169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 125, value 38. -/
theorem cell13_meet : iter 125 37580730130 = iter 125 338226571169 := by
  decide +kernel
/-- Cell 14 at j = 3982: u = 11427 + 3982*32768 = 130493603, B = 75164315410, arrivals 160/198. -/
theorem cell14_arrivals :
    iter 160 75164315410 = 1 ∧ iter 198 676478838689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75164315410 ↔ P 676478838689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 75164315410 = iter 197 676478838689 := by
  decide +kernel
/-- Cell 16 at j = 3982: u = 27811 + 3982*131072 = 521956515, B = 300646952722, arrivals 105/246. -/
theorem cell16_arrivals :
    iter 105 300646952722 = 1 ∧ iter 246 2705822574497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300646952722 ↔ P 2705822574497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 300646952722 ≠ iter k 2705822574497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3982: u = 224419 + 3982*262144 = 1044081827, B = 601391132434, arrivals 163/220. -/
theorem cell17_arrivals :
    iter 163 601391132434 = 1 ∧ iter 220 5412520191905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601391132434 ↔ P 5412520191905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 601391132434 ≠ iter k 5412520191905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3982: u = 93347 + 3982*524288 = 2087808163, B = 1202577501970, arrivals 145/248. -/
theorem cell18_arrivals :
    iter 145 1202577501970 = 1 ∧ iter 248 10823197517729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202577501970 ↔ P 10823197517729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1202577501970 ≠ iter k 10823197517729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3982: u = 409824419 + 3982*452984832 = 1804195425443, B = 1039216565055250, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1039216565055250 = 1 ∧ iter 253 9352949085497249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039216565055250 ↔ P 9352949085497249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 130342604609. -/
theorem cell28_meet : iter 51 1039216565055250 = iter 51 9352949085497249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3982: [2, 3, 6, 7, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18353170 ≠ iter k 165178529 ∧
    iter k 36704530 ≠ iter k 330340769 ∧
    iter k 293642002 ≠ iter k 2642778017 ∧
    iter k 587190034 ≠ iter k 5284710305 ∧
    iter k 4697452306 ≠ iter k 42277070753 ∧
    iter k 300646952722 ≠ iter k 2705822574497 ∧
    iter k 601391132434 ≠ iter k 5412520191905 ∧
    iter k 1202577501970 ≠ iter k 10823197517729 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3982
