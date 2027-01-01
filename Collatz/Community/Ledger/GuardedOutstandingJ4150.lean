set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4150.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4150, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4150 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4150.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4150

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










/-- Cell 0 at j = 4150: u = 0 + 4150*2 = 8300, B = 4780882, arrivals 154/127. -/
theorem cell0_arrivals :
    iter 154 4780882 = 1 ∧ iter 127 43027937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4780882 ↔ P 43027937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4780882 ≠ iter k 43027937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4150: u = 1 + 4150*4 = 16601, B = 9562258, arrivals 71/128. -/
theorem cell1_arrivals :
    iter 71 9562258 = 1 ∧ iter 128 86060321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9562258 ↔ P 86060321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9562258 ≠ iter k 86060321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4150: u = 7 + 4150*8 = 33207, B = 19127314, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 19127314 = 1 ∧ iter 99 172145825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19127314 ↔ P 172145825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 62, value 7688. -/
theorem cell2_meet : iter 62 19127314 = iter 62 172145825 := by
  decide +kernel
/-- Cell 3 at j = 4150: u = 11 + 4150*16 = 66411, B = 38252818, arrivals 157/119. -/
theorem cell3_arrivals :
    iter 157 38252818 = 1 ∧ iter 119 344275361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38252818 ↔ P 344275361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 38252818 = iter 156 344275361 := by
  decide +kernel
/-- Cell 4 at j = 4150: u = 19 + 4150*32 = 132819, B = 76503826, arrivals 158/158. -/
theorem cell4_arrivals :
    iter 158 76503826 = 1 ∧ iter 158 688534433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76503826 ↔ P 688534433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 383384. -/
theorem cell4_meet : iter 33 76503826 = iter 33 688534433 := by
  decide +kernel
/-- Cell 5 at j = 4150: u = 3 + 4150*64 = 265603, B = 152987410, arrivals 159/121. -/
theorem cell5_arrivals :
    iter 159 152987410 = 1 ∧ iter 121 1376886689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152987410 ↔ P 1376886689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 152987410 = iter 158 1376886689 := by
  decide +kernel
/-- Cell 6 at j = 4150: u = 99 + 4150*128 = 531299, B = 306028306, arrivals 133/179. -/
theorem cell6_arrivals :
    iter 133 306028306 = 1 ∧ iter 179 2754254753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306028306 ↔ P 2754254753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 306028306 = iter 178 2754254753 := by
  decide +kernel
/-- Cell 7 at j = 4150: u = 35 + 4150*256 = 1062435, B = 611962642, arrivals 180/134. -/
theorem cell7_arrivals :
    iter 180 611962642 = 1 ∧ iter 134 5507663777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611962642 ↔ P 5507663777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 611962642 = iter 179 5507663777 := by
  decide +kernel
/-- Cell 8 at j = 4150: u = 419 + 4150*512 = 2125219, B = 1224126226, arrivals 219/157. -/
theorem cell8_arrivals :
    iter 219 1224126226 = 1 ∧ iter 157 11017136033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224126226 ↔ P 11017136033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1224126226 = iter 218 11017136033 := by
  decide +kernel
/-- Cell 9 at j = 4150: u = 675 + 4150*1024 = 4250275, B = 2448158482, arrivals 106/228. -/
theorem cell9_arrivals :
    iter 106 2448158482 = 1 ∧ iter 228 22033426337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2448158482 ↔ P 22033426337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 227, value 2. -/
theorem cell9_meet : iter 227 2448158482 = iter 227 22033426337 := by
  decide +kernel
/-- Cell 10 at j = 4150: u = 163 + 4150*2048 = 8499363, B = 4895633170, arrivals 164/221. -/
theorem cell10_arrivals :
    iter 164 4895633170 = 1 ∧ iter 221 44060698529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4895633170 ↔ P 44060698529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4895633170 ≠ iter k 44060698529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4150: u = 1187 + 4150*4096 = 16999587, B = 9791762194, arrivals 249/249. -/
theorem cell11_arrivals :
    iter 249 9791762194 = 1 ∧ iter 249 88125859745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9791762194 ↔ P 88125859745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 43617278. -/
theorem cell11_meet : iter 30 9791762194 = iter 30 88125859745 := by
  decide +kernel
/-- Cell 12 at j = 4150: u = 7331 + 4150*8192 = 34004131, B = 19586379538, arrivals 109/231. -/
theorem cell12_arrivals :
    iter 109 19586379538 = 1 ∧ iter 231 176277415841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19586379538 ↔ P 176277415841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 19586379538 = iter 230 176277415841 := by
  decide +kernel
/-- Cell 13 at j = 4150: u = 3235 + 4150*16384 = 67996835, B = 39166177042, arrivals 140/186. -/
theorem cell13_arrivals :
    iter 140 39166177042 = 1 ∧ iter 186 352495593377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39166177042 ↔ P 352495593377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 39166177042 = iter 185 352495593377 := by
  decide +kernel
/-- Cell 14 at j = 4150: u = 11427 + 4150*32768 = 135998627, B = 78335209234, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 78335209234 = 1 ∧ iter 168 705016883105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78335209234 ↔ P 705016883105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 86, value 8973362. -/
theorem cell14_meet : iter 86 78335209234 = iter 86 705016883105 := by
  decide +kernel
/-- Cell 16 at j = 4150: u = 27811 + 4150*131072 = 543976611, B = 313330528018, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 313330528018 = 1 ∧ iter 189 2819974752161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313330528018 ↔ P 2819974752161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 139730276. -/
theorem cell16_meet : iter 46 313330528018 = iter 46 2819974752161 := by
  decide +kernel
/-- Cell 17 at j = 4150: u = 224419 + 4150*262144 = 1088122019, B = 626758283026, arrivals 166/247. -/
theorem cell17_arrivals :
    iter 166 626758283026 = 1 ∧ iter 247 5640824547233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626758283026 ↔ P 5640824547233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 626758283026 ≠ iter k 5640824547233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4150: u = 93347 + 4150*524288 = 2175888547, B = 1253311803154, arrivals 172/191. -/
theorem cell18_arrivals :
    iter 172 1253311803154 = 1 ∧ iter 191 11279806228385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253311803154 ↔ P 11279806228385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1253311803154 ≠ iter k 11279806228385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4150: u = 409824419 + 4150*452984832 = 1880296877219, B = 1083051001278226, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 1083051001278226 = 1 ∧ iter 172 9747459011504033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083051001278226 ↔ P 9747459011504033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 113456195. -/
theorem cell28_meet : iter 85 1083051001278226 = iter 85 9747459011504033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4150: [0, 1, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4780882 ≠ iter k 43027937 ∧
    iter k 9562258 ≠ iter k 86060321 ∧
    iter k 4895633170 ≠ iter k 44060698529 ∧
    iter k 626758283026 ≠ iter k 5640824547233 ∧
    iter k 1253311803154 ≠ iter k 11279806228385 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4150
