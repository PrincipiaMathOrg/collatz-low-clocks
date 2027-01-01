set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3401.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3401, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3401 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3401.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3401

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










/-- Cell 0 at j = 3401: u = 0 + 3401*2 = 6802, B = 3918034, arrivals 149/152. -/
theorem cell0_arrivals :
    iter 149 3918034 = 1 ∧ iter 152 35262305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3918034 ↔ P 35262305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3918034 ≠ iter k 35262305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3401: u = 1 + 3401*4 = 13605, B = 7836562, arrivals 58/104. -/
theorem cell1_arrivals :
    iter 58 7836562 = 1 ∧ iter 104 70529057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7836562 ↔ P 70529057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 7836562 = iter 103 70529057 := by
  decide +kernel
/-- Cell 2 at j = 3401: u = 7 + 3401*8 = 27215, B = 15675922, arrivals 124/105. -/
theorem cell2_arrivals :
    iter 124 15675922 = 1 ∧ iter 105 141083297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15675922 ↔ P 141083297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15675922 ≠ iter k 141083297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3401: u = 11 + 3401*16 = 54427, B = 31350034, arrivals 217/87. -/
theorem cell3_arrivals :
    iter 217 31350034 = 1 ∧ iter 87 282150305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31350034 ↔ P 282150305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 216, value 2. -/
theorem cell3_meet : iter 216 31350034 = iter 216 282150305 := by
  decide +kernel
/-- Cell 4 at j = 3401: u = 19 + 3401*32 = 108851, B = 62698258, arrivals 164/88. -/
theorem cell4_arrivals :
    iter 164 62698258 = 1 ∧ iter 88 564284321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62698258 ↔ P 564284321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 62698258 = iter 163 564284321 := by
  decide +kernel
/-- Cell 5 at j = 3401: u = 3 + 3401*64 = 217667, B = 125376274, arrivals 219/219. -/
theorem cell5_arrivals :
    iter 219 125376274 = 1 ∧ iter 219 1128386465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125376274 ↔ P 1128386465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 47657558. -/
theorem cell5_meet : iter 22 125376274 = iter 22 1128386465 := by
  decide +kernel
/-- Cell 6 at j = 3401: u = 99 + 3401*128 = 435427, B = 250806034, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 250806034 = 1 ∧ iter 90 2257254305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250806034 ↔ P 2257254305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 42371309. -/
theorem cell6_meet : iter 20 250806034 = iter 20 2257254305 := by
  decide +kernel
/-- Cell 7 at j = 3401: u = 35 + 3401*256 = 870691, B = 501518098, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 501518098 = 1 ∧ iter 110 4513662881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501518098 ↔ P 4513662881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 75312659. -/
theorem cell7_meet : iter 17 501518098 = iter 17 4513662881 := by
  decide +kernel
/-- Cell 8 at j = 3401: u = 419 + 3401*512 = 1741731, B = 1003237138, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1003237138 = 1 ∧ iter 111 9029134241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003237138 ↔ P 9029134241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 56495810. -/
theorem cell8_meet : iter 20 1003237138 = iter 20 9029134241 := by
  decide +kernel
/-- Cell 9 at j = 3401: u = 675 + 3401*1024 = 3483299, B = 2006380306, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 2006380306 = 1 ∧ iter 188 18057422753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2006380306 ↔ P 18057422753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 56493164. -/
theorem cell9_meet : iter 21 2006380306 = iter 21 18057422753 := by
  decide +kernel
/-- Cell 10 at j = 3401: u = 163 + 3401*2048 = 6965411, B = 4012076818, arrivals 113/216. -/
theorem cell10_arrivals :
    iter 113 4012076818 = 1 ∧ iter 216 36108691361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4012076818 ↔ P 36108691361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4012076818 ≠ iter k 36108691361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3401: u = 1187 + 3401*4096 = 13931683, B = 8024649490, arrivals 114/225. -/
theorem cell11_arrivals :
    iter 114 8024649490 = 1 ∧ iter 225 72221845409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8024649490 ↔ P 72221845409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8024649490 ≠ iter k 72221845409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3401: u = 7331 + 3401*8192 = 27868323, B = 16052154130, arrivals 115/226. -/
theorem cell12_arrivals :
    iter 115 16052154130 = 1 ∧ iter 226 144469387169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16052154130 ↔ P 144469387169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16052154130 ≠ iter k 144469387169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3401: u = 3235 + 3401*16384 = 55725219, B = 32097726226, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 32097726226 = 1 ∧ iter 116 288879536033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32097726226 ↔ P 288879536033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 152683040. -/
theorem cell13_meet : iter 41 32097726226 = iter 41 288879536033 := by
  decide +kernel
/-- Cell 14 at j = 3401: u = 11427 + 3401*32768 = 111455395, B = 64198307602, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 64198307602 = 1 ∧ iter 228 577784768417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64198307602 ↔ P 577784768417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 54351020. -/
theorem cell14_meet : iter 53 64198307602 = iter 53 577784768417 := by
  decide +kernel
/-- Cell 16 at j = 3401: u = 27811 + 3401*131072 = 445803683, B = 256782921490, arrivals 138/230. -/
theorem cell16_arrivals :
    iter 138 256782921490 = 1 ∧ iter 230 2311046293409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256782921490 ↔ P 2311046293409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 256782921490 = iter 229 2311046293409 := by
  decide +kernel
/-- Cell 17 at j = 3401: u = 224419 + 3401*262144 = 891776163, B = 513663069970, arrivals 196/196. -/
theorem cell17_arrivals :
    iter 196 513663069970 = 1 ∧ iter 196 4622967629729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513663069970 ↔ P 4622967629729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 121, value 8201. -/
theorem cell17_meet : iter 121 513663069970 = iter 121 4622967629729 := by
  decide +kernel
/-- Cell 18 at j = 3401: u = 93347 + 3401*524288 = 1783196835, B = 1027121377042, arrivals 121/159. -/
theorem cell18_arrivals :
    iter 121 1027121377042 = 1 ∧ iter 159 9244092393377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027121377042 ↔ P 9244092393377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 1027121377042 = iter 158 9244092393377 := by
  decide +kernel
/-- Cell 28 at j = 3401: u = 409824419 + 3401*452984832 = 1541011238051, B = 887622473117458, arrivals 267/294. -/
theorem cell28_arrivals :
    iter 267 887622473117458 = 1 ∧ iter 294 7988602258057121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887622473117458 ↔ P 7988602258057121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 887622473117458 ≠ iter k 7988602258057121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3401: [0, 2, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3918034 ≠ iter k 35262305 ∧
    iter k 15675922 ≠ iter k 141083297 ∧
    iter k 4012076818 ≠ iter k 36108691361 ∧
    iter k 8024649490 ≠ iter k 72221845409 ∧
    iter k 16052154130 ≠ iter k 144469387169 ∧
    iter k 887622473117458 ≠ iter k 7988602258057121 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3401
