set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3530.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3530, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3530 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3530.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3530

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










/-- Cell 0 at j = 3530: u = 0 + 3530*2 = 7060, B = 4066642, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 4066642 = 1 ∧ iter 84 36599777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4066642 ↔ P 36599777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 122276. -/
theorem cell0_meet : iter 32 4066642 = iter 32 36599777 := by
  decide +kernel
/-- Cell 1 at j = 3530: u = 1 + 3530*4 = 14121, B = 8133778, arrivals 85/142. -/
theorem cell1_arrivals :
    iter 85 8133778 = 1 ∧ iter 142 73204001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8133778 ↔ P 73204001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8133778 ≠ iter k 73204001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3530: u = 7 + 3530*8 = 28247, B = 16270354, arrivals 78/132. -/
theorem cell2_arrivals :
    iter 78 16270354 = 1 ∧ iter 132 146433185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16270354 ↔ P 146433185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16270354 = iter 131 146433185 := by
  decide +kernel
/-- Cell 3 at j = 3530: u = 11 + 3530*16 = 56491, B = 32538898, arrivals 87/144. -/
theorem cell3_arrivals :
    iter 87 32538898 = 1 ∧ iter 144 292850081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32538898 ↔ P 292850081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32538898 ≠ iter k 292850081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3530: u = 19 + 3530*32 = 112979, B = 65075986, arrivals 80/134. -/
theorem cell4_arrivals :
    iter 80 65075986 = 1 ∧ iter 134 585683873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65075986 ↔ P 585683873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 65075986 = iter 133 585683873 := by
  decide +kernel
/-- Cell 5 at j = 3530: u = 3 + 3530*64 = 225923, B = 130131730, arrivals 173/165. -/
theorem cell5_arrivals :
    iter 173 130131730 = 1 ∧ iter 165 1171185569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130131730 ↔ P 1171185569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 130131730 = iter 172 1171185569 := by
  decide +kernel
/-- Cell 6 at j = 3530: u = 99 + 3530*128 = 451939, B = 260316946, arrivals 174/239. -/
theorem cell6_arrivals :
    iter 174 260316946 = 1 ∧ iter 239 2342852513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260316946 ↔ P 2342852513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 260316946 ≠ iter k 2342852513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3530: u = 35 + 3530*256 = 903715, B = 520539922, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 520539922 = 1 ∧ iter 91 4684859297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520539922 ↔ P 4684859297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 44, value 34391. -/
theorem cell7_meet : iter 44 520539922 = iter 44 4684859297 := by
  decide +kernel
/-- Cell 8 at j = 3530: u = 419 + 3530*512 = 1807779, B = 1041280786, arrivals 157/84. -/
theorem cell8_arrivals :
    iter 157 1041280786 = 1 ∧ iter 84 9371527073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041280786 ↔ P 9371527073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1041280786 ≠ iter k 9371527073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3530: u = 675 + 3530*1024 = 3615395, B = 2082467602, arrivals 242/139. -/
theorem cell9_arrivals :
    iter 242 2082467602 = 1 ∧ iter 139 18742208417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2082467602 ↔ P 18742208417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2082467602 ≠ iter k 18742208417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3530: u = 163 + 3530*2048 = 7229603, B = 4164251410, arrivals 186/140. -/
theorem cell10_arrivals :
    iter 186 4164251410 = 1 ∧ iter 140 37478262689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4164251410 ↔ P 37478262689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4164251410 = iter 185 37478262689 := by
  decide +kernel
/-- Cell 11 at j = 3530: u = 1187 + 3530*4096 = 14460067, B = 8328998674, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8328998674 = 1 ∧ iter 141 74960988065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8328998674 ↔ P 74960988065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 264728. -/
theorem cell11_meet : iter 72 8328998674 = iter 72 74960988065 := by
  decide +kernel
/-- Cell 12 at j = 3530: u = 7331 + 3530*8192 = 28925091, B = 16660852498, arrivals 199/188. -/
theorem cell12_arrivals :
    iter 199 16660852498 = 1 ∧ iter 188 149947672481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16660852498 ↔ P 149947672481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16660852498 ≠ iter k 149947672481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3530: u = 3235 + 3530*16384 = 57838755, B = 33315122962, arrivals 181/143. -/
theorem cell13_arrivals :
    iter 181 33315122962 = 1 ∧ iter 143 299836106657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33315122962 ↔ P 299836106657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 33315122962 = iter 180 299836106657 := by
  decide +kernel
/-- Cell 14 at j = 3530: u = 11427 + 3530*32768 = 115682467, B = 66633101074, arrivals 209/144. -/
theorem cell14_arrivals :
    iter 209 66633101074 = 1 ∧ iter 144 599697909665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66633101074 ↔ P 599697909665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66633101074 ≠ iter k 599697909665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3530: u = 27811 + 3530*131072 = 462711971, B = 266522095378, arrivals 249/249. -/
theorem cell16_arrivals :
    iter 249 266522095378 = 1 ∧ iter 249 2398698858401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266522095378 ↔ P 2398698858401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 166952702. -/
theorem cell16_meet : iter 36 266522095378 = iter 36 2398698858401 := by
  decide +kernel
/-- Cell 17 at j = 3530: u = 224419 + 3530*262144 = 925592739, B = 533141417746, arrivals 204/177. -/
theorem cell17_arrivals :
    iter 204 533141417746 = 1 ∧ iter 177 4798272759713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533141417746 ↔ P 4798272759713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 533141417746 ≠ iter k 4798272759713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3530: u = 93347 + 3530*524288 = 1850829987, B = 1066078072594, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1066078072594 = 1 ∧ iter 148 9594702653345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066078072594 ↔ P 9594702653345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 705917. -/
theorem cell18_meet : iter 76 1066078072594 = iter 76 9594702653345 := by
  decide +kernel
/-- Cell 28 at j = 3530: u = 409824419 + 3530*452984832 = 1599446281379, B = 921281058074386, arrivals 256/237. -/
theorem cell28_arrivals :
    iter 256 921281058074386 = 1 ∧ iter 237 8291529522669473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921281058074386 ↔ P 8291529522669473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 921281058074386 ≠ iter k 8291529522669473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3530: [1, 3, 6, 8, 9, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8133778 ≠ iter k 73204001 ∧
    iter k 32538898 ≠ iter k 292850081 ∧
    iter k 260316946 ≠ iter k 2342852513 ∧
    iter k 1041280786 ≠ iter k 9371527073 ∧
    iter k 2082467602 ≠ iter k 18742208417 ∧
    iter k 16660852498 ≠ iter k 149947672481 ∧
    iter k 66633101074 ≠ iter k 599697909665 ∧
    iter k 533141417746 ≠ iter k 4798272759713 ∧
    iter k 921281058074386 ≠ iter k 8291529522669473 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3530
