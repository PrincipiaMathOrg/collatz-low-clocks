set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4111.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4111, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4111 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4111.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4111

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










/-- Cell 0 at j = 4111: u = 0 + 4111*2 = 8222, B = 4735954, arrivals 84/127. -/
theorem cell0_arrivals :
    iter 84 4735954 = 1 ∧ iter 127 42623585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4735954 ↔ P 42623585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4735954 ≠ iter k 42623585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4111: u = 1 + 4111*4 = 16445, B = 9472402, arrivals 109/85. -/
theorem cell1_arrivals :
    iter 109 9472402 = 1 ∧ iter 85 85251617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9472402 ↔ P 85251617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 9472402 = iter 108 85251617 := by
  decide +kernel
/-- Cell 2 at j = 4111: u = 7 + 4111*8 = 32895, B = 18947602, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 18947602 = 1 ∧ iter 102 170528417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18947602 ↔ P 170528417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 721043. -/
theorem cell2_meet : iter 38 18947602 = iter 38 170528417 := by
  decide +kernel
/-- Cell 3 at j = 4111: u = 11 + 4111*16 = 65787, B = 37893394, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 37893394 = 1 ∧ iter 87 341040545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37893394 ↔ P 341040545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 1505. -/
theorem cell3_meet : iter 59 37893394 = iter 59 341040545 := by
  decide +kernel
/-- Cell 4 at j = 4111: u = 19 + 4111*32 = 131571, B = 75784978, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 75784978 = 1 ∧ iter 104 682064801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75784978 ↔ P 682064801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 225056. -/
theorem cell4_meet : iter 29 75784978 = iter 29 682064801 := by
  decide +kernel
/-- Cell 5 at j = 4111: u = 3 + 4111*64 = 263107, B = 151549714, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 151549714 = 1 ∧ iter 89 1363947425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151549714 ↔ P 1363947425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 3037844. -/
theorem cell5_meet : iter 31 151549714 = iter 31 1363947425 := by
  decide +kernel
/-- Cell 6 at j = 4111: u = 99 + 4111*128 = 526307, B = 303152914, arrivals 90/125. -/
theorem cell6_arrivals :
    iter 90 303152914 = 1 ∧ iter 125 2728376225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303152914 ↔ P 2728376225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303152914 ≠ iter k 2728376225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4111: u = 35 + 4111*256 = 1052451, B = 606211858, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 606211858 = 1 ∧ iter 191 5455906721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606211858 ↔ P 5455906721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 136551683. -/
theorem cell7_meet : iter 18 606211858 = iter 18 5455906721 := by
  decide +kernel
/-- Cell 8 at j = 4111: u = 419 + 4111*512 = 2105251, B = 1212624658, arrivals 162/143. -/
theorem cell8_arrivals :
    iter 162 1212624658 = 1 ∧ iter 143 10913621921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212624658 ↔ P 10913621921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1212624658 ≠ iter k 10913621921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4111: u = 675 + 4111*1024 = 4210339, B = 2425155346, arrivals 128/201. -/
theorem cell9_arrivals :
    iter 128 2425155346 = 1 ∧ iter 201 21826398113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2425155346 ↔ P 21826398113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2425155346 ≠ iter k 21826398113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4111: u = 163 + 4111*2048 = 8419491, B = 4849626898, arrivals 164/194. -/
theorem cell10_arrivals :
    iter 164 4849626898 = 1 ∧ iter 194 43646642081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4849626898 ↔ P 43646642081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4849626898 = iter 193 43646642081 := by
  decide +kernel
/-- Cell 11 at j = 4111: u = 1187 + 4111*4096 = 16839843, B = 9699749650, arrivals 203/127. -/
theorem cell11_arrivals :
    iter 203 9699749650 = 1 ∧ iter 127 87297746849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9699749650 ↔ P 87297746849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9699749650 = iter 202 87297746849 := by
  decide +kernel
/-- Cell 12 at j = 4111: u = 7331 + 4111*8192 = 33684643, B = 19402354450, arrivals 112/147. -/
theorem cell12_arrivals :
    iter 112 19402354450 = 1 ∧ iter 147 174621190049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19402354450 ↔ P 174621190049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19402354450 ≠ iter k 174621190049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4111: u = 3235 + 4111*16384 = 67357859, B = 38798126866, arrivals 167/159. -/
theorem cell13_arrivals :
    iter 167 38798126866 = 1 ∧ iter 159 349183141793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38798126866 ↔ P 349183141793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 38798126866 = iter 166 349183141793 := by
  decide +kernel
/-- Cell 14 at j = 4111: u = 11427 + 4111*32768 = 134720675, B = 77599108882, arrivals 168/187. -/
theorem cell14_arrivals :
    iter 168 77599108882 = 1 ∧ iter 187 698391979937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77599108882 ↔ P 698391979937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77599108882 ≠ iter k 698391979937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4111: u = 27811 + 4111*131072 = 538864803, B = 310386126610, arrivals 135/181. -/
theorem cell16_arrivals :
    iter 135 310386126610 = 1 ∧ iter 181 2793475139489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310386126610 ↔ P 2793475139489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 310386126610 = iter 180 2793475139489 := by
  decide +kernel
/-- Cell 17 at j = 4111: u = 224419 + 4111*262144 = 1077898403, B = 620869480210, arrivals 209/163. -/
theorem cell17_arrivals :
    iter 209 620869480210 = 1 ∧ iter 163 5587825321889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620869480210 ↔ P 5587825321889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 620869480210 = iter 208 5587825321889 := by
  decide +kernel
/-- Cell 18 at j = 4111: u = 93347 + 4111*524288 = 2155441315, B = 1241534197522, arrivals 186/145. -/
theorem cell18_arrivals :
    iter 186 1241534197522 = 1 ∧ iter 145 11173807777697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241534197522 ↔ P 11173807777697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1241534197522 ≠ iter k 11173807777697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4111: u = 409824419 + 4111*452984832 = 1862630468771, B = 1072875150012178, arrivals 223/158. -/
theorem cell28_arrivals :
    iter 223 1072875150012178 = 1 ∧ iter 158 9655876350109601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072875150012178 ↔ P 9655876350109601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1072875150012178 ≠ iter k 9655876350109601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4111: [0, 6, 8, 9, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4735954 ≠ iter k 42623585 ∧
    iter k 303152914 ≠ iter k 2728376225 ∧
    iter k 1212624658 ≠ iter k 10913621921 ∧
    iter k 2425155346 ≠ iter k 21826398113 ∧
    iter k 19402354450 ≠ iter k 174621190049 ∧
    iter k 77599108882 ≠ iter k 698391979937 ∧
    iter k 1241534197522 ≠ iter k 11173807777697 ∧
    iter k 1072875150012178 ≠ iter k 9655876350109601 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4111
