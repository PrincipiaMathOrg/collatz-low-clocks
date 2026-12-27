set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2474.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2474, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2474 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2474.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2474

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










/-- Cell 0 at j = 2474: u = 0 + 2474*2 = 4948, B = 2850130, arrivals 85/158. -/
theorem cell0_arrivals :
    iter 85 2850130 = 1 ∧ iter 158 25651169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2850130 ↔ P 25651169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2850130 ≠ iter k 25651169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2474: u = 1 + 2474*4 = 9897, B = 5700754, arrivals 102/102. -/
theorem cell1_arrivals :
    iter 102 5700754 = 1 ∧ iter 102 51306785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5700754 ↔ P 51306785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 51482. -/
theorem cell1_meet : iter 48 5700754 = iter 48 51306785 := by
  decide +kernel
/-- Cell 2 at j = 2474: u = 7 + 2474*8 = 19799, B = 11404306, arrivals 57/198. -/
theorem cell2_arrivals :
    iter 57 11404306 = 1 ∧ iter 198 102638753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11404306 ↔ P 102638753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11404306 ≠ iter k 102638753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2474: u = 11 + 2474*16 = 39595, B = 22806802, arrivals 156/161. -/
theorem cell3_arrivals :
    iter 156 22806802 = 1 ∧ iter 161 205261217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22806802 ↔ P 205261217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22806802 ≠ iter k 205261217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2474: u = 19 + 2474*32 = 79187, B = 45611794, arrivals 162/124. -/
theorem cell4_arrivals :
    iter 162 45611794 = 1 ∧ iter 124 410506145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45611794 ↔ P 410506145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 45611794 = iter 161 410506145 := by
  decide +kernel
/-- Cell 5 at j = 2474: u = 3 + 2474*64 = 158339, B = 91203346, arrivals 90/128. -/
theorem cell5_arrivals :
    iter 90 91203346 = 1 ∧ iter 128 820830113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91203346 ↔ P 820830113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 91203346 = iter 127 820830113 := by
  decide +kernel
/-- Cell 6 at j = 2474: u = 99 + 2474*128 = 316771, B = 182460178, arrivals 126/107. -/
theorem cell6_arrivals :
    iter 126 182460178 = 1 ∧ iter 107 1642141601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182460178 ↔ P 1642141601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 182460178 ≠ iter k 1642141601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2474: u = 35 + 2474*256 = 633379, B = 364826386, arrivals 65/203. -/
theorem cell7_arrivals :
    iter 65 364826386 = 1 ∧ iter 203 3283437473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364826386 ↔ P 3283437473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 202, value 2. -/
theorem cell7_meet : iter 202 364826386 = iter 202 3283437473 := by
  decide +kernel
/-- Cell 8 at j = 2474: u = 419 + 2474*512 = 1267107, B = 729853714, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 729853714 = 1 ∧ iter 185 6568683425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729853714 ↔ P 6568683425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 184952828. -/
theorem cell8_meet : iter 21 729853714 = iter 21 6568683425 := by
  decide +kernel
/-- Cell 9 at j = 2474: u = 675 + 2474*1024 = 2534051, B = 1459613458, arrivals 148/270. -/
theorem cell9_arrivals :
    iter 148 1459613458 = 1 ∧ iter 270 13136521121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1459613458 ↔ P 13136521121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 269, value 2. -/
theorem cell9_meet : iter 269 1459613458 = iter 269 13136521121 := by
  decide +kernel
/-- Cell 10 at j = 2474: u = 163 + 2474*2048 = 5066915, B = 2918543122, arrivals 195/195. -/
theorem cell10_arrivals :
    iter 195 2918543122 = 1 ∧ iter 195 26266888097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2918543122 ↔ P 26266888097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 16964. -/
theorem cell10_meet : iter 122 2918543122 = iter 122 26266888097 := by
  decide +kernel
/-- Cell 11 at j = 2474: u = 1187 + 2474*4096 = 10134691, B = 5837582098, arrivals 207/134. -/
theorem cell11_arrivals :
    iter 207 5837582098 = 1 ∧ iter 134 52538238881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5837582098 ↔ P 52538238881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5837582098 ≠ iter k 52538238881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2474: u = 7331 + 2474*8192 = 20274339, B = 11678019346, arrivals 113/181. -/
theorem cell12_arrivals :
    iter 113 11678019346 = 1 ∧ iter 181 105102174113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11678019346 ↔ P 105102174113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 11678019346 = iter 180 105102174113 := by
  decide +kernel
/-- Cell 13 at j = 2474: u = 3235 + 2474*16384 = 40537251, B = 23349456658, arrivals 166/166. -/
theorem cell13_arrivals :
    iter 166 23349456658 = 1 ∧ iter 166 210145109921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23349456658 ↔ P 210145109921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 150112622. -/
theorem cell13_meet : iter 58 23349456658 = iter 58 210145109921 := by
  decide +kernel
/-- Cell 14 at j = 2474: u = 11427 + 2474*32768 = 81079459, B = 46701768466, arrivals 115/115. -/
theorem cell14_arrivals :
    iter 115 46701768466 = 1 ∧ iter 115 420315916193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46701768466 ↔ P 420315916193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 296202413. -/
theorem cell14_meet : iter 39 46701768466 = iter 39 420315916193 := by
  decide +kernel
/-- Cell 16 at j = 2474: u = 27811 + 2474*131072 = 324299939, B = 186796764946, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 186796764946 = 1 ∧ iter 169 1681170884513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186796764946 ↔ P 1681170884513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 2471006. -/
theorem cell16_meet : iter 59 186796764946 = iter 59 1681170884513 := by
  decide +kernel
/-- Cell 17 at j = 2474: u = 224419 + 2474*262144 = 648768675, B = 373690756882, arrivals 102/183. -/
theorem cell17_arrivals :
    iter 102 373690756882 = 1 ∧ iter 183 3363216811937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373690756882 ↔ P 3363216811937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 373690756882 ≠ iter k 3363216811937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2474: u = 93347 + 2474*524288 = 1297181859, B = 747176750866, arrivals 122/138. -/
theorem cell18_arrivals :
    iter 122 747176750866 = 1 ∧ iter 138 6724590757793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747176750866 ↔ P 6724590757793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 137, value 2. -/
theorem cell18_meet : iter 137 747176750866 = iter 137 6724590757793 := by
  decide +kernel
/-- Cell 28 at j = 2474: u = 409824419 + 2474*452984832 = 1121094298787, B = 645750316101394, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 645750316101394 = 1 ∧ iter 176 5811752844912545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645750316101394 ↔ P 5811752844912545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 147, value 27182. -/
theorem cell28_meet : iter 147 645750316101394 = iter 147 5811752844912545 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2474: [0, 2, 3, 6, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2850130 ≠ iter k 25651169 ∧
    iter k 11404306 ≠ iter k 102638753 ∧
    iter k 22806802 ≠ iter k 205261217 ∧
    iter k 182460178 ≠ iter k 1642141601 ∧
    iter k 5837582098 ≠ iter k 52538238881 ∧
    iter k 373690756882 ≠ iter k 3363216811937 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2474
