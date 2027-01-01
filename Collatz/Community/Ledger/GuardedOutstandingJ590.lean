set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 590.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 590, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 590 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 590.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ590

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










/-- Cell 0 at j = 590: u = 0 + 590*2 = 1180, B = 679762, arrivals 232/94. -/
theorem cell0_arrivals :
    iter 232 679762 = 1 ∧ iter 94 6117857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679762 ↔ P 6117857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 231, value 2. -/
theorem cell0_meet : iter 231 679762 = iter 231 6117857 := by
  decide +kernel
/-- Cell 1 at j = 590: u = 1 + 590*4 = 2361, B = 1360018, arrivals 130/122. -/
theorem cell1_arrivals :
    iter 130 1360018 = 1 ∧ iter 122 12240161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1360018 ↔ P 12240161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 1360018 = iter 129 12240161 := by
  decide +kernel
/-- Cell 2 at j = 590: u = 7 + 590*8 = 4727, B = 2722834, arrivals 188/196. -/
theorem cell2_arrivals :
    iter 188 2722834 = 1 ∧ iter 196 24505505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2722834 ↔ P 24505505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 195, value 2. -/
theorem cell2_meet : iter 195 2722834 = iter 195 24505505 := by
  decide +kernel
/-- Cell 3 at j = 590: u = 11 + 590*16 = 9451, B = 5443858, arrivals 113/78. -/
theorem cell3_arrivals :
    iter 113 5443858 = 1 ∧ iter 78 48994721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5443858 ↔ P 48994721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5443858 ≠ iter k 48994721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 590: u = 19 + 590*32 = 18899, B = 10885906, arrivals 114/125. -/
theorem cell4_arrivals :
    iter 114 10885906 = 1 ∧ iter 125 97973153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10885906 ↔ P 97973153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10885906 ≠ iter k 97973153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 590: u = 3 + 590*64 = 37763, B = 21751570, arrivals 153/134. -/
theorem cell5_arrivals :
    iter 153 21751570 = 1 ∧ iter 134 195764129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21751570 ↔ P 195764129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21751570 ≠ iter k 195764129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 590: u = 99 + 590*128 = 75619, B = 43556626, arrivals 89/192. -/
theorem cell6_arrivals :
    iter 89 43556626 = 1 ∧ iter 192 392009633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43556626 ↔ P 392009633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43556626 ≠ iter k 392009633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 590: u = 35 + 590*256 = 151075, B = 87019282, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 87019282 = 1 ∧ iter 82 783173537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87019282 ↔ P 783173537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 1225091. -/
theorem cell7_meet : iter 22 87019282 = iter 22 783173537 := by
  decide +kernel
/-- Cell 8 at j = 590: u = 419 + 590*512 = 302499, B = 174239506, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 174239506 = 1 ∧ iter 118 1568155553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174239506 ↔ P 1568155553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 19624079. -/
theorem cell8_meet : iter 19 174239506 = iter 19 1568155553 := by
  decide +kernel
/-- Cell 9 at j = 590: u = 675 + 590*1024 = 604835, B = 348385042, arrivals 92/222. -/
theorem cell9_arrivals :
    iter 92 348385042 = 1 ∧ iter 222 3135465377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348385042 ↔ P 3135465377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 348385042 = iter 221 3135465377 := by
  decide +kernel
/-- Cell 10 at j = 590: u = 163 + 590*2048 = 1208483, B = 696086290, arrivals 158/139. -/
theorem cell10_arrivals :
    iter 158 696086290 = 1 ∧ iter 139 6264776609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696086290 ↔ P 6264776609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 696086290 ≠ iter k 6264776609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 590: u = 1187 + 590*4096 = 2417827, B = 1392668434, arrivals 159/140. -/
theorem cell11_arrivals :
    iter 159 1392668434 = 1 ∧ iter 140 12534015905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1392668434 ↔ P 12534015905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1392668434 ≠ iter k 12534015905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 590: u = 7331 + 590*8192 = 4840611, B = 2788192018, arrivals 198/122. -/
theorem cell12_arrivals :
    iter 198 2788192018 = 1 ∧ iter 122 25093728161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2788192018 ↔ P 25093728161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 2788192018 = iter 197 25093728161 := by
  decide +kernel
/-- Cell 13 at j = 590: u = 3235 + 590*16384 = 9669795, B = 5569802002, arrivals 161/161. -/
theorem cell13_arrivals :
    iter 161 5569802002 = 1 ∧ iter 161 50128218017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5569802002 ↔ P 50128218017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 13955969. -/
theorem cell13_meet : iter 34 5569802002 = iter 34 50128218017 := by
  decide +kernel
/-- Cell 14 at j = 590: u = 11427 + 590*32768 = 19344547, B = 11142459154, arrivals 200/143. -/
theorem cell14_arrivals :
    iter 200 11142459154 = 1 ∧ iter 143 100282132385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11142459154 ↔ P 100282132385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11142459154 ≠ iter k 100282132385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 590: u = 27811 + 590*131072 = 77360291, B = 44559527698, arrivals 202/145. -/
theorem cell16_arrivals :
    iter 202 44559527698 = 1 ∧ iter 145 401035749281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44559527698 ↔ P 401035749281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 44559527698 ≠ iter k 401035749281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 590: u = 224419 + 590*262144 = 154889379, B = 89216282386, arrivals 92/176. -/
theorem cell17_arrivals :
    iter 92 89216282386 = 1 ∧ iter 176 802946541473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89216282386 ↔ P 802946541473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 89216282386 = iter 175 802946541473 := by
  decide +kernel
/-- Cell 18 at j = 590: u = 93347 + 590*524288 = 309423267, B = 178227801874, arrivals 185/204. -/
theorem cell18_arrivals :
    iter 185 178227801874 = 1 ∧ iter 204 1604050216865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178227801874 ↔ P 1604050216865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 178227801874 ≠ iter k 1604050216865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 590: u = 409824419 + 590*452984832 = 267670875299, B = 154178424172306, arrivals 236/247. -/
theorem cell28_arrivals :
    iter 236 154178424172306 = 1 ∧ iter 247 1387605817550753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154178424172306 ↔ P 1387605817550753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 154178424172306 ≠ iter k 1387605817550753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 590: [3, 4, 5, 6, 10, 11, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5443858 ≠ iter k 48994721 ∧
    iter k 10885906 ≠ iter k 97973153 ∧
    iter k 21751570 ≠ iter k 195764129 ∧
    iter k 43556626 ≠ iter k 392009633 ∧
    iter k 696086290 ≠ iter k 6264776609 ∧
    iter k 1392668434 ≠ iter k 12534015905 ∧
    iter k 11142459154 ≠ iter k 100282132385 ∧
    iter k 44559527698 ≠ iter k 401035749281 ∧
    iter k 178227801874 ≠ iter k 1604050216865 ∧
    iter k 154178424172306 ≠ iter k 1387605817550753 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ590
