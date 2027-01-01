set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2334.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2334, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2334 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2334.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2334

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










/-- Cell 0 at j = 2334: u = 0 + 2334*2 = 4668, B = 2688850, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 2688850 = 1 ∧ iter 131 24199649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2688850 ↔ P 24199649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 1455266. -/
theorem cell0_meet : iter 31 2688850 = iter 31 24199649 := by
  decide +kernel
/-- Cell 1 at j = 2334: u = 1 + 2334*4 = 9337, B = 5378194, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5378194 = 1 ∧ iter 94 48403745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5378194 ↔ P 48403745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 340724. -/
theorem cell1_meet : iter 23 5378194 = iter 23 48403745 := by
  decide +kernel
/-- Cell 2 at j = 2334: u = 7 + 2334*8 = 18679, B = 10759186, arrivals 152/274. -/
theorem cell2_arrivals :
    iter 152 10759186 = 1 ∧ iter 274 96832673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10759186 ↔ P 96832673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 273, value 2. -/
theorem cell2_meet : iter 273 10759186 = iter 273 96832673 := by
  decide +kernel
/-- Cell 3 at j = 2334: u = 11 + 2334*16 = 37355, B = 21516562, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 21516562 = 1 ∧ iter 96 193649057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21516562 ↔ P 193649057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 1363133. -/
theorem cell3_meet : iter 23 21516562 = iter 23 193649057 := by
  decide +kernel
/-- Cell 4 at j = 2334: u = 19 + 2334*32 = 74707, B = 43031314, arrivals 154/154. -/
theorem cell4_arrivals :
    iter 154 43031314 = 1 ∧ iter 154 387281825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43031314 ↔ P 387281825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 4799. -/
theorem cell4_meet : iter 48 43031314 = iter 48 387281825 := by
  decide +kernel
/-- Cell 5 at j = 2334: u = 3 + 2334*64 = 149379, B = 86042386, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 86042386 = 1 ∧ iter 128 774381473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86042386 ↔ P 774381473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 1362755. -/
theorem cell5_meet : iter 25 86042386 = iter 25 774381473 := by
  decide +kernel
/-- Cell 6 at j = 2334: u = 99 + 2334*128 = 298851, B = 172138258, arrivals 91/99. -/
theorem cell6_arrivals :
    iter 91 172138258 = 1 ∧ iter 99 1549244321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172138258 ↔ P 1549244321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 98, value 2. -/
theorem cell6_meet : iter 98 172138258 = iter 98 1549244321 := by
  decide +kernel
/-- Cell 7 at j = 2334: u = 35 + 2334*256 = 597539, B = 344182546, arrivals 176/157. -/
theorem cell7_arrivals :
    iter 176 344182546 = 1 ∧ iter 157 3097642913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344182546 ↔ P 3097642913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 344182546 ≠ iter k 3097642913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2334: u = 419 + 2334*512 = 1195427, B = 688566034, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 688566034 = 1 ∧ iter 131 6197094305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688566034 ↔ P 6197094305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 77551148. -/
theorem cell8_meet : iter 19 688566034 = iter 19 6197094305 := by
  decide +kernel
/-- Cell 9 at j = 2334: u = 675 + 2334*1024 = 2390691, B = 1377038098, arrivals 75/140. -/
theorem cell9_arrivals :
    iter 75 1377038098 = 1 ∧ iter 140 12393342881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1377038098 ↔ P 12393342881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1377038098 ≠ iter k 12393342881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2334: u = 163 + 2334*2048 = 4780195, B = 2753392402, arrivals 76/141. -/
theorem cell10_arrivals :
    iter 76 2753392402 = 1 ∧ iter 141 24780531617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2753392402 ↔ P 24780531617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2753392402 ≠ iter k 24780531617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2334: u = 1187 + 2334*4096 = 9561251, B = 5507280658, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5507280658 = 1 ∧ iter 142 49565525921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5507280658 ↔ P 49565525921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 98128442. -/
theorem cell11_meet : iter 28 5507280658 = iter 28 49565525921 := by
  decide +kernel
/-- Cell 12 at j = 2334: u = 7331 + 2334*8192 = 19127459, B = 11017416466, arrivals 162/173. -/
theorem cell12_arrivals :
    iter 162 11017416466 = 1 ∧ iter 173 99156748193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11017416466 ↔ P 99156748193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11017416466 ≠ iter k 99156748193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2334: u = 3235 + 2334*16384 = 38243491, B = 22028250898, arrivals 136/193. -/
theorem cell13_arrivals :
    iter 136 22028250898 = 1 ∧ iter 193 198254258081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22028250898 ↔ P 198254258081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22028250898 ≠ iter k 198254258081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2334: u = 11427 + 2334*32768 = 76491939, B = 44059356946, arrivals 164/126. -/
theorem cell14_arrivals :
    iter 164 44059356946 = 1 ∧ iter 126 396534212513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44059356946 ↔ P 396534212513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 44059356946 = iter 163 396534212513 := by
  decide +kernel
/-- Cell 16 at j = 2334: u = 27811 + 2334*131072 = 305949859, B = 176227118866, arrivals 139/231. -/
theorem cell16_arrivals :
    iter 139 176227118866 = 1 ∧ iter 231 1586044069793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176227118866 ↔ P 1586044069793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 176227118866 = iter 230 1586044069793 := by
  decide +kernel
/-- Cell 17 at j = 2334: u = 224419 + 2334*262144 = 612068515, B = 352551464722, arrivals 162/243. -/
theorem cell17_arrivals :
    iter 162 352551464722 = 1 ∧ iter 243 3172963182497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352551464722 ↔ P 3172963182497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 352551464722 ≠ iter k 3172963182497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2334: u = 93347 + 2334*524288 = 1223781539, B = 704898166546, arrivals 233/141. -/
theorem cell18_arrivals :
    iter 233 704898166546 = 1 ∧ iter 141 6344083498913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704898166546 ↔ P 6344083498913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 704898166546 = iter 232 6344083498913 := by
  decide +kernel
/-- Cell 28 at j = 2334: u = 409824419 + 2334*452984832 = 1057676422307, B = 609221619248914, arrivals 249/257. -/
theorem cell28_arrivals :
    iter 249 609221619248914 = 1 ∧ iter 257 5482994573240225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609221619248914 ↔ P 5482994573240225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 609221619248914 = iter 256 5482994573240225 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2334: [7, 9, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 344182546 ≠ iter k 3097642913 ∧
    iter k 1377038098 ≠ iter k 12393342881 ∧
    iter k 2753392402 ≠ iter k 24780531617 ∧
    iter k 11017416466 ≠ iter k 99156748193 ∧
    iter k 22028250898 ≠ iter k 198254258081 ∧
    iter k 352551464722 ≠ iter k 3172963182497 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2334
