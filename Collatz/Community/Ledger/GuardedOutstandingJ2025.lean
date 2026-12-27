set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2025.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2025, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2025 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2025.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2025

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










/-- Cell 0 at j = 2025: u = 0 + 2025*2 = 4050, B = 2332882, arrivals 88/88. -/
theorem cell0_arrivals :
    iter 88 2332882 = 1 ∧ iter 88 20995937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2332882 ↔ P 20995937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 12485. -/
theorem cell0_meet : iter 44 2332882 = iter 44 20995937 := by
  decide +kernel
/-- Cell 1 at j = 2025: u = 1 + 2025*4 = 8101, B = 4666258, arrivals 173/173. -/
theorem cell1_arrivals :
    iter 173 4666258 = 1 ∧ iter 173 41996321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4666258 ↔ P 41996321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 88787. -/
theorem cell1_meet : iter 39 4666258 = iter 39 41996321 := by
  decide +kernel
/-- Cell 2 at j = 2025: u = 7 + 2025*8 = 16207, B = 9335314, arrivals 128/174. -/
theorem cell2_arrivals :
    iter 128 9335314 = 1 ∧ iter 174 84017825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9335314 ↔ P 84017825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 173, value 2. -/
theorem cell2_meet : iter 173 9335314 = iter 173 84017825 := by
  decide +kernel
/-- Cell 3 at j = 2025: u = 11 + 2025*16 = 32411, B = 18668818, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 18668818 = 1 ∧ iter 91 168019361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18668818 ↔ P 168019361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 371. -/
theorem cell3_meet : iter 60 18668818 = iter 60 168019361 := by
  decide +kernel
/-- Cell 4 at j = 2025: u = 19 + 2025*32 = 64819, B = 37335826, arrivals 149/138. -/
theorem cell4_arrivals :
    iter 149 37335826 = 1 ∧ iter 138 336022433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37335826 ↔ P 336022433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37335826 ≠ iter k 336022433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2025: u = 3 + 2025*64 = 129603, B = 74651410, arrivals 215/107. -/
theorem cell5_arrivals :
    iter 215 74651410 = 1 ∧ iter 107 671862689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74651410 ↔ P 671862689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 214, value 2. -/
theorem cell5_meet : iter 214 74651410 = iter 214 671862689 := by
  decide +kernel
/-- Cell 6 at j = 2025: u = 99 + 2025*128 = 259299, B = 149356306, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 149356306 = 1 ∧ iter 94 1344206753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149356306 ↔ P 1344206753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 56772758. -/
theorem cell6_meet : iter 22 149356306 = iter 22 1344206753 := by
  decide +kernel
/-- Cell 7 at j = 2025: u = 35 + 2025*256 = 518435, B = 298618642, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 298618642 = 1 ∧ iter 109 2687567777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298618642 ↔ P 2687567777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 44843375. -/
theorem cell7_meet : iter 17 298618642 = iter 17 2687567777 := by
  decide +kernel
/-- Cell 8 at j = 2025: u = 419 + 2025*512 = 1037219, B = 597438226, arrivals 210/210. -/
theorem cell8_arrivals :
    iter 210 597438226 = 1 ∧ iter 210 5376944033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597438226 ↔ P 5376944033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 33643847. -/
theorem cell8_meet : iter 20 597438226 = iter 20 5376944033 := by
  decide +kernel
/-- Cell 9 at j = 2025: u = 675 + 2025*1024 = 2074275, B = 1194782482, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 1194782482 = 1 ∧ iter 97 10753042337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194782482 ↔ P 10753042337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 33641201. -/
theorem cell9_meet : iter 21 1194782482 = iter 21 10753042337 := by
  decide +kernel
/-- Cell 10 at j = 2025: u = 163 + 2025*2048 = 4147363, B = 2388881170, arrivals 90/144. -/
theorem cell10_arrivals :
    iter 90 2388881170 = 1 ∧ iter 144 21499930529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2388881170 ↔ P 21499930529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2388881170 = iter 143 21499930529 := by
  decide +kernel
/-- Cell 11 at j = 2025: u = 1187 + 2025*4096 = 8295587, B = 4778258194, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 4778258194 = 1 ∧ iter 113 43004323745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4778258194 ↔ P 43004323745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 224741. -/
theorem cell11_meet : iter 54 4778258194 = iter 54 43004323745 := by
  decide +kernel
/-- Cell 12 at j = 2025: u = 7331 + 2025*8192 = 16596131, B = 9559371538, arrivals 119/119. -/
theorem cell12_arrivals :
    iter 119 9559371538 = 1 ∧ iter 119 86034343841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9559371538 ↔ P 86034343841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 341813. -/
theorem cell12_meet : iter 75 9559371538 = iter 75 86034343841 := by
  decide +kernel
/-- Cell 13 at j = 2025: u = 3235 + 2025*16384 = 33180835, B = 19112161042, arrivals 115/115. -/
theorem cell13_arrivals :
    iter 115 19112161042 = 1 ∧ iter 115 172009449377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19112161042 ↔ P 172009449377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 42567437. -/
theorem cell13_meet : iter 31 19112161042 = iter 31 172009449377 := by
  decide +kernel
/-- Cell 14 at j = 2025: u = 11427 + 2025*32768 = 66366627, B = 38227177234, arrivals 116/216. -/
theorem cell14_arrivals :
    iter 116 38227177234 = 1 ∧ iter 216 344044595105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38227177234 ↔ P 344044595105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 2. -/
theorem cell14_meet : iter 215 38227177234 = iter 215 344044595105 := by
  decide +kernel
/-- Cell 16 at j = 2025: u = 27811 + 2025*131072 = 265448611, B = 152898400018, arrivals 104/199. -/
theorem cell16_arrivals :
    iter 104 152898400018 = 1 ∧ iter 199 1376085600161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152898400018 ↔ P 1376085600161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 152898400018 ≠ iter k 1376085600161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2025: u = 224419 + 2025*262144 = 531066019, B = 305894027026, arrivals 162/135. -/
theorem cell17_arrivals :
    iter 162 305894027026 = 1 ∧ iter 135 2753046243233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305894027026 ↔ P 2753046243233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 305894027026 ≠ iter k 2753046243233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2025: u = 93347 + 2025*524288 = 1061776547, B = 611583291154, arrivals 120/201. -/
theorem cell18_arrivals :
    iter 120 611583291154 = 1 ∧ iter 201 5504249620385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611583291154 ↔ P 5504249620385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 611583291154 ≠ iter k 5504249620385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2025: u = 409824419 + 2025*452984832 = 917704109219, B = 528597566910226, arrivals 298/225. -/
theorem cell28_arrivals :
    iter 298 528597566910226 = 1 ∧ iter 225 4757378102192033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528597566910226 ↔ P 4757378102192033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 528597566910226 ≠ iter k 4757378102192033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2025: [4, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37335826 ≠ iter k 336022433 ∧
    iter k 152898400018 ≠ iter k 1376085600161 ∧
    iter k 305894027026 ≠ iter k 2753046243233 ∧
    iter k 611583291154 ≠ iter k 5504249620385 ∧
    iter k 528597566910226 ≠ iter k 4757378102192033 :=
  ⟨cell4_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2025
