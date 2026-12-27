set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2419.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2419, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2419 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2419.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2419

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










/-- Cell 0 at j = 2419: u = 0 + 2419*2 = 4838, B = 2786770, arrivals 107/93. -/
theorem cell0_arrivals :
    iter 107 2786770 = 1 ∧ iter 93 25080929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2786770 ↔ P 25080929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2786770 = iter 106 25080929 := by
  decide +kernel
/-- Cell 1 at j = 2419: u = 1 + 2419*4 = 9677, B = 5574034, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5574034 = 1 ∧ iter 94 50166305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5574034 ↔ P 50166305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 443. -/
theorem cell1_meet : iter 58 5574034 = iter 58 50166305 := by
  decide +kernel
/-- Cell 2 at j = 2419: u = 7 + 2419*8 = 19359, B = 11150866, arrivals 95/95. -/
theorem cell2_arrivals :
    iter 95 11150866 = 1 ∧ iter 95 100357793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11150866 ↔ P 100357793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 38. -/
theorem cell2_meet : iter 80 11150866 = iter 80 100357793 := by
  decide +kernel
/-- Cell 3 at j = 2419: u = 11 + 2419*16 = 38715, B = 22299922, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 22299922 = 1 ∧ iter 126 200699297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22299922 ↔ P 200699297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 56639. -/
theorem cell3_meet : iter 53 22299922 = iter 53 200699297 := by
  decide +kernel
/-- Cell 4 at j = 2419: u = 19 + 2419*32 = 77427, B = 44598034, arrivals 97/135. -/
theorem cell4_arrivals :
    iter 97 44598034 = 1 ∧ iter 135 401382305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44598034 ↔ P 401382305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 44598034 = iter 134 401382305 := by
  decide +kernel
/-- Cell 5 at j = 2419: u = 3 + 2419*64 = 154819, B = 89175826, arrivals 98/220. -/
theorem cell5_arrivals :
    iter 98 89175826 = 1 ∧ iter 220 802582433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89175826 ↔ P 802582433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 219, value 2. -/
theorem cell5_meet : iter 219 89175826 = iter 219 802582433 := by
  decide +kernel
/-- Cell 6 at j = 2419: u = 99 + 2419*128 = 309731, B = 178405138, arrivals 99/126. -/
theorem cell6_arrivals :
    iter 99 178405138 = 1 ∧ iter 126 1605646241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178405138 ↔ P 1605646241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 178405138 ≠ iter k 1605646241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2419: u = 35 + 2419*256 = 619299, B = 356716306, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 356716306 = 1 ∧ iter 100 3210446753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356716306 ↔ P 3210446753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 120527696. -/
theorem cell7_meet : iter 19 356716306 = iter 19 3210446753 := by
  decide +kernel
/-- Cell 8 at j = 2419: u = 419 + 2419*512 = 1238947, B = 713633554, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 713633554 = 1 ∧ iter 185 6422701985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713633554 ↔ P 6422701985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 65, value 322589. -/
theorem cell8_meet : iter 65 713633554 = iter 65 6422701985 := by
  decide +kernel
/-- Cell 9 at j = 2419: u = 675 + 2419*1024 = 2477731, B = 1427173138, arrivals 113/148. -/
theorem cell9_arrivals :
    iter 113 1427173138 = 1 ∧ iter 148 12844558241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1427173138 ↔ P 12844558241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1427173138 ≠ iter k 12844558241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2419: u = 163 + 2419*2048 = 4954275, B = 2853662482, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 2853662482 = 1 ∧ iter 103 25682962337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2853662482 ↔ P 25682962337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 34, value 7150277. -/
theorem cell10_meet : iter 34 2853662482 = iter 34 25682962337 := by
  decide +kernel
/-- Cell 11 at j = 2419: u = 1187 + 2419*4096 = 9909411, B = 5707820818, arrivals 207/207. -/
theorem cell11_arrivals :
    iter 207 5707820818 = 1 ∧ iter 207 51370387361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5707820818 ↔ P 51370387361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 154633799. -/
theorem cell11_meet : iter 48 5707820818 = iter 48 51370387361 := by
  decide +kernel
/-- Cell 12 at j = 2419: u = 7331 + 2419*8192 = 19823779, B = 11418496786, arrivals 162/189. -/
theorem cell12_arrivals :
    iter 162 11418496786 = 1 ∧ iter 189 102766471073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11418496786 ↔ P 102766471073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11418496786 ≠ iter k 102766471073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2419: u = 3235 + 2419*16384 = 39636131, B = 22830411538, arrivals 152/193. -/
theorem cell13_arrivals :
    iter 152 22830411538 = 1 ∧ iter 193 205473703841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22830411538 ↔ P 205473703841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22830411538 ≠ iter k 205473703841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2419: u = 11427 + 2419*32768 = 79277219, B = 45663678226, arrivals 164/210. -/
theorem cell14_arrivals :
    iter 164 45663678226 = 1 ∧ iter 210 410973104033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45663678226 ↔ P 410973104033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 45663678226 = iter 209 410973104033 := by
  decide +kernel
/-- Cell 16 at j = 2419: u = 27811 + 2419*131072 = 317090979, B = 182644403986, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 182644403986 = 1 ∧ iter 158 1643799635873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182644403986 ↔ P 1643799635873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1220380688. -/
theorem cell16_meet : iter 31 182644403986 = iter 31 1643799635873 := by
  decide +kernel
/-- Cell 17 at j = 2419: u = 224419 + 2419*262144 = 634350755, B = 365386034962, arrivals 194/194. -/
theorem cell17_arrivals :
    iter 194 365386034962 = 1 ∧ iter 194 3288474314657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365386034962 ↔ P 3288474314657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 1146998. -/
theorem cell17_meet : iter 69 365386034962 = iter 69 3288474314657 := by
  decide +kernel
/-- Cell 18 at j = 2419: u = 93347 + 2419*524288 = 1268346019, B = 730567307026, arrivals 222/233. -/
theorem cell18_arrivals :
    iter 222 730567307026 = 1 ∧ iter 233 6575105763233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730567307026 ↔ P 6575105763233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 730567307026 ≠ iter k 6575105763233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2419: u = 409824419 + 2419*452984832 = 1096180133027, B = 631399756623634, arrivals 200/314. -/
theorem cell28_arrivals :
    iter 200 631399756623634 = 1 ∧ iter 314 5682597809612705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631399756623634 ↔ P 5682597809612705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 313, value 2. -/
theorem cell28_meet : iter 313 631399756623634 = iter 313 5682597809612705 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2419: [6, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 178405138 ≠ iter k 1605646241 ∧
    iter k 1427173138 ≠ iter k 12844558241 ∧
    iter k 11418496786 ≠ iter k 102766471073 ∧
    iter k 22830411538 ≠ iter k 205473703841 ∧
    iter k 730567307026 ≠ iter k 6575105763233 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2419
