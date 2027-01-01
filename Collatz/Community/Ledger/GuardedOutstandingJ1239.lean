set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1239.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1239, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1239 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1239.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1239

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










/-- Cell 0 at j = 1239: u = 0 + 1239*2 = 2478, B = 1427410, arrivals 138/176. -/
theorem cell0_arrivals :
    iter 138 1427410 = 1 ∧ iter 176 12846689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1427410 ↔ P 12846689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 1427410 = iter 175 12846689 := by
  decide +kernel
/-- Cell 1 at j = 1239: u = 1 + 1239*4 = 4957, B = 2855314, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 2855314 = 1 ∧ iter 101 25697825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2855314 ↔ P 25697825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 173. -/
theorem cell1_meet : iter 79 2855314 = iter 79 25697825 := by
  decide +kernel
/-- Cell 2 at j = 1239: u = 7 + 1239*8 = 9919, B = 5713426, arrivals 86/178. -/
theorem cell2_arrivals :
    iter 86 5713426 = 1 ∧ iter 178 51420833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5713426 ↔ P 51420833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 5713426 = iter 177 51420833 := by
  decide +kernel
/-- Cell 3 at j = 1239: u = 11 + 1239*16 = 19835, B = 11425042, arrivals 95/71. -/
theorem cell3_arrivals :
    iter 95 11425042 = 1 ∧ iter 71 102825377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11425042 ↔ P 102825377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 11425042 = iter 94 102825377 := by
  decide +kernel
/-- Cell 4 at j = 1239: u = 19 + 1239*32 = 39667, B = 22848274, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 22848274 = 1 ∧ iter 142 205634465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22848274 ↔ P 205634465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 22848274 = iter 141 205634465 := by
  decide +kernel
/-- Cell 5 at j = 1239: u = 3 + 1239*64 = 79299, B = 45676306, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 45676306 = 1 ∧ iter 105 411086753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45676306 ↔ P 411086753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 9766298. -/
theorem cell5_meet : iter 26 45676306 = iter 26 411086753 := by
  decide +kernel
/-- Cell 6 at j = 1239: u = 99 + 1239*128 = 158691, B = 91406098, arrivals 106/144. -/
theorem cell6_arrivals :
    iter 106 91406098 = 1 ∧ iter 144 822654881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91406098 ↔ P 822654881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 91406098 = iter 143 822654881 := by
  decide +kernel
/-- Cell 7 at j = 1239: u = 35 + 1239*256 = 317219, B = 182718226, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 182718226 = 1 ∧ iter 137 1644464033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182718226 ↔ P 1644464033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 305219. -/
theorem cell7_meet : iter 33 182718226 = iter 33 1644464033 := by
  decide +kernel
/-- Cell 8 at j = 1239: u = 419 + 1239*512 = 634787, B = 365637394, arrivals 176/100. -/
theorem cell8_arrivals :
    iter 176 365637394 = 1 ∧ iter 100 3290736545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365637394 ↔ P 3290736545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 365637394 = iter 175 3290736545 := by
  decide +kernel
/-- Cell 9 at j = 1239: u = 675 + 1239*1024 = 1269411, B = 731180818, arrivals 101/185. -/
theorem cell9_arrivals :
    iter 101 731180818 = 1 ∧ iter 185 6580627361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731180818 ↔ P 6580627361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 731180818 = iter 184 6580627361 := by
  decide +kernel
/-- Cell 10 at j = 1239: u = 163 + 1239*2048 = 2537635, B = 1461677842, arrivals 186/175. -/
theorem cell10_arrivals :
    iter 186 1461677842 = 1 ∧ iter 175 13155100577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1461677842 ↔ P 13155100577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1461677842 ≠ iter k 13155100577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1239: u = 1187 + 1239*4096 = 5076131, B = 2923851538, arrivals 111/149. -/
theorem cell11_arrivals :
    iter 111 2923851538 = 1 ∧ iter 149 26314663841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2923851538 ↔ P 26314663841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 2923851538 = iter 148 26314663841 := by
  decide +kernel
/-- Cell 12 at j = 1239: u = 7331 + 1239*8192 = 10157219, B = 5850558226, arrivals 253/207. -/
theorem cell12_arrivals :
    iter 253 5850558226 = 1 ∧ iter 207 52655024033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5850558226 ↔ P 52655024033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 252, value 2. -/
theorem cell12_meet : iter 252 5850558226 = iter 252 52655024033 := by
  decide +kernel
/-- Cell 13 at j = 1239: u = 3235 + 1239*16384 = 20303011, B = 11694534418, arrivals 300/178. -/
theorem cell13_arrivals :
    iter 300 11694534418 = 1 ∧ iter 178 105250809761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11694534418 ↔ P 105250809761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 299, value 2. -/
theorem cell13_meet : iter 299 11694534418 = iter 299 105250809761 := by
  decide +kernel
/-- Cell 14 at j = 1239: u = 11427 + 1239*32768 = 40610979, B = 23391923986, arrivals 136/117. -/
theorem cell14_arrivals :
    iter 136 23391923986 = 1 ∧ iter 117 210527315873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23391923986 ↔ P 210527315873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23391923986 ≠ iter k 210527315873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1239: u = 27811 + 1239*131072 = 162426019, B = 93557387026, arrivals 181/116. -/
theorem cell16_arrivals :
    iter 181 93557387026 = 1 ∧ iter 116 842016483233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93557387026 ↔ P 842016483233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 93557387026 ≠ iter k 842016483233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1239: u = 224419 + 1239*262144 = 325020835, B = 187212001042, arrivals 155/109. -/
theorem cell17_arrivals :
    iter 155 187212001042 = 1 ∧ iter 109 1684908009377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187212001042 ↔ P 1684908009377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 187212001042 = iter 154 1684908009377 := by
  decide +kernel
/-- Cell 18 at j = 1239: u = 93347 + 1239*524288 = 649686179, B = 374219239186, arrivals 175/186. -/
theorem cell18_arrivals :
    iter 175 374219239186 = 1 ∧ iter 186 3367973152673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374219239186 ↔ P 3367973152673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 374219239186 ≠ iter k 3367973152673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1239: u = 409824419 + 1239*452984832 = 561658031267, B = 323515026009874, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 323515026009874 = 1 ∧ iter 172 2911635234088865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323515026009874 ↔ P 2911635234088865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 75995163920. -/
theorem cell28_meet : iter 39 323515026009874 = iter 39 2911635234088865 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1239: [10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1461677842 ≠ iter k 13155100577 ∧
    iter k 23391923986 ≠ iter k 210527315873 ∧
    iter k 93557387026 ≠ iter k 842016483233 ∧
    iter k 374219239186 ≠ iter k 3367973152673 :=
  ⟨cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1239
