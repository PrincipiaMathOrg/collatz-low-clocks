set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3114.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3114, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3114 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3114.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3114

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










/-- Cell 0 at j = 3114: u = 0 + 3114*2 = 6228, B = 3587410, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 3587410 = 1 ∧ iter 152 32286689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3587410 ↔ P 32286689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 323597. -/
theorem cell0_meet : iter 32 3587410 = iter 32 32286689 := by
  decide +kernel
/-- Cell 1 at j = 3114: u = 1 + 3114*4 = 12457, B = 7175314, arrivals 153/134. -/
theorem cell1_arrivals :
    iter 153 7175314 = 1 ∧ iter 134 64577825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7175314 ↔ P 64577825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7175314 ≠ iter k 64577825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3114: u = 7 + 3114*8 = 24919, B = 14353426, arrivals 127/149. -/
theorem cell2_arrivals :
    iter 127 14353426 = 1 ∧ iter 149 129180833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14353426 ↔ P 129180833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 14353426 = iter 148 129180833 := by
  decide +kernel
/-- Cell 3 at j = 3114: u = 11 + 3114*16 = 49835, B = 28705042, arrivals 150/174. -/
theorem cell3_arrivals :
    iter 150 28705042 = 1 ∧ iter 174 258345377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28705042 ↔ P 258345377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 28705042 = iter 173 258345377 := by
  decide +kernel
/-- Cell 4 at j = 3114: u = 19 + 3114*32 = 99667, B = 57408274, arrivals 129/156. -/
theorem cell4_arrivals :
    iter 129 57408274 = 1 ∧ iter 156 516674465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57408274 ↔ P 516674465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57408274 ≠ iter k 516674465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3114: u = 3 + 3114*64 = 199299, B = 114796306, arrivals 130/176. -/
theorem cell5_arrivals :
    iter 130 114796306 = 1 ∧ iter 176 1033166753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114796306 ↔ P 1033166753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 114796306 = iter 175 1033166753 := by
  decide +kernel
/-- Cell 6 at j = 3114: u = 99 + 3114*128 = 398691, B = 229646098, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 229646098 = 1 ∧ iter 104 2066814881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229646098 ↔ P 2066814881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 19398269. -/
theorem cell6_meet : iter 21 229646098 = iter 21 2066814881 := by
  decide +kernel
/-- Cell 7 at j = 3114: u = 35 + 3114*256 = 797219, B = 459198226, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 459198226 = 1 ∧ iter 159 4132784033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459198226 ↔ P 4132784033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 41421233. -/
theorem cell7_meet : iter 32 459198226 = iter 32 4132784033 := by
  decide +kernel
/-- Cell 8 at j = 3114: u = 419 + 3114*512 = 1594787, B = 918597394, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 918597394 = 1 ∧ iter 187 8267376545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918597394 ↔ P 8267376545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 232782518. -/
theorem cell8_meet : iter 21 918597394 = iter 21 8267376545 := by
  decide +kernel
/-- Cell 9 at j = 3114: u = 675 + 3114*1024 = 3189411, B = 1837100818, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1837100818 = 1 ∧ iter 156 16533907361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1837100818 ↔ P 16533907361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 49100051. -/
theorem cell9_meet : iter 29 1837100818 = iter 29 16533907361 := by
  decide +kernel
/-- Cell 10 at j = 3114: u = 163 + 3114*2048 = 6377635, B = 3673517842, arrivals 154/143. -/
theorem cell10_arrivals :
    iter 154 3673517842 = 1 ∧ iter 143 33061660577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3673517842 ↔ P 33061660577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3673517842 ≠ iter k 33061660577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3114: u = 1187 + 3114*4096 = 12756131, B = 7347531538, arrivals 247/136. -/
theorem cell11_arrivals :
    iter 247 7347531538 = 1 ∧ iter 136 66127783841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7347531538 ↔ P 66127783841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7347531538 ≠ iter k 66127783841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3114: u = 7331 + 3114*8192 = 25517219, B = 14697918226, arrivals 164/159. -/
theorem cell12_arrivals :
    iter 164 14697918226 = 1 ∧ iter 159 132281264033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14697918226 ↔ P 132281264033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14697918226 ≠ iter k 132281264033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3114: u = 3235 + 3114*16384 = 51023011, B = 29389254418, arrivals 157/146. -/
theorem cell13_arrivals :
    iter 157 29389254418 = 1 ∧ iter 146 264503289761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29389254418 ↔ P 264503289761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29389254418 ≠ iter k 264503289761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3114: u = 11427 + 3114*32768 = 102050979, B = 58781363986, arrivals 147/288. -/
theorem cell14_arrivals :
    iter 147 58781363986 = 1 ∧ iter 288 529032275873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58781363986 ↔ P 529032275873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58781363986 ≠ iter k 529032275873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3114: u = 27811 + 3114*131072 = 408186019, B = 235115147026, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 235115147026 = 1 ∧ iter 149 2116036323233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235115147026 ↔ P 2116036323233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 497066645. -/
theorem cell16_meet : iter 39 235115147026 = iter 39 2116036323233 := by
  decide +kernel
/-- Cell 17 at j = 3114: u = 224419 + 3114*262144 = 816540835, B = 470327521042, arrivals 104/142. -/
theorem cell17_arrivals :
    iter 104 470327521042 = 1 ∧ iter 142 4232947689377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470327521042 ↔ P 4232947689377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 470327521042 = iter 141 4232947689377 := by
  decide +kernel
/-- Cell 18 at j = 3114: u = 93347 + 3114*524288 = 1632726179, B = 940450279186, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 940450279186 = 1 ∧ iter 162 8464052512673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940450279186 ↔ P 8464052512673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 2214155. -/
theorem cell18_meet : iter 71 940450279186 = iter 71 8464052512673 := by
  decide +kernel
/-- Cell 28 at j = 3114: u = 409824419 + 3114*452984832 = 1411004591267, B = 812738644569874, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 812738644569874 = 1 ∧ iter 170 7314647801128865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812738644569874 ↔ P 7314647801128865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 98, value 1841085983. -/
theorem cell28_meet : iter 98 812738644569874 = iter 98 7314647801128865 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3114: [1, 4, 10, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7175314 ≠ iter k 64577825 ∧
    iter k 57408274 ≠ iter k 516674465 ∧
    iter k 3673517842 ≠ iter k 33061660577 ∧
    iter k 7347531538 ≠ iter k 66127783841 ∧
    iter k 14697918226 ≠ iter k 132281264033 ∧
    iter k 29389254418 ≠ iter k 264503289761 ∧
    iter k 58781363986 ≠ iter k 529032275873 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3114
