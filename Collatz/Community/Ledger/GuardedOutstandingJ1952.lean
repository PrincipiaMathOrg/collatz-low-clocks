set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1952.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1952, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1952 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1952.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1952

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










/-- Cell 0 at j = 1952: u = 0 + 1952*2 = 3904, B = 2248786, arrivals 91/175. -/
theorem cell0_arrivals :
    iter 91 2248786 = 1 ∧ iter 175 20239073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2248786 ↔ P 20239073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2248786 = iter 174 20239073 := by
  decide +kernel
/-- Cell 1 at j = 1952: u = 1 + 1952*4 = 7809, B = 4498066, arrivals 119/108. -/
theorem cell1_arrivals :
    iter 119 4498066 = 1 ∧ iter 108 40482593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4498066 ↔ P 40482593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4498066 ≠ iter k 40482593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1952: u = 7 + 1952*8 = 15623, B = 8998930, arrivals 120/93. -/
theorem cell2_arrivals :
    iter 120 8998930 = 1 ∧ iter 93 80990369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8998930 ↔ P 80990369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8998930 ≠ iter k 80990369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1952: u = 11 + 1952*16 = 31243, B = 17996050, arrivals 113/162. -/
theorem cell3_arrivals :
    iter 113 17996050 = 1 ∧ iter 162 161964449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17996050 ↔ P 161964449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17996050 ≠ iter k 161964449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1952: u = 19 + 1952*32 = 62483, B = 35990290, arrivals 79/111. -/
theorem cell4_arrivals :
    iter 79 35990290 = 1 ∧ iter 111 323912609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35990290 ↔ P 323912609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 35990290 = iter 110 323912609 := by
  decide +kernel
/-- Cell 5 at j = 1952: u = 3 + 1952*64 = 124931, B = 71960338, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 71960338 = 1 ∧ iter 112 647643041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71960338 ↔ P 647643041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 70, value 247016. -/
theorem cell5_meet : iter 70 71960338 = iter 70 647643041 := by
  decide +kernel
/-- Cell 6 at j = 1952: u = 99 + 1952*128 = 249955, B = 143974162, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 143974162 = 1 ∧ iter 151 1295767457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143974162 ↔ P 1295767457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 2164493. -/
theorem cell6_meet : iter 33 143974162 = iter 33 1295767457 := by
  decide +kernel
/-- Cell 7 at j = 1952: u = 35 + 1952*256 = 499747, B = 287854354, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 287854354 = 1 ∧ iter 152 2590689185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287854354 ↔ P 2590689185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28817939. -/
theorem cell7_meet : iter 16 287854354 = iter 16 2590689185 := by
  decide +kernel
/-- Cell 8 at j = 1952: u = 419 + 1952*512 = 999843, B = 575909650, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 575909650 = 1 ∧ iter 172 5183186849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575909650 ↔ P 5183186849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 43241996. -/
theorem cell8_meet : iter 18 575909650 = iter 18 5183186849 := by
  decide +kernel
/-- Cell 9 at j = 1952: u = 675 + 1952*1024 = 1999523, B = 1151725330, arrivals 84/173. -/
theorem cell9_arrivals :
    iter 84 1151725330 = 1 ∧ iter 173 10365527969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151725330 ↔ P 10365527969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1151725330 ≠ iter k 10365527969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1952: u = 163 + 1952*2048 = 3997859, B = 2302766866, arrivals 101/136. -/
theorem cell10_arrivals :
    iter 101 2302766866 = 1 ∧ iter 136 20724901793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2302766866 ↔ P 20724901793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2302766866 ≠ iter k 20724901793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1952: u = 1187 + 1952*4096 = 7996579, B = 4606029586, arrivals 156/86. -/
theorem cell11_arrivals :
    iter 156 4606029586 = 1 ∧ iter 86 41454266273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4606029586 ↔ P 41454266273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4606029586 = iter 155 41454266273 := by
  decide +kernel
/-- Cell 12 at j = 1952: u = 7331 + 1952*8192 = 15998115, B = 9214914322, arrivals 279/119. -/
theorem cell12_arrivals :
    iter 279 9214914322 = 1 ∧ iter 119 82934228897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9214914322 ↔ P 82934228897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 278, value 2. -/
theorem cell12_meet : iter 278 9214914322 = iter 278 82934228897 := by
  decide +kernel
/-- Cell 13 at j = 1952: u = 3235 + 1952*16384 = 31984803, B = 18423246610, arrivals 104/161. -/
theorem cell13_arrivals :
    iter 104 18423246610 = 1 ∧ iter 161 165809219489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18423246610 ↔ P 165809219489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18423246610 ≠ iter k 165809219489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1952: u = 11427 + 1952*32768 = 63974563, B = 36849348370, arrivals 124/197. -/
theorem cell14_arrivals :
    iter 124 36849348370 = 1 ∧ iter 197 331644135329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36849348370 ↔ P 331644135329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36849348370 ≠ iter k 331644135329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1952: u = 27811 + 1952*131072 = 255880355, B = 147387084562, arrivals 199/207. -/
theorem cell16_arrivals :
    iter 199 147387084562 = 1 ∧ iter 207 1326483761057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147387084562 ↔ P 1326483761057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 147387084562 = iter 206 1326483761057 := by
  decide +kernel
/-- Cell 17 at j = 1952: u = 224419 + 1952*262144 = 511929507, B = 294871396114, arrivals 124/208. -/
theorem cell17_arrivals :
    iter 124 294871396114 = 1 ∧ iter 208 2653842565025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294871396114 ↔ P 2653842565025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 294871396114 = iter 207 2653842565025 := by
  decide +kernel
/-- Cell 18 at j = 1952: u = 93347 + 1952*524288 = 1023503523, B = 589538029330, arrivals 182/201. -/
theorem cell18_arrivals :
    iter 182 589538029330 = 1 ∧ iter 201 5305842263969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589538029330 ↔ P 5305842263969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 589538029330 ≠ iter k 5305842263969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1952: u = 409824419 + 1952*452984832 = 884636216483, B = 509550460694290, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 509550460694290 = 1 ∧ iter 214 4585954146248609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509550460694290 ↔ P 4585954146248609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 89771805803. -/
theorem cell28_meet : iter 41 509550460694290 = iter 41 4585954146248609 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1952: [1, 2, 3, 9, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4498066 ≠ iter k 40482593 ∧
    iter k 8998930 ≠ iter k 80990369 ∧
    iter k 17996050 ≠ iter k 161964449 ∧
    iter k 1151725330 ≠ iter k 10365527969 ∧
    iter k 2302766866 ≠ iter k 20724901793 ∧
    iter k 18423246610 ≠ iter k 165809219489 ∧
    iter k 36849348370 ≠ iter k 331644135329 ∧
    iter k 589538029330 ≠ iter k 5305842263969 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1952
