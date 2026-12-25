set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2739.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2739, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2739 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2739.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2739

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










/-- Cell 0 at j = 2739: u = 0 + 2739*2 = 5478, B = 3155410, arrivals 155/155. -/
theorem cell0_arrivals :
    iter 155 3155410 = 1 ∧ iter 155 28398689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3155410 ↔ P 28398689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 8444. -/
theorem cell0_meet : iter 45 3155410 = iter 45 28398689 := by
  decide +kernel
/-- Cell 1 at j = 2739: u = 1 + 2739*4 = 10957, B = 6311314, arrivals 110/118. -/
theorem cell1_arrivals :
    iter 110 6311314 = 1 ∧ iter 118 56801825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6311314 ↔ P 56801825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6311314 = iter 117 56801825 := by
  decide +kernel
/-- Cell 2 at j = 2739: u = 7 + 2739*8 = 21919, B = 12625426, arrivals 87/168. -/
theorem cell2_arrivals :
    iter 87 12625426 = 1 ∧ iter 168 113628833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12625426 ↔ P 113628833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12625426 ≠ iter k 113628833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2739: u = 11 + 2739*16 = 43835, B = 25249042, arrivals 150/88. -/
theorem cell3_arrivals :
    iter 150 25249042 = 1 ∧ iter 88 227241377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25249042 ↔ P 227241377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 25249042 = iter 149 227241377 := by
  decide +kernel
/-- Cell 4 at j = 2739: u = 19 + 2739*32 = 87667, B = 50496274, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 50496274 = 1 ∧ iter 89 454466465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50496274 ↔ P 454466465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 337403. -/
theorem cell4_meet : iter 31 50496274 = iter 31 454466465 := by
  decide +kernel
/-- Cell 5 at j = 2739: u = 3 + 2739*64 = 175299, B = 100972306, arrivals 122/152. -/
theorem cell5_arrivals :
    iter 122 100972306 = 1 ∧ iter 152 908750753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100972306 ↔ P 908750753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 100972306 = iter 151 908750753 := by
  decide +kernel
/-- Cell 6 at j = 2739: u = 99 + 2739*128 = 350691, B = 201998098, arrivals 153/161. -/
theorem cell6_arrivals :
    iter 153 201998098 = 1 ∧ iter 161 1817982881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201998098 ↔ P 1817982881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 201998098 = iter 160 1817982881 := by
  decide +kernel
/-- Cell 7 at j = 2739: u = 35 + 2739*256 = 701219, B = 403902226, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 403902226 = 1 ∧ iter 135 3635120033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403902226 ↔ P 3635120033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 136470926. -/
theorem cell7_meet : iter 19 403902226 = iter 19 3635120033 := by
  decide +kernel
/-- Cell 8 at j = 2739: u = 419 + 2739*512 = 1402787, B = 808005394, arrivals 155/166. -/
theorem cell8_arrivals :
    iter 155 808005394 = 1 ∧ iter 166 7272048545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808005394 ↔ P 7272048545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 808005394 ≠ iter k 7272048545 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2739: u = 675 + 2739*1024 = 2805411, B = 1615916818, arrivals 175/267. -/
theorem cell9_arrivals :
    iter 175 1615916818 = 1 ∧ iter 267 14543251361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1615916818 ↔ P 14543251361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 266, value 2. -/
theorem cell9_meet : iter 266 1615916818 = iter 266 14543251361 := by
  decide +kernel
/-- Cell 10 at j = 2739: u = 163 + 2739*2048 = 5609635, B = 3231149842, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 3231149842 = 1 ∧ iter 111 29080348577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3231149842 ↔ P 29080348577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 31, value 2398853. -/
theorem cell10_meet : iter 31 3231149842 = iter 31 29080348577 := by
  decide +kernel
/-- Cell 11 at j = 2739: u = 1187 + 2739*4096 = 11220131, B = 6462795538, arrivals 101/166. -/
theorem cell11_arrivals :
    iter 101 6462795538 = 1 ∧ iter 166 58165159841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6462795538 ↔ P 58165159841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6462795538 ≠ iter k 58165159841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2739: u = 7331 + 2739*8192 = 22445219, B = 12928446226, arrivals 97/186. -/
theorem cell12_arrivals :
    iter 97 12928446226 = 1 ∧ iter 186 116356016033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12928446226 ↔ P 116356016033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12928446226 ≠ iter k 116356016033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2739: u = 3235 + 2739*16384 = 44879011, B = 25850310418, arrivals 149/130. -/
theorem cell13_arrivals :
    iter 149 25850310418 = 1 ∧ iter 130 232652793761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25850310418 ↔ P 232652793761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25850310418 ≠ iter k 232652793761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2739: u = 11427 + 2739*32768 = 89762979, B = 51703475986, arrivals 299/169. -/
theorem cell14_arrivals :
    iter 299 51703475986 = 1 ∧ iter 169 465331283873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51703475986 ↔ P 465331283873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 298, value 2. -/
theorem cell14_meet : iter 298 51703475986 = iter 298 465331283873 := by
  decide +kernel
/-- Cell 16 at j = 2739: u = 27811 + 2739*131072 = 359034019, B = 206803595026, arrivals 269/269. -/
theorem cell16_arrivals :
    iter 269 206803595026 = 1 ∧ iter 269 1861232355233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206803595026 ↔ P 1861232355233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 6995392328. -/
theorem cell16_meet : iter 35 206803595026 = iter 35 1861232355233 := by
  decide +kernel
/-- Cell 17 at j = 2739: u = 224419 + 2739*262144 = 718236835, B = 413704417042, arrivals 175/210. -/
theorem cell17_arrivals :
    iter 175 413704417042 = 1 ∧ iter 210 3723339753377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413704417042 ↔ P 3723339753377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 413704417042 ≠ iter k 3723339753377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2739: u = 93347 + 2739*524288 = 1436118179, B = 827204071186, arrivals 203/146. -/
theorem cell18_arrivals :
    iter 203 827204071186 = 1 ∧ iter 146 7444836640673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827204071186 ↔ P 7444836640673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 827204071186 ≠ iter k 7444836640673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2739: u = 409824419 + 2739*452984832 = 1241135279267, B = 714893920857874, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 714893920857874 = 1 ∧ iter 216 6434045287720865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714893920857874 ↔ P 6434045287720865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 151309334090. -/
theorem cell28_meet : iter 55 714893920857874 = iter 55 6434045287720865 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2739: [2, 8, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12625426 ≠ iter k 113628833 ∧
    iter k 808005394 ≠ iter k 7272048545 ∧
    iter k 6462795538 ≠ iter k 58165159841 ∧
    iter k 12928446226 ≠ iter k 116356016033 ∧
    iter k 25850310418 ≠ iter k 232652793761 ∧
    iter k 413704417042 ≠ iter k 3723339753377 ∧
    iter k 827204071186 ≠ iter k 7444836640673 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2739
