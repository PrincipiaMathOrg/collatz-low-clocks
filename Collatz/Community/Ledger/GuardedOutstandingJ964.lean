set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 964.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 964, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 964 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 964.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ964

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










/-- Cell 0 at j = 964: u = 0 + 964*2 = 1928, B = 1110610, arrivals 109/125. -/
theorem cell0_arrivals :
    iter 109 1110610 = 1 ∧ iter 125 9995489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110610 ↔ P 9995489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 1110610 = iter 124 9995489 := by
  decide +kernel
/-- Cell 1 at j = 964: u = 1 + 964*4 = 3857, B = 2221714, arrivals 53/53. -/
theorem cell1_arrivals :
    iter 53 2221714 = 1 ∧ iter 53 19995425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2221714 ↔ P 19995425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 13196. -/
theorem cell1_meet : iter 28 2221714 = iter 28 19995425 := by
  decide +kernel
/-- Cell 2 at j = 964: u = 7 + 964*8 = 7719, B = 4446226, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 4446226 = 1 ∧ iter 119 40016033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4446226 ↔ P 40016033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 47. -/
theorem cell2_meet : iter 53 4446226 = iter 53 40016033 := by
  decide +kernel
/-- Cell 3 at j = 964: u = 11 + 964*16 = 15435, B = 8890642, arrivals 185/185. -/
theorem cell3_arrivals :
    iter 185 8890642 = 1 ∧ iter 185 80015777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8890642 ↔ P 80015777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 722585. -/
theorem cell3_meet : iter 48 8890642 = iter 48 80015777 := by
  decide +kernel
/-- Cell 4 at j = 964: u = 19 + 964*32 = 30867, B = 17779474, arrivals 148/167. -/
theorem cell4_arrivals :
    iter 148 17779474 = 1 ∧ iter 167 160015265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17779474 ↔ P 160015265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17779474 ≠ iter k 160015265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 964: u = 3 + 964*64 = 61699, B = 35538706, arrivals 130/84. -/
theorem cell5_arrivals :
    iter 130 35538706 = 1 ∧ iter 84 319848353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35538706 ↔ P 319848353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 35538706 = iter 129 319848353 := by
  decide +kernel
/-- Cell 6 at j = 964: u = 99 + 964*128 = 123491, B = 71130898, arrivals 85/150. -/
theorem cell6_arrivals :
    iter 85 71130898 = 1 ∧ iter 150 640178081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71130898 ↔ P 640178081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71130898 ≠ iter k 640178081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 964: u = 35 + 964*256 = 246819, B = 142167826, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 142167826 = 1 ∧ iter 116 1279510433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142167826 ↔ P 1279510433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14232836. -/
theorem cell7_meet : iter 16 142167826 = iter 16 1279510433 := by
  decide +kernel
/-- Cell 8 at j = 964: u = 419 + 964*512 = 493987, B = 284536594, arrivals 190/133. -/
theorem cell8_arrivals :
    iter 190 284536594 = 1 ∧ iter 133 2560829345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284536594 ↔ P 2560829345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 284536594 ≠ iter k 2560829345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 964: u = 675 + 964*1024 = 987811, B = 568979218, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 568979218 = 1 ∧ iter 134 5120812961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568979218 ↔ P 5120812961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 1028801. -/
theorem cell9_meet : iter 63 568979218 = iter 63 5120812961 := by
  decide +kernel
/-- Cell 10 at j = 964: u = 163 + 964*2048 = 1974435, B = 1137274642, arrivals 119/219. -/
theorem cell10_arrivals :
    iter 119 1137274642 = 1 ∧ iter 219 10235471777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137274642 ↔ P 10235471777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 1137274642 = iter 218 10235471777 := by
  decide +kernel
/-- Cell 11 at j = 964: u = 1187 + 964*4096 = 3949731, B = 2275045138, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 2275045138 = 1 ∧ iter 104 20475406241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2275045138 ↔ P 20475406241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 12174725. -/
theorem cell11_meet : iter 44 2275045138 = iter 44 20475406241 := by
  decide +kernel
/-- Cell 12 at j = 964: u = 7331 + 964*8192 = 7904419, B = 4552945426, arrivals 137/156. -/
theorem cell12_arrivals :
    iter 137 4552945426 = 1 ∧ iter 156 40976508833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4552945426 ↔ P 40976508833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4552945426 ≠ iter k 40976508833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 964: u = 3235 + 964*16384 = 15797411, B = 9099308818, arrivals 106/138. -/
theorem cell13_arrivals :
    iter 106 9099308818 = 1 ∧ iter 138 81893779361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9099308818 ↔ P 81893779361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 2. -/
theorem cell13_meet : iter 137 9099308818 = iter 137 81893779361 := by
  decide +kernel
/-- Cell 14 at j = 964: u = 11427 + 964*32768 = 31599779, B = 18201472786, arrivals 161/234. -/
theorem cell14_arrivals :
    iter 161 18201472786 = 1 ∧ iter 234 163813255073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18201472786 ↔ P 163813255073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18201472786 ≠ iter k 163813255073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 964: u = 27811 + 964*131072 = 126381219, B = 72795582226, arrivals 209/198. -/
theorem cell16_arrivals :
    iter 209 72795582226 = 1 ∧ iter 198 655160240033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72795582226 ↔ P 655160240033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 72795582226 ≠ iter k 655160240033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 964: u = 224419 + 964*262144 = 252931235, B = 145688391442, arrivals 96/207. -/
theorem cell17_arrivals :
    iter 96 145688391442 = 1 ∧ iter 207 1311195522977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145688391442 ↔ P 1311195522977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 145688391442 ≠ iter k 1311195522977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 964: u = 93347 + 964*524288 = 505506979, B = 291172019986, arrivals 127/227. -/
theorem cell18_arrivals :
    iter 127 291172019986 = 1 ∧ iter 227 2620548179873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291172019986 ↔ P 2620548179873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 291172019986 = iter 226 2620548179873 := by
  decide +kernel
/-- Cell 28 at j = 964: u = 409824419 + 964*452984832 = 437087202467, B = 251762228621074, arrivals 392/392. -/
theorem cell28_arrivals :
    iter 392 251762228621074 = 1 ∧ iter 392 2265860057589665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251762228621074 ↔ P 2265860057589665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 91, value 8111126891. -/
theorem cell28_meet : iter 91 251762228621074 = iter 91 2265860057589665 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 964: [4, 6, 8, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17779474 ≠ iter k 160015265 ∧
    iter k 71130898 ≠ iter k 640178081 ∧
    iter k 284536594 ≠ iter k 2560829345 ∧
    iter k 4552945426 ≠ iter k 40976508833 ∧
    iter k 18201472786 ≠ iter k 163813255073 ∧
    iter k 72795582226 ≠ iter k 655160240033 ∧
    iter k 145688391442 ≠ iter k 1311195522977 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ964
