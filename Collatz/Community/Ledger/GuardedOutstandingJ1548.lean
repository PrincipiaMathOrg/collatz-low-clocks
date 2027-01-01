set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1548.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1548, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1548 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1548.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1548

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










/-- Cell 0 at j = 1548: u = 0 + 1548*2 = 3096, B = 1783378, arrivals 97/151. -/
theorem cell0_arrivals :
    iter 97 1783378 = 1 ∧ iter 151 16050401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1783378 ↔ P 16050401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1783378 = iter 150 16050401 := by
  decide +kernel
/-- Cell 1 at j = 1548: u = 1 + 1548*4 = 6193, B = 3567250, arrivals 95/82. -/
theorem cell1_arrivals :
    iter 95 3567250 = 1 ∧ iter 82 32105249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3567250 ↔ P 32105249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3567250 ≠ iter k 32105249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1548: u = 7 + 1548*8 = 12391, B = 7137298, arrivals 153/99. -/
theorem cell2_arrivals :
    iter 153 7137298 = 1 ∧ iter 99 64235681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7137298 ↔ P 64235681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 7137298 = iter 152 64235681 := by
  decide +kernel
/-- Cell 3 at j = 1548: u = 11 + 1548*16 = 24779, B = 14272786, arrivals 154/168. -/
theorem cell3_arrivals :
    iter 154 14272786 = 1 ∧ iter 168 128455073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14272786 ↔ P 128455073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 14272786 = iter 167 128455073 := by
  decide +kernel
/-- Cell 4 at j = 1548: u = 19 + 1548*32 = 49555, B = 28543762, arrivals 109/117. -/
theorem cell4_arrivals :
    iter 109 28543762 = 1 ∧ iter 117 256893857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28543762 ↔ P 256893857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 28543762 = iter 116 256893857 := by
  decide +kernel
/-- Cell 5 at j = 1548: u = 3 + 1548*64 = 99075, B = 57067282, arrivals 86/56. -/
theorem cell5_arrivals :
    iter 86 57067282 = 1 ∧ iter 56 513605537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57067282 ↔ P 513605537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 85, value 2. -/
theorem cell5_meet : iter 85 57067282 = iter 85 513605537 := by
  decide +kernel
/-- Cell 6 at j = 1548: u = 99 + 1548*128 = 198243, B = 114188050, arrivals 149/149. -/
theorem cell6_arrivals :
    iter 149 114188050 = 1 ∧ iter 149 1027692449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114188050 ↔ P 1027692449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 6430331. -/
theorem cell6_meet : iter 20 114188050 = iter 20 1027692449 := by
  decide +kernel
/-- Cell 7 at j = 1548: u = 35 + 1548*256 = 396323, B = 228282130, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 228282130 = 1 ∧ iter 88 2054539169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228282130 ↔ P 2054539169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22853990. -/
theorem cell7_meet : iter 16 228282130 = iter 16 2054539169 := by
  decide +kernel
/-- Cell 8 at j = 1548: u = 419 + 1548*512 = 792995, B = 456765202, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 456765202 = 1 ∧ iter 140 4110886817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456765202 ↔ P 4110886817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 95375. -/
theorem cell8_meet : iter 36 456765202 = iter 36 4110886817 := by
  decide +kernel
/-- Cell 9 at j = 1548: u = 675 + 1548*1024 = 1585827, B = 913436434, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 913436434 = 1 ∧ iter 187 8220927905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913436434 ↔ P 8220927905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 579995. -/
theorem cell9_meet : iter 55 913436434 = iter 55 8220927905 := by
  decide +kernel
/-- Cell 10 at j = 1548: u = 163 + 1548*2048 = 3170467, B = 1826189074, arrivals 107/115. -/
theorem cell10_arrivals :
    iter 107 1826189074 = 1 ∧ iter 115 16435701665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1826189074 ↔ P 16435701665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 2. -/
theorem cell10_meet : iter 114 1826189074 = iter 114 16435701665 := by
  decide +kernel
/-- Cell 11 at j = 1548: u = 1187 + 1548*4096 = 6341795, B = 3652874002, arrivals 108/219. -/
theorem cell11_arrivals :
    iter 108 3652874002 = 1 ∧ iter 219 32875866017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3652874002 ↔ P 32875866017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3652874002 ≠ iter k 32875866017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1548: u = 7331 + 1548*8192 = 12688547, B = 7308603154, arrivals 125/163. -/
theorem cell12_arrivals :
    iter 125 7308603154 = 1 ∧ iter 163 65777428385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7308603154 ↔ P 65777428385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7308603154 = iter 162 65777428385 := by
  decide +kernel
/-- Cell 13 at j = 1548: u = 3235 + 1548*16384 = 25365667, B = 14610624274, arrivals 94/164. -/
theorem cell13_arrivals :
    iter 94 14610624274 = 1 ∧ iter 164 131495618465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14610624274 ↔ P 131495618465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 14610624274 = iter 163 131495618465 := by
  decide +kernel
/-- Cell 14 at j = 1548: u = 11427 + 1548*32768 = 50736291, B = 29224103698, arrivals 127/165. -/
theorem cell14_arrivals :
    iter 127 29224103698 = 1 ∧ iter 165 263016933281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29224103698 ↔ P 263016933281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 29224103698 = iter 164 263016933281 := by
  decide +kernel
/-- Cell 16 at j = 1548: u = 27811 + 1548*131072 = 202927267, B = 116886105874, arrivals 121/167. -/
theorem cell16_arrivals :
    iter 121 116886105874 = 1 ∧ iter 167 1051974952865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116886105874 ↔ P 1051974952865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 116886105874 = iter 166 1051974952865 := by
  decide +kernel
/-- Cell 17 at j = 1548: u = 224419 + 1548*262144 = 406023331, B = 233869438738, arrivals 149/179. -/
theorem cell17_arrivals :
    iter 149 233869438738 = 1 ∧ iter 179 2104824948641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233869438738 ↔ P 2104824948641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 233869438738 = iter 178 2104824948641 := by
  decide +kernel
/-- Cell 18 at j = 1548: u = 93347 + 1548*524288 = 811691171, B = 467534114578, arrivals 169/180. -/
theorem cell18_arrivals :
    iter 169 467534114578 = 1 ∧ iter 180 4207807031201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467534114578 ↔ P 4207807031201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 467534114578 ≠ iter k 4207807031201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1548: u = 409824419 + 1548*452984832 = 701630344355, B = 404139078348562, arrivals 174/258. -/
theorem cell28_arrivals :
    iter 174 404139078348562 = 1 ∧ iter 258 3637251705137057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404139078348562 ↔ P 3637251705137057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 404139078348562 = iter 257 3637251705137057 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1548: [1, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3567250 ≠ iter k 32105249 ∧
    iter k 3652874002 ≠ iter k 32875866017 ∧
    iter k 467534114578 ≠ iter k 4207807031201 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1548
