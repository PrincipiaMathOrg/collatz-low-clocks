set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 743.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 743, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 743 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 743.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ743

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










/-- Cell 0 at j = 743: u = 0 + 743*2 = 1486, B = 856018, arrivals 69/53. -/
theorem cell0_arrivals :
    iter 69 856018 = 1 ∧ iter 53 7704161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856018 ↔ P 7704161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 68, value 2. -/
theorem cell0_meet : iter 68 856018 = iter 68 7704161 := by
  decide +kernel
/-- Cell 1 at j = 743: u = 1 + 743*4 = 2973, B = 1712530, arrivals 143/105. -/
theorem cell1_arrivals :
    iter 143 1712530 = 1 ∧ iter 105 15412769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1712530 ↔ P 15412769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 1712530 = iter 142 15412769 := by
  decide +kernel
/-- Cell 2 at j = 743: u = 7 + 743*8 = 5951, B = 3427858, arrivals 60/117. -/
theorem cell2_arrivals :
    iter 60 3427858 = 1 ∧ iter 117 30850721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3427858 ↔ P 30850721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3427858 ≠ iter k 30850721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 743: u = 11 + 743*16 = 11899, B = 6853906, arrivals 88/126. -/
theorem cell3_arrivals :
    iter 88 6853906 = 1 ∧ iter 126 61685153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6853906 ↔ P 61685153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 6853906 = iter 125 61685153 := by
  decide +kernel
/-- Cell 4 at j = 743: u = 19 + 743*32 = 23795, B = 13706002, arrivals 111/146. -/
theorem cell4_arrivals :
    iter 111 13706002 = 1 ∧ iter 146 123354017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13706002 ↔ P 123354017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13706002 ≠ iter k 123354017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 743: u = 3 + 743*64 = 47555, B = 27391762, arrivals 147/112. -/
theorem cell5_arrivals :
    iter 147 27391762 = 1 ∧ iter 112 246525857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27391762 ↔ P 246525857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 27391762 ≠ iter k 246525857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 743: u = 99 + 743*128 = 95203, B = 54837010, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 54837010 = 1 ∧ iter 110 493533089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54837010 ↔ P 493533089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 660278. -/
theorem cell6_meet : iter 46 54837010 = iter 46 493533089 := by
  decide +kernel
/-- Cell 7 at j = 743: u = 35 + 743*256 = 190243, B = 109580050, arrivals 92/176. -/
theorem cell7_arrivals :
    iter 92 109580050 = 1 ∧ iter 176 986220449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109580050 ↔ P 986220449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 109580050 = iter 175 986220449 := by
  decide +kernel
/-- Cell 8 at j = 743: u = 419 + 743*512 = 380835, B = 219361042, arrivals 123/169. -/
theorem cell8_arrivals :
    iter 123 219361042 = 1 ∧ iter 169 1974249377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219361042 ↔ P 1974249377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 168, value 2. -/
theorem cell8_meet : iter 168 219361042 = iter 168 1974249377 := by
  decide +kernel
/-- Cell 9 at j = 743: u = 675 + 743*1024 = 761507, B = 438628114, arrivals 124/151. -/
theorem cell9_arrivals :
    iter 124 438628114 = 1 ∧ iter 151 3947653025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438628114 ↔ P 3947653025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 438628114 ≠ iter k 3947653025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 743: u = 163 + 743*2048 = 1521827, B = 876572434, arrivals 87/179. -/
theorem cell10_arrivals :
    iter 87 876572434 = 1 ∧ iter 179 7889151905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876572434 ↔ P 7889151905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 876572434 = iter 178 7889151905 := by
  decide +kernel
/-- Cell 11 at j = 743: u = 1187 + 743*4096 = 3044515, B = 1753640722, arrivals 191/134. -/
theorem cell11_arrivals :
    iter 191 1753640722 = 1 ∧ iter 134 15782766497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1753640722 ↔ P 15782766497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1753640722 ≠ iter k 15782766497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 743: u = 7331 + 743*8192 = 6093987, B = 3510136594, arrivals 127/173. -/
theorem cell12_arrivals :
    iter 127 3510136594 = 1 ∧ iter 173 31591229345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3510136594 ↔ P 31591229345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 3510136594 = iter 172 31591229345 := by
  decide +kernel
/-- Cell 13 at j = 743: u = 3235 + 743*16384 = 12176547, B = 7013691154, arrivals 155/166. -/
theorem cell13_arrivals :
    iter 155 7013691154 = 1 ∧ iter 166 63123220385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7013691154 ↔ P 63123220385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7013691154 ≠ iter k 63123220385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 743: u = 11427 + 743*32768 = 24358051, B = 14030237458, arrivals 167/183. -/
theorem cell14_arrivals :
    iter 167 14030237458 = 1 ∧ iter 183 126272137121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14030237458 ↔ P 126272137121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 14030237458 = iter 182 126272137121 := by
  decide +kernel
/-- Cell 16 at j = 743: u = 27811 + 743*131072 = 97414307, B = 56110640914, arrivals 139/150. -/
theorem cell16_arrivals :
    iter 139 56110640914 = 1 ∧ iter 150 504995768225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56110640914 ↔ P 504995768225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 56110640914 ≠ iter k 504995768225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 743: u = 224419 + 743*262144 = 194997411, B = 112318508818, arrivals 132/186. -/
theorem cell17_arrivals :
    iter 132 112318508818 = 1 ∧ iter 186 1010866579361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112318508818 ↔ P 1010866579361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 112318508818 = iter 185 1010866579361 := by
  decide +kernel
/-- Cell 18 at j = 743: u = 93347 + 743*524288 = 389639331, B = 224432254738, arrivals 141/155. -/
theorem cell18_arrivals :
    iter 141 224432254738 = 1 ∧ iter 155 2019890292641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224432254738 ↔ P 2019890292641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2. -/
theorem cell18_meet : iter 154 224432254738 = iter 154 2019890292641 := by
  decide +kernel
/-- Cell 28 at j = 743: u = 409824419 + 743*452984832 = 336977554595, B = 194099071446802, arrivals 192/203. -/
theorem cell28_arrivals :
    iter 192 194099071446802 = 1 ∧ iter 203 1746891643021217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194099071446802 ↔ P 1746891643021217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 194099071446802 ≠ iter k 1746891643021217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 743: [2, 4, 5, 9, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3427858 ≠ iter k 30850721 ∧
    iter k 13706002 ≠ iter k 123354017 ∧
    iter k 27391762 ≠ iter k 246525857 ∧
    iter k 438628114 ≠ iter k 3947653025 ∧
    iter k 1753640722 ≠ iter k 15782766497 ∧
    iter k 7013691154 ≠ iter k 63123220385 ∧
    iter k 56110640914 ≠ iter k 504995768225 ∧
    iter k 194099071446802 ≠ iter k 1746891643021217 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ743
