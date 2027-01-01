set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3476.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3476, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3476 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3476.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3476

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










/-- Cell 0 at j = 3476: u = 0 + 3476*2 = 6952, B = 4004434, arrivals 168/160. -/
theorem cell0_arrivals :
    iter 168 4004434 = 1 ∧ iter 160 36039905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4004434 ↔ P 36039905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4004434 = iter 167 36039905 := by
  decide +kernel
/-- Cell 1 at j = 3476: u = 1 + 3476*4 = 13905, B = 8009362, arrivals 96/169. -/
theorem cell1_arrivals :
    iter 96 8009362 = 1 ∧ iter 169 72084257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8009362 ↔ P 72084257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8009362 ≠ iter k 72084257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3476: u = 7 + 3476*8 = 27815, B = 16021522, arrivals 67/67. -/
theorem cell2_arrivals :
    iter 67 16021522 = 1 ∧ iter 67 144193697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16021522 ↔ P 144193697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 180650. -/
theorem cell2_meet : iter 35 16021522 = iter 35 144193697 := by
  decide +kernel
/-- Cell 3 at j = 3476: u = 11 + 3476*16 = 55627, B = 32041234, arrivals 209/209. -/
theorem cell3_arrivals :
    iter 209 32041234 = 1 ∧ iter 209 288371105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32041234 ↔ P 288371105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 685865. -/
theorem cell3_meet : iter 42 32041234 = iter 42 288371105 := by
  decide +kernel
/-- Cell 4 at j = 3476: u = 19 + 3476*32 = 111251, B = 64080658, arrivals 83/210. -/
theorem cell4_arrivals :
    iter 83 64080658 = 1 ∧ iter 210 576725921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64080658 ↔ P 576725921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64080658 ≠ iter k 576725921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3476: u = 3 + 3476*64 = 222467, B = 128141074, arrivals 173/165. -/
theorem cell5_arrivals :
    iter 173 128141074 = 1 ∧ iter 165 1153269665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128141074 ↔ P 1153269665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 128141074 = iter 172 1153269665 := by
  decide +kernel
/-- Cell 6 at j = 3476: u = 99 + 3476*128 = 445027, B = 256335634, arrivals 136/128. -/
theorem cell6_arrivals :
    iter 136 256335634 = 1 ∧ iter 128 2307020705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256335634 ↔ P 2307020705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 256335634 = iter 135 2307020705 := by
  decide +kernel
/-- Cell 7 at j = 3476: u = 35 + 3476*256 = 889891, B = 512577298, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 512577298 = 1 ∧ iter 137 4613195681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512577298 ↔ P 4613195681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51315608. -/
theorem cell7_meet : iter 16 512577298 = iter 16 4613195681 := by
  decide +kernel
/-- Cell 8 at j = 3476: u = 419 + 3476*512 = 1780131, B = 1025355538, arrivals 195/130. -/
theorem cell8_arrivals :
    iter 195 1025355538 = 1 ∧ iter 130 9228199841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025355538 ↔ P 9228199841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1025355538 ≠ iter k 9228199841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3476: u = 675 + 3476*1024 = 3560099, B = 2050617106, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 2050617106 = 1 ∧ iter 88 18455553953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2050617106 ↔ P 18455553953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 34682357. -/
theorem cell9_meet : iter 36 2050617106 = iter 36 18455553953 := by
  decide +kernel
/-- Cell 10 at j = 3476: u = 163 + 3476*2048 = 7119011, B = 4100550418, arrivals 75/170. -/
theorem cell10_arrivals :
    iter 75 4100550418 = 1 ∧ iter 170 36904953761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4100550418 ↔ P 36904953761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4100550418 ≠ iter k 36904953761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3476: u = 1187 + 3476*4096 = 14238883, B = 8201596690, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8201596690 = 1 ∧ iter 141 73814370209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8201596690 ↔ P 73814370209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 81371. -/
theorem cell11_meet : iter 61 8201596690 = iter 61 73814370209 := by
  decide +kernel
/-- Cell 12 at j = 3476: u = 7331 + 3476*8192 = 28482723, B = 16406048530, arrivals 123/126. -/
theorem cell12_arrivals :
    iter 123 16406048530 = 1 ∧ iter 126 147654436769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16406048530 ↔ P 147654436769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16406048530 ≠ iter k 147654436769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3476: u = 3235 + 3476*16384 = 56954019, B = 32805515026, arrivals 181/219. -/
theorem cell13_arrivals :
    iter 181 32805515026 = 1 ∧ iter 219 295249635233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32805515026 ↔ P 295249635233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 32805515026 = iter 218 295249635233 := by
  decide +kernel
/-- Cell 14 at j = 3476: u = 11427 + 3476*32768 = 113912995, B = 65613885202, arrivals 109/190. -/
theorem cell14_arrivals :
    iter 109 65613885202 = 1 ∧ iter 190 590524966817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65613885202 ↔ P 590524966817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65613885202 ≠ iter k 590524966817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3476: u = 27811 + 3476*131072 = 455634083, B = 262445231890, arrivals 111/176. -/
theorem cell16_arrivals :
    iter 111 262445231890 = 1 ∧ iter 176 2362007087009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262445231890 ↔ P 2362007087009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262445231890 ≠ iter k 2362007087009 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3476: u = 224419 + 3476*262144 = 911436963, B = 524987690770, arrivals 147/212. -/
theorem cell17_arrivals :
    iter 147 524987690770 = 1 ∧ iter 212 4724889216929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524987690770 ↔ P 4724889216929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 524987690770 ≠ iter k 4724889216929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3476: u = 93347 + 3476*524288 = 1822518435, B = 1049770618642, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 1049770618642 = 1 ∧ iter 197 9447935567777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049770618642 ↔ P 9447935567777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 7314797. -/
theorem cell18_meet : iter 52 1049770618642 = iter 52 9447935567777 := by
  decide +kernel
/-- Cell 28 at j = 3476: u = 409824419 + 3476*452984832 = 1574985100451, B = 907191417859858, arrivals 256/218. -/
theorem cell28_arrivals :
    iter 256 907191417859858 = 1 ∧ iter 218 8164722760738721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907191417859858 ↔ P 8164722760738721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 907191417859858 = iter 255 8164722760738721 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3476: [1, 4, 8, 10, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8009362 ≠ iter k 72084257 ∧
    iter k 64080658 ≠ iter k 576725921 ∧
    iter k 1025355538 ≠ iter k 9228199841 ∧
    iter k 4100550418 ≠ iter k 36904953761 ∧
    iter k 16406048530 ≠ iter k 147654436769 ∧
    iter k 65613885202 ≠ iter k 590524966817 ∧
    iter k 262445231890 ≠ iter k 2362007087009 ∧
    iter k 524987690770 ≠ iter k 4724889216929 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3476
