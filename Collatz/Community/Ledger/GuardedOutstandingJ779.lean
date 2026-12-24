set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 779.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 779, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 779 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 779.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ779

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










/-- Cell 0 at j = 779: u = 0 + 779*2 = 1558, B = 897490, arrivals 131/66. -/
theorem cell0_arrivals :
    iter 131 897490 = 1 ∧ iter 66 8077409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897490 ↔ P 8077409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 897490 ≠ iter k 8077409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 779: u = 1 + 779*4 = 3117, B = 1795474, arrivals 78/151. -/
theorem cell1_arrivals :
    iter 78 1795474 = 1 ∧ iter 151 16159265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1795474 ↔ P 16159265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1795474 ≠ iter k 16159265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 779: u = 7 + 779*8 = 6239, B = 3593746, arrivals 152/63. -/
theorem cell2_arrivals :
    iter 152 3593746 = 1 ∧ iter 63 32343713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3593746 ↔ P 32343713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3593746 ≠ iter k 32343713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 779: u = 11 + 779*16 = 12475, B = 7185682, arrivals 64/153. -/
theorem cell3_arrivals :
    iter 64 7185682 = 1 ∧ iter 153 64671137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7185682 ↔ P 64671137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7185682 ≠ iter k 64671137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 779: u = 19 + 779*32 = 24947, B = 14369554, arrivals 70/146. -/
theorem cell4_arrivals :
    iter 70 14369554 = 1 ∧ iter 146 129325985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14369554 ↔ P 129325985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 14369554 = iter 145 129325985 := by
  decide +kernel
/-- Cell 5 at j = 779: u = 3 + 779*64 = 49859, B = 28718866, arrivals 101/71. -/
theorem cell5_arrivals :
    iter 101 28718866 = 1 ∧ iter 71 258469793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28718866 ↔ P 258469793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 2. -/
theorem cell5_meet : iter 100 28718866 = iter 100 258469793 := by
  decide +kernel
/-- Cell 6 at j = 779: u = 99 + 779*128 = 99811, B = 57491218, arrivals 213/151. -/
theorem cell6_arrivals :
    iter 213 57491218 = 1 ∧ iter 151 517420961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57491218 ↔ P 517420961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 212, value 2. -/
theorem cell6_meet : iter 212 57491218 = iter 212 517420961 := by
  decide +kernel
/-- Cell 7 at j = 779: u = 35 + 779*256 = 199459, B = 114888466, arrivals 176/184. -/
theorem cell7_arrivals :
    iter 176 114888466 = 1 ∧ iter 184 1033996193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114888466 ↔ P 1033996193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 183, value 2. -/
theorem cell7_meet : iter 183 114888466 = iter 183 1033996193 := by
  decide +kernel
/-- Cell 8 at j = 779: u = 419 + 779*512 = 399267, B = 229977874, arrivals 93/177. -/
theorem cell8_arrivals :
    iter 93 229977874 = 1 ∧ iter 177 2069800865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229977874 ↔ P 2069800865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 229977874 = iter 176 2069800865 := by
  decide +kernel
/-- Cell 9 at j = 779: u = 675 + 779*1024 = 798371, B = 459861778, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 459861778 = 1 ∧ iter 197 4138756001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459861778 ↔ P 4138756001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 3072674. -/
theorem cell9_meet : iter 31 459861778 = iter 31 4138756001 := by
  decide +kernel
/-- Cell 10 at j = 779: u = 163 + 779*2048 = 1595555, B = 919039762, arrivals 103/217. -/
theorem cell10_arrivals :
    iter 103 919039762 = 1 ∧ iter 217 8271357857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919039762 ↔ P 8271357857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 919039762 = iter 216 8271357857 := by
  decide +kernel
/-- Cell 11 at j = 779: u = 1187 + 779*4096 = 3191971, B = 1838575378, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 1838575378 = 1 ∧ iter 104 16547178401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1838575378 ↔ P 16547178401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 4372886. -/
theorem cell11_meet : iter 42 1838575378 = iter 42 16547178401 := by
  decide +kernel
/-- Cell 12 at j = 779: u = 7331 + 779*8192 = 6388899, B = 3680005906, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 3680005906 = 1 ∧ iter 143 33120053153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3680005906 ↔ P 33120053153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 30, value 16392539. -/
theorem cell12_meet : iter 30 3680005906 = iter 30 33120053153 := by
  decide +kernel
/-- Cell 13 at j = 779: u = 3235 + 779*16384 = 12766371, B = 7353429778, arrivals 144/228. -/
theorem cell13_arrivals :
    iter 144 7353429778 = 1 ∧ iter 228 66180868001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7353429778 ↔ P 66180868001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 7353429778 = iter 227 66180868001 := by
  decide +kernel
/-- Cell 14 at j = 779: u = 11427 + 779*32768 = 25537699, B = 14709714706, arrivals 107/183. -/
theorem cell14_arrivals :
    iter 107 14709714706 = 1 ∧ iter 183 132387432353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14709714706 ↔ P 132387432353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 14709714706 = iter 182 132387432353 := by
  decide +kernel
/-- Cell 16 at j = 779: u = 27811 + 779*131072 = 102132899, B = 58828549906, arrivals 185/147. -/
theorem cell16_arrivals :
    iter 185 58828549906 = 1 ∧ iter 147 529456949153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58828549906 ↔ P 529456949153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 58828549906 = iter 184 529456949153 := by
  decide +kernel
/-- Cell 17 at j = 779: u = 224419 + 779*262144 = 204434595, B = 117754326802, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 117754326802 = 1 ∧ iter 178 1059788941217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117754326802 ↔ P 1059788941217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 78, value 127894295. -/
theorem cell17_meet : iter 78 117754326802 = iter 78 1059788941217 := by
  decide +kernel
/-- Cell 18 at j = 779: u = 93347 + 779*524288 = 408513699, B = 235303890706, arrivals 195/187. -/
theorem cell18_arrivals :
    iter 195 235303890706 = 1 ∧ iter 187 2117735016353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235303890706 ↔ P 2117735016353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 235303890706 = iter 194 2117735016353 := by
  decide +kernel
/-- Cell 28 at j = 779: u = 409824419 + 779*452984832 = 353285008547, B = 203492164923154, arrivals 238/211. -/
theorem cell28_arrivals :
    iter 238 203492164923154 = 1 ∧ iter 211 1831429484308385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203492164923154 ↔ P 1831429484308385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 203492164923154 ≠ iter k 1831429484308385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 779: [0, 1, 2, 3, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 897490 ≠ iter k 8077409 ∧
    iter k 1795474 ≠ iter k 16159265 ∧
    iter k 3593746 ≠ iter k 32343713 ∧
    iter k 7185682 ≠ iter k 64671137 ∧
    iter k 203492164923154 ≠ iter k 1831429484308385 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ779
