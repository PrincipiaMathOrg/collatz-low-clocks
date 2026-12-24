set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1510.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1510, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1510 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1510.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1510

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










/-- Cell 0 at j = 1510: u = 0 + 1510*2 = 3020, B = 1739602, arrivals 143/189. -/
theorem cell0_arrivals :
    iter 143 1739602 = 1 ∧ iter 189 15656417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1739602 ↔ P 15656417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 188, value 2. -/
theorem cell0_meet : iter 188 1739602 = iter 188 15656417 := by
  decide +kernel
/-- Cell 1 at j = 1510: u = 1 + 1510*4 = 6041, B = 3479698, arrivals 144/144. -/
theorem cell1_arrivals :
    iter 144 3479698 = 1 ∧ iter 144 31317281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3479698 ↔ P 31317281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 13079. -/
theorem cell1_meet : iter 35 3479698 = iter 35 31317281 := by
  decide +kernel
/-- Cell 2 at j = 1510: u = 7 + 1510*8 = 12087, B = 6962194, arrivals 134/134. -/
theorem cell2_arrivals :
    iter 134 6962194 = 1 ∧ iter 134 62659745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6962194 ↔ P 62659745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 1010. -/
theorem cell2_meet : iter 92 6962194 = iter 92 62659745 := by
  decide +kernel
/-- Cell 3 at j = 1510: u = 11 + 1510*16 = 24171, B = 13922578, arrivals 70/135. -/
theorem cell3_arrivals :
    iter 70 13922578 = 1 ∧ iter 135 125303201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13922578 ↔ P 125303201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13922578 ≠ iter k 125303201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1510: u = 19 + 1510*32 = 48339, B = 27843346, arrivals 120/109. -/
theorem cell4_arrivals :
    iter 120 27843346 = 1 ∧ iter 109 250590113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27843346 ↔ P 250590113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27843346 ≠ iter k 250590113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1510: u = 3 + 1510*64 = 96643, B = 55666450, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 55666450 = 1 ∧ iter 167 500998049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55666450 ↔ P 500998049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 3134774. -/
theorem cell5_meet : iter 20 55666450 = iter 20 500998049 := by
  decide +kernel
/-- Cell 6 at j = 1510: u = 99 + 1510*128 = 193379, B = 111386386, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 111386386 = 1 ∧ iter 111 1002477473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111386386 ↔ P 1002477473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 2416832. -/
theorem cell6_meet : iter 61 111386386 = iter 61 1002477473 := by
  decide +kernel
/-- Cell 7 at j = 1510: u = 35 + 1510*256 = 386595, B = 222678802, arrivals 150/112. -/
theorem cell7_arrivals :
    iter 150 222678802 = 1 ∧ iter 112 2004109217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222678802 ↔ P 2004109217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 222678802 = iter 149 2004109217 := by
  decide +kernel
/-- Cell 8 at j = 1510: u = 419 + 1510*512 = 773539, B = 445558546, arrivals 113/140. -/
theorem cell8_arrivals :
    iter 113 445558546 = 1 ∧ iter 140 4010026913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445558546 ↔ P 4010026913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 445558546 ≠ iter k 4010026913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1510: u = 675 + 1510*1024 = 1546915, B = 891023122, arrivals 198/141. -/
theorem cell9_arrivals :
    iter 198 891023122 = 1 ∧ iter 141 8019208097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891023122 ↔ P 8019208097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 891023122 ≠ iter k 8019208097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1510: u = 163 + 1510*2048 = 3092643, B = 1781362450, arrivals 145/164. -/
theorem cell10_arrivals :
    iter 145 1781362450 = 1 ∧ iter 164 16032262049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1781362450 ↔ P 16032262049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1781362450 ≠ iter k 16032262049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1510: u = 1187 + 1510*4096 = 6186147, B = 3563220754, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 3563220754 = 1 ∧ iter 130 32068986785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3563220754 ↔ P 32068986785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 35712722. -/
theorem cell11_meet : iter 32 3563220754 = iter 32 32068986785 := by
  decide +kernel
/-- Cell 12 at j = 1510: u = 7331 + 1510*8192 = 12377251, B = 7129296658, arrivals 117/166. -/
theorem cell12_arrivals :
    iter 117 7129296658 = 1 ∧ iter 166 64163669921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7129296658 ↔ P 64163669921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7129296658 ≠ iter k 64163669921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1510: u = 3235 + 1510*16384 = 24743075, B = 14252011282, arrivals 118/118. -/
theorem cell13_arrivals :
    iter 118 14252011282 = 1 ∧ iter 118 128268101537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14252011282 ↔ P 128268101537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 38. -/
theorem cell13_meet : iter 103 14252011282 = iter 103 128268101537 := by
  decide +kernel
/-- Cell 14 at j = 1510: u = 11427 + 1510*32768 = 49491107, B = 28506877714, arrivals 149/119. -/
theorem cell14_arrivals :
    iter 149 28506877714 = 1 ∧ iter 119 256561899425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28506877714 ↔ P 256561899425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 148, value 2. -/
theorem cell14_meet : iter 148 28506877714 = iter 148 256561899425 := by
  decide +kernel
/-- Cell 16 at j = 1510: u = 27811 + 1510*131072 = 197946531, B = 114017201938, arrivals 167/151. -/
theorem cell16_arrivals :
    iter 167 114017201938 = 1 ∧ iter 151 1026154817441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114017201938 ↔ P 1026154817441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 114017201938 = iter 166 1026154817441 := by
  decide +kernel
/-- Cell 17 at j = 1510: u = 224419 + 1510*262144 = 396061859, B = 228131630866, arrivals 149/206. -/
theorem cell17_arrivals :
    iter 149 228131630866 = 1 ∧ iter 206 2053184677793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228131630866 ↔ P 2053184677793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 228131630866 ≠ iter k 2053184677793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1510: u = 93347 + 1510*524288 = 791768227, B = 456058498834, arrivals 107/107. -/
theorem cell18_arrivals :
    iter 107 456058498834 = 1 ∧ iter 107 4104526489505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456058498834 ↔ P 4104526489505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 160695353. -/
theorem cell18_meet : iter 40 456058498834 = iter 40 4104526489505 := by
  decide +kernel
/-- Cell 28 at j = 1510: u = 409824419 + 1510*452984832 = 684416920739, B = 394224146345746, arrivals 158/437. -/
theorem cell28_arrivals :
    iter 158 394224146345746 = 1 ∧ iter 437 3548017317111713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394224146345746 ↔ P 3548017317111713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 394224146345746 ≠ iter k 3548017317111713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1510: [3, 4, 8, 9, 10, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13922578 ≠ iter k 125303201 ∧
    iter k 27843346 ≠ iter k 250590113 ∧
    iter k 445558546 ≠ iter k 4010026913 ∧
    iter k 891023122 ≠ iter k 8019208097 ∧
    iter k 1781362450 ≠ iter k 16032262049 ∧
    iter k 7129296658 ≠ iter k 64163669921 ∧
    iter k 228131630866 ≠ iter k 2053184677793 ∧
    iter k 394224146345746 ≠ iter k 3548017317111713 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1510
