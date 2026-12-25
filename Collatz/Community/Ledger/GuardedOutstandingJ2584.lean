set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2584.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2584, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2584 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2584.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2584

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










/-- Cell 0 at j = 2584: u = 0 + 2584*2 = 5168, B = 2976850, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 2976850 = 1 ∧ iter 166 26791649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2976850 ↔ P 26791649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 3278. -/
theorem cell0_meet : iter 97 2976850 = iter 97 26791649 := by
  decide +kernel
/-- Cell 1 at j = 2584: u = 1 + 2584*4 = 10337, B = 5954194, arrivals 94/110. -/
theorem cell1_arrivals :
    iter 94 5954194 = 1 ∧ iter 110 53587745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5954194 ↔ P 53587745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 5954194 = iter 109 53587745 := by
  decide +kernel
/-- Cell 2 at j = 2584: u = 7 + 2584*8 = 20679, B = 11911186, arrivals 122/168. -/
theorem cell2_arrivals :
    iter 122 11911186 = 1 ∧ iter 168 107200673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11911186 ↔ P 107200673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 11911186 = iter 167 107200673 := by
  decide +kernel
/-- Cell 3 at j = 2584: u = 11 + 2584*16 = 41355, B = 23820562, arrivals 272/131. -/
theorem cell3_arrivals :
    iter 272 23820562 = 1 ∧ iter 131 214385057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23820562 ↔ P 214385057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23820562 ≠ iter k 214385057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2584: u = 19 + 2584*32 = 82707, B = 47639314, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 47639314 = 1 ∧ iter 113 428753825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47639314 ↔ P 428753825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 68, value 2693. -/
theorem cell4_meet : iter 68 47639314 = iter 68 428753825 := by
  decide +kernel
/-- Cell 5 at j = 2584: u = 3 + 2584*64 = 165379, B = 95258386, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 95258386 = 1 ∧ iter 171 857325473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95258386 ↔ P 857325473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 3503. -/
theorem cell5_meet : iter 113 95258386 = iter 113 857325473 := by
  decide +kernel
/-- Cell 6 at j = 2584: u = 99 + 2584*128 = 330851, B = 190570258, arrivals 191/118. -/
theorem cell6_arrivals :
    iter 191 190570258 = 1 ∧ iter 118 1715132321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190570258 ↔ P 1715132321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 190570258 ≠ iter k 1715132321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2584: u = 35 + 2584*256 = 661539, B = 381046546, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 381046546 = 1 ∧ iter 89 3429418913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381046546 ↔ P 3429418913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38147681. -/
theorem cell7_meet : iter 16 381046546 = iter 16 3429418913 := by
  decide +kernel
/-- Cell 8 at j = 2584: u = 419 + 2584*512 = 1323427, B = 762294034, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 762294034 = 1 ∧ iter 174 6860646305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762294034 ↔ P 6860646305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 57236609. -/
theorem cell8_meet : iter 18 762294034 = iter 18 6860646305 := by
  decide +kernel
/-- Cell 9 at j = 2584: u = 675 + 2584*1024 = 2646691, B = 1524494098, arrivals 175/137. -/
theorem cell9_arrivals :
    iter 175 1524494098 = 1 ∧ iter 137 13720446881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1524494098 ↔ P 13720446881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1524494098 = iter 174 13720446881 := by
  decide +kernel
/-- Cell 10 at j = 2584: u = 163 + 2584*2048 = 5292195, B = 3048304402, arrivals 92/122. -/
theorem cell10_arrivals :
    iter 92 3048304402 = 1 ∧ iter 122 27434739617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3048304402 ↔ P 27434739617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 3048304402 = iter 121 27434739617 := by
  decide +kernel
/-- Cell 11 at j = 2584: u = 1187 + 2584*4096 = 10585251, B = 6097104658, arrivals 139/120. -/
theorem cell11_arrivals :
    iter 139 6097104658 = 1 ∧ iter 120 54873941921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6097104658 ↔ P 54873941921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6097104658 ≠ iter k 54873941921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2584: u = 7331 + 2584*8192 = 21175459, B = 12197064466, arrivals 94/151. -/
theorem cell12_arrivals :
    iter 94 12197064466 = 1 ∧ iter 151 109773580193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12197064466 ↔ P 109773580193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12197064466 ≠ iter k 109773580193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2584: u = 3235 + 2584*16384 = 42339491, B = 24387546898, arrivals 141/347. -/
theorem cell13_arrivals :
    iter 141 24387546898 = 1 ∧ iter 347 219487922081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24387546898 ↔ P 219487922081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 346, value 2. -/
theorem cell13_meet : iter 346 24387546898 = iter 346 219487922081 := by
  decide +kernel
/-- Cell 14 at j = 2584: u = 11427 + 2584*32768 = 84683939, B = 48777948946, arrivals 207/126. -/
theorem cell14_arrivals :
    iter 207 48777948946 = 1 ∧ iter 126 439001540513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48777948946 ↔ P 439001540513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48777948946 ≠ iter k 439001540513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2584: u = 27811 + 2584*131072 = 338717859, B = 195101486866, arrivals 209/182. -/
theorem cell16_arrivals :
    iter 209 195101486866 = 1 ∧ iter 182 1755913381793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195101486866 ↔ P 1755913381793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 195101486866 ≠ iter k 1755913381793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2584: u = 224419 + 2584*262144 = 677604515, B = 390300200722, arrivals 126/221. -/
theorem cell17_arrivals :
    iter 126 390300200722 = 1 ∧ iter 221 3512701806497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390300200722 ↔ P 3512701806497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 390300200722 ≠ iter k 3512701806497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2584: u = 93347 + 2584*524288 = 1354853539, B = 780395638546, arrivals 130/149. -/
theorem cell18_arrivals :
    iter 130 780395638546 = 1 ∧ iter 149 7023560746913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780395638546 ↔ P 7023560746913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 780395638546 ≠ iter k 7023560746913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2584: u = 409824419 + 2584*452984832 = 1170922630307, B = 674451435056914, arrivals 284/284. -/
theorem cell28_arrivals :
    iter 284 674451435056914 = 1 ∧ iter 284 6070062915512225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674451435056914 ↔ P 6070062915512225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 109, value 20142236. -/
theorem cell28_meet : iter 109 674451435056914 = iter 109 6070062915512225 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2584: [3, 6, 11, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23820562 ≠ iter k 214385057 ∧
    iter k 190570258 ≠ iter k 1715132321 ∧
    iter k 6097104658 ≠ iter k 54873941921 ∧
    iter k 12197064466 ≠ iter k 109773580193 ∧
    iter k 48777948946 ≠ iter k 439001540513 ∧
    iter k 195101486866 ≠ iter k 1755913381793 ∧
    iter k 390300200722 ≠ iter k 3512701806497 ∧
    iter k 780395638546 ≠ iter k 7023560746913 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2584
