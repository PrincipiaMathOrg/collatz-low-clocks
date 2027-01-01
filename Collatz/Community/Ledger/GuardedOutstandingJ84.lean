set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 84.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 84, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 84 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 84.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ84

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










/-- Cell 0 at j = 84: u = 0 + 84*2 = 168, B = 96850, arrivals 69/69. -/
theorem cell0_arrivals :
    iter 69 96850 = 1 ∧ iter 69 871649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96850 ↔ P 871649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 2333. -/
theorem cell0_meet : iter 45 96850 = iter 45 871649 := by
  decide +kernel
/-- Cell 1 at j = 84: u = 1 + 84*4 = 337, B = 194194, arrivals 124/170. -/
theorem cell1_arrivals :
    iter 124 194194 = 1 ∧ iter 170 1747745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194194 ↔ P 1747745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 194194 = iter 169 1747745 := by
  decide +kernel
/-- Cell 2 at j = 84: u = 7 + 84*8 = 679, B = 391186, arrivals 71/68. -/
theorem cell2_arrivals :
    iter 71 391186 = 1 ∧ iter 68 3520673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391186 ↔ P 3520673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 391186 ≠ iter k 3520673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 84: u = 11 + 84*16 = 1355, B = 780562, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 780562 = 1 ∧ iter 88 7025057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780562 ↔ P 7025057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 4178. -/
theorem cell3_meet : iter 44 780562 = iter 44 7025057 := by
  decide +kernel
/-- Cell 4 at j = 84: u = 19 + 84*32 = 2707, B = 1559314, arrivals 108/119. -/
theorem cell4_arrivals :
    iter 108 1559314 = 1 ∧ iter 119 14033825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1559314 ↔ P 14033825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1559314 ≠ iter k 14033825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 84: u = 3 + 84*64 = 5379, B = 3098386, arrivals 109/63. -/
theorem cell5_arrivals :
    iter 109 3098386 = 1 ∧ iter 63 27885473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3098386 ↔ P 27885473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 2. -/
theorem cell5_meet : iter 108 3098386 = iter 108 27885473 := by
  decide +kernel
/-- Cell 6 at j = 84: u = 99 + 84*128 = 10851, B = 6250258, arrivals 72/91. -/
theorem cell6_arrivals :
    iter 72 6250258 = 1 ∧ iter 91 56252321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6250258 ↔ P 56252321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6250258 ≠ iter k 56252321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 84: u = 35 + 84*256 = 21539, B = 12406546, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 12406546 = 1 ∧ iter 111 111658913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12406546 ↔ P 111658913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1242056. -/
theorem cell7_meet : iter 16 12406546 = iter 16 111658913 := by
  decide +kernel
/-- Cell 8 at j = 84: u = 419 + 84*512 = 43427, B = 25014034, arrivals 107/74. -/
theorem cell8_arrivals :
    iter 107 25014034 = 1 ∧ iter 74 225126305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25014034 ↔ P 225126305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 25014034 ≠ iter k 225126305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 84: u = 675 + 84*1024 = 86691, B = 49934098, arrivals 140/97. -/
theorem cell9_arrivals :
    iter 140 49934098 = 1 ∧ iter 97 449406881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49934098 ↔ P 449406881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 49934098 ≠ iter k 449406881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 84: u = 163 + 84*2048 = 172195, B = 99184402, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 99184402 = 1 ∧ iter 133 892659617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99184402 ↔ P 892659617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 20. -/
theorem cell10_meet : iter 127 99184402 = iter 127 892659617 := by
  decide +kernel
/-- Cell 11 at j = 84: u = 1187 + 84*4096 = 345251, B = 198864658, arrivals 172/96. -/
theorem cell11_arrivals :
    iter 172 198864658 = 1 ∧ iter 96 1789781921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198864658 ↔ P 1789781921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 198864658 = iter 171 1789781921 := by
  decide +kernel
/-- Cell 12 at j = 84: u = 7331 + 84*8192 = 695459, B = 400584466, arrivals 78/227. -/
theorem cell12_arrivals :
    iter 78 400584466 = 1 ∧ iter 227 3605260193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400584466 ↔ P 3605260193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 400584466 ≠ iter k 3605260193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 84: u = 3235 + 84*16384 = 1379491, B = 794586898, arrivals 98/220. -/
theorem cell13_arrivals :
    iter 98 794586898 = 1 ∧ iter 220 7151282081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794586898 ↔ P 7151282081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 794586898 = iter 219 7151282081 := by
  decide +kernel
/-- Cell 14 at j = 84: u = 11427 + 84*32768 = 2763939, B = 1592028946, arrivals 80/221. -/
theorem cell14_arrivals :
    iter 80 1592028946 = 1 ∧ iter 221 14328260513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1592028946 ↔ P 14328260513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1592028946 ≠ iter k 14328260513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 84: u = 27811 + 84*131072 = 11037859, B = 6357806866, arrivals 101/120. -/
theorem cell16_arrivals :
    iter 101 6357806866 = 1 ∧ iter 120 57220261793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6357806866 ↔ P 57220261793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 6357806866 ≠ iter k 57220261793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 84: u = 224419 + 84*262144 = 22244515, B = 12812840722, arrivals 140/186. -/
theorem cell17_arrivals :
    iter 140 12812840722 = 1 ∧ iter 186 115315566497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12812840722 ↔ P 115315566497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 12812840722 = iter 185 115315566497 := by
  decide +kernel
/-- Cell 18 at j = 84: u = 93347 + 84*524288 = 44133539, B = 25420918546, arrivals 152/225. -/
theorem cell18_arrivals :
    iter 152 25420918546 = 1 ∧ iter 225 228788266913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25420918546 ↔ P 228788266913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 25420918546 ≠ iter k 228788266913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 84: u = 409824419 + 84*452984832 = 38460550307, B = 22153276976914, arrivals 230/219. -/
theorem cell28_arrivals :
    iter 230 22153276976914 = 1 ∧ iter 219 199379492792225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22153276976914 ↔ P 199379492792225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 22153276976914 ≠ iter k 199379492792225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 84: [2, 4, 6, 8, 9, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 391186 ≠ iter k 3520673 ∧
    iter k 1559314 ≠ iter k 14033825 ∧
    iter k 6250258 ≠ iter k 56252321 ∧
    iter k 25014034 ≠ iter k 225126305 ∧
    iter k 49934098 ≠ iter k 449406881 ∧
    iter k 400584466 ≠ iter k 3605260193 ∧
    iter k 1592028946 ≠ iter k 14328260513 ∧
    iter k 6357806866 ≠ iter k 57220261793 ∧
    iter k 25420918546 ≠ iter k 228788266913 ∧
    iter k 22153276976914 ≠ iter k 199379492792225 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ84
