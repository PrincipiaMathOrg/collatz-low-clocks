set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1250.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1250, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1250 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1250.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1250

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










/-- Cell 0 at j = 1250: u = 0 + 1250*2 = 2500, B = 1440082, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 1440082 = 1 ∧ iter 81 12960737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1440082 ↔ P 12960737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 43301. -/
theorem cell0_meet : iter 32 1440082 = iter 32 12960737 := by
  decide +kernel
/-- Cell 1 at j = 1250: u = 1 + 1250*4 = 5001, B = 2880658, arrivals 66/50. -/
theorem cell1_arrivals :
    iter 66 2880658 = 1 ∧ iter 50 25925921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2880658 ↔ P 25925921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 2. -/
theorem cell1_meet : iter 65 2880658 = iter 65 25925921 := by
  decide +kernel
/-- Cell 2 at j = 1250: u = 7 + 1250*8 = 10007, B = 5764114, arrivals 56/151. -/
theorem cell2_arrivals :
    iter 56 5764114 = 1 ∧ iter 151 51877025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5764114 ↔ P 51877025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5764114 ≠ iter k 51877025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1250: u = 11 + 1250*16 = 20011, B = 11526418, arrivals 84/68. -/
theorem cell3_arrivals :
    iter 84 11526418 = 1 ∧ iter 68 103737761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11526418 ↔ P 103737761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 83, value 2. -/
theorem cell3_meet : iter 83 11526418 = iter 83 103737761 := by
  decide +kernel
/-- Cell 4 at j = 1250: u = 19 + 1250*32 = 40019, B = 23051026, arrivals 85/134. -/
theorem cell4_arrivals :
    iter 85 23051026 = 1 ∧ iter 134 207459233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23051026 ↔ P 207459233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23051026 ≠ iter k 207459233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1250: u = 3 + 1250*64 = 80003, B = 46081810, arrivals 54/173. -/
theorem cell5_arrivals :
    iter 54 46081810 = 1 ∧ iter 173 414736289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46081810 ↔ P 414736289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46081810 ≠ iter k 414736289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1250: u = 99 + 1250*128 = 160099, B = 92217106, arrivals 125/155. -/
theorem cell6_arrivals :
    iter 125 92217106 = 1 ∧ iter 155 829953953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92217106 ↔ P 829953953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 92217106 = iter 154 829953953 := by
  decide +kernel
/-- Cell 7 at j = 1250: u = 35 + 1250*256 = 320035, B = 184340242, arrivals 137/88. -/
theorem cell7_arrivals :
    iter 137 184340242 = 1 ∧ iter 88 1659062177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184340242 ↔ P 1659062177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 184340242 ≠ iter k 1659062177 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1250: u = 419 + 1250*512 = 640419, B = 368881426, arrivals 89/141. -/
theorem cell8_arrivals :
    iter 89 368881426 = 1 ∧ iter 141 3319932833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368881426 ↔ P 3319932833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 368881426 = iter 140 3319932833 := by
  decide +kernel
/-- Cell 9 at j = 1250: u = 675 + 1250*1024 = 1280675, B = 737668882, arrivals 90/204. -/
theorem cell9_arrivals :
    iter 90 737668882 = 1 ∧ iter 204 6639019937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737668882 ↔ P 6639019937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 737668882 = iter 203 6639019937 := by
  decide +kernel
/-- Cell 10 at j = 1250: u = 163 + 1250*2048 = 2560163, B = 1474653970, arrivals 143/94. -/
theorem cell10_arrivals :
    iter 143 1474653970 = 1 ∧ iter 94 13271885729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1474653970 ↔ P 13271885729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1474653970 ≠ iter k 13271885729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1250: u = 1187 + 1250*4096 = 5121187, B = 2949803794, arrivals 92/144. -/
theorem cell11_arrivals :
    iter 92 2949803794 = 1 ∧ iter 144 26548234145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2949803794 ↔ P 26548234145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 2949803794 = iter 143 26548234145 := by
  decide +kernel
/-- Cell 12 at j = 1250: u = 7331 + 1250*8192 = 10247331, B = 5902462738, arrivals 299/134. -/
theorem cell12_arrivals :
    iter 299 5902462738 = 1 ∧ iter 134 53122164641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5902462738 ↔ P 53122164641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5902462738 ≠ iter k 53122164641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1250: u = 3235 + 1250*16384 = 20483235, B = 11798343442, arrivals 105/146. -/
theorem cell13_arrivals :
    iter 105 11798343442 = 1 ∧ iter 146 106185090977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11798343442 ↔ P 106185090977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11798343442 ≠ iter k 106185090977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1250: u = 11427 + 1250*32768 = 40971427, B = 23599542034, arrivals 106/236. -/
theorem cell14_arrivals :
    iter 106 23599542034 = 1 ∧ iter 236 212395878305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23599542034 ↔ P 212395878305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 23599542034 = iter 235 212395878305 := by
  decide +kernel
/-- Cell 16 at j = 1250: u = 27811 + 1250*131072 = 163867811, B = 94387859218, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 94387859218 = 1 ∧ iter 149 849490732961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94387859218 ↔ P 849490732961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 210224747. -/
theorem cell16_meet : iter 31 94387859218 = iter 31 849490732961 := by
  decide +kernel
/-- Cell 17 at j = 1250: u = 224419 + 1250*262144 = 327904419, B = 188872945426, arrivals 150/174. -/
theorem cell17_arrivals :
    iter 150 188872945426 = 1 ∧ iter 174 1699856508833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188872945426 ↔ P 1699856508833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 188872945426 = iter 173 1699856508833 := by
  decide +kernel
/-- Cell 18 at j = 1250: u = 93347 + 1250*524288 = 655453347, B = 377541127954, arrivals 148/186. -/
theorem cell18_arrivals :
    iter 148 377541127954 = 1 ∧ iter 186 3397870151585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377541127954 ↔ P 3397870151585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 377541127954 = iter 185 3397870151585 := by
  decide +kernel
/-- Cell 28 at j = 1250: u = 409824419 + 1250*452984832 = 566640864419, B = 326385137905426, arrivals 272/210. -/
theorem cell28_arrivals :
    iter 272 326385137905426 = 1 ∧ iter 210 2937466241148833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326385137905426 ↔ P 2937466241148833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 326385137905426 = iter 271 2937466241148833 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1250: [2, 4, 5, 7, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5764114 ≠ iter k 51877025 ∧
    iter k 23051026 ≠ iter k 207459233 ∧
    iter k 46081810 ≠ iter k 414736289 ∧
    iter k 184340242 ≠ iter k 1659062177 ∧
    iter k 1474653970 ≠ iter k 13271885729 ∧
    iter k 5902462738 ≠ iter k 53122164641 ∧
    iter k 11798343442 ≠ iter k 106185090977 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1250
