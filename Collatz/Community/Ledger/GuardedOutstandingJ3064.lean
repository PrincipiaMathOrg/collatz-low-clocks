set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3064.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3064, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3064 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3064.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3064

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










/-- Cell 0 at j = 3064: u = 0 + 3064*2 = 6128, B = 3529810, arrivals 190/87. -/
theorem cell0_arrivals :
    iter 190 3529810 = 1 ∧ iter 87 31768289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3529810 ↔ P 31768289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3529810 ≠ iter k 31768289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3064: u = 1 + 3064*4 = 12257, B = 7060114, arrivals 99/88. -/
theorem cell1_arrivals :
    iter 99 7060114 = 1 ∧ iter 88 63541025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7060114 ↔ P 63541025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7060114 ≠ iter k 63541025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3064: u = 7 + 3064*8 = 24519, B = 14123026, arrivals 89/146. -/
theorem cell2_arrivals :
    iter 89 14123026 = 1 ∧ iter 146 127107233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14123026 ↔ P 127107233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14123026 ≠ iter k 127107233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3064: u = 11 + 3064*16 = 49035, B = 28244242, arrivals 90/147. -/
theorem cell3_arrivals :
    iter 90 28244242 = 1 ∧ iter 147 254198177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28244242 ↔ P 254198177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28244242 ≠ iter k 254198177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3064: u = 19 + 3064*32 = 98067, B = 56486674, arrivals 121/137. -/
theorem cell4_arrivals :
    iter 121 56486674 = 1 ∧ iter 137 508380065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56486674 ↔ P 508380065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 56486674 = iter 136 508380065 := by
  decide +kernel
/-- Cell 5 at j = 3064: u = 3 + 3064*64 = 196099, B = 112953106, arrivals 195/92. -/
theorem cell5_arrivals :
    iter 195 112953106 = 1 ∧ iter 92 1016577953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112953106 ↔ P 1016577953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112953106 ≠ iter k 1016577953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3064: u = 99 + 3064*128 = 392291, B = 225959698, arrivals 93/139. -/
theorem cell6_arrivals :
    iter 93 225959698 = 1 ∧ iter 139 2033637281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225959698 ↔ P 2033637281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 225959698 = iter 138 2033637281 := by
  decide +kernel
/-- Cell 7 at j = 3064: u = 35 + 3064*256 = 784419, B = 451825426, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 451825426 = 1 ∧ iter 197 4066428833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451825426 ↔ P 4066428833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45233561. -/
theorem cell7_meet : iter 16 451825426 = iter 16 4066428833 := by
  decide +kernel
/-- Cell 8 at j = 3064: u = 419 + 3064*512 = 1569187, B = 903851794, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 903851794 = 1 ∧ iter 152 8134666145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903851794 ↔ P 8134666145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 67865429. -/
theorem cell8_meet : iter 18 903851794 = iter 18 8134666145 := by
  decide +kernel
/-- Cell 9 at j = 3064: u = 675 + 3064*1024 = 3138211, B = 1807609618, arrivals 96/172. -/
theorem cell9_arrivals :
    iter 96 1807609618 = 1 ∧ iter 172 16268486561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1807609618 ↔ P 16268486561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1807609618 = iter 171 16268486561 := by
  decide +kernel
/-- Cell 10 at j = 3064: u = 163 + 3064*2048 = 6275235, B = 3614535442, arrivals 97/181. -/
theorem cell10_arrivals :
    iter 97 3614535442 = 1 ∧ iter 181 32530818977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3614535442 ↔ P 32530818977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3614535442 = iter 180 32530818977 := by
  decide +kernel
/-- Cell 11 at j = 3064: u = 1187 + 3064*4096 = 12551331, B = 7229566738, arrivals 98/209. -/
theorem cell11_arrivals :
    iter 98 7229566738 = 1 ∧ iter 209 65066100641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7229566738 ↔ P 65066100641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7229566738 ≠ iter k 65066100641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3064: u = 7331 + 3064*8192 = 25107619, B = 14461988626, arrivals 156/175. -/
theorem cell12_arrivals :
    iter 156 14461988626 = 1 ∧ iter 175 130157897633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14461988626 ↔ P 130157897633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14461988626 ≠ iter k 130157897633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3064: u = 3235 + 3064*16384 = 50203811, B = 28917395218, arrivals 203/184. -/
theorem cell13_arrivals :
    iter 203 28917395218 = 1 ∧ iter 184 260256556961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28917395218 ↔ P 260256556961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28917395218 ≠ iter k 260256556961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3064: u = 11427 + 3064*32768 = 100412579, B = 57837645586, arrivals 150/231. -/
theorem cell14_arrivals :
    iter 150 57837645586 = 1 ∧ iter 231 520538810273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57837645586 ↔ P 520538810273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57837645586 ≠ iter k 520538810273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3064: u = 27811 + 3064*131072 = 401632419, B = 231340273426, arrivals 103/271. -/
theorem cell16_arrivals :
    iter 103 231340273426 = 1 ∧ iter 271 2082062460833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231340273426 ↔ P 2082062460833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 270, value 2. -/
theorem cell16_meet : iter 270 231340273426 = iter 270 2082062460833 := by
  decide +kernel
/-- Cell 17 at j = 3064: u = 224419 + 3064*262144 = 803433635, B = 462777773842, arrivals 131/180. -/
theorem cell17_arrivals :
    iter 131 462777773842 = 1 ∧ iter 180 4164999964577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462777773842 ↔ P 4164999964577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 462777773842 ≠ iter k 4164999964577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3064: u = 93347 + 3064*524288 = 1606511779, B = 925350784786, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 925350784786 = 1 ∧ iter 189 8328157063073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925350784786 ↔ P 8328157063073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 88, value 981479. -/
theorem cell18_meet : iter 88 925350784786 = iter 88 8328157063073 := by
  decide +kernel
/-- Cell 28 at j = 3064: u = 409824419 + 3064*452984832 = 1388355349667, B = 799692681408274, arrivals 213/273. -/
theorem cell28_arrivals :
    iter 213 799692681408274 = 1 ∧ iter 273 7197234132674465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799692681408274 ↔ P 7197234132674465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 799692681408274 = iter 272 7197234132674465 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3064: [0, 1, 2, 3, 5, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3529810 ≠ iter k 31768289 ∧
    iter k 7060114 ≠ iter k 63541025 ∧
    iter k 14123026 ≠ iter k 127107233 ∧
    iter k 28244242 ≠ iter k 254198177 ∧
    iter k 112953106 ≠ iter k 1016577953 ∧
    iter k 7229566738 ≠ iter k 65066100641 ∧
    iter k 14461988626 ≠ iter k 130157897633 ∧
    iter k 28917395218 ≠ iter k 260256556961 ∧
    iter k 57837645586 ≠ iter k 520538810273 ∧
    iter k 462777773842 ≠ iter k 4164999964577 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3064
