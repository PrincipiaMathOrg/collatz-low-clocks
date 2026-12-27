set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3015.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3015, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3015 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3015.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3015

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










/-- Cell 0 at j = 3015: u = 0 + 3015*2 = 6030, B = 3473362, arrivals 87/90. -/
theorem cell0_arrivals :
    iter 87 3473362 = 1 ∧ iter 90 31260257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3473362 ↔ P 31260257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3473362 ≠ iter k 31260257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3015: u = 1 + 3015*4 = 12061, B = 6947218, arrivals 37/88. -/
theorem cell1_arrivals :
    iter 37 6947218 = 1 ∧ iter 88 62524961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6947218 ↔ P 62524961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6947218 ≠ iter k 62524961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3015: u = 7 + 3015*8 = 24127, B = 13897234, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 13897234 = 1 ∧ iter 108 125075105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13897234 ↔ P 125075105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 3521711. -/
theorem cell2_meet : iter 21 13897234 = iter 21 125075105 := by
  decide +kernel
/-- Cell 3 at j = 3015: u = 11 + 3015*16 = 48251, B = 27792658, arrivals 109/147. -/
theorem cell3_arrivals :
    iter 109 27792658 = 1 ∧ iter 147 250133921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27792658 ↔ P 250133921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 27792658 = iter 146 250133921 := by
  decide +kernel
/-- Cell 4 at j = 3015: u = 19 + 3015*32 = 96499, B = 55583506, arrivals 148/110. -/
theorem cell4_arrivals :
    iter 148 55583506 = 1 ∧ iter 110 500251553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55583506 ↔ P 500251553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 55583506 = iter 147 500251553 := by
  decide +kernel
/-- Cell 5 at j = 3015: u = 3 + 3015*64 = 192963, B = 111146770, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 111146770 = 1 ∧ iter 111 1000320929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111146770 ↔ P 1000320929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 15038723. -/
theorem cell5_meet : iter 33 111146770 = iter 33 1000320929 := by
  decide +kernel
/-- Cell 6 at j = 3015: u = 99 + 3015*128 = 386019, B = 222347026, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 222347026 = 1 ∧ iter 150 2001123233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222347026 ↔ P 2001123233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 50942. -/
theorem cell6_meet : iter 85 222347026 = iter 85 2001123233 := by
  decide +kernel
/-- Cell 7 at j = 3015: u = 35 + 3015*256 = 771875, B = 444600082, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 444600082 = 1 ∧ iter 140 4001400737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444600082 ↔ P 4001400737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 5941397. -/
theorem cell7_meet : iter 30 444600082 = iter 30 4001400737 := by
  decide +kernel
/-- Cell 8 at j = 3015: u = 419 + 3015*512 = 1544099, B = 889401106, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 889401106 = 1 ∧ iter 152 8004609953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889401106 ↔ P 8004609953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 83, value 125. -/
theorem cell8_meet : iter 83 889401106 = iter 83 8004609953 := by
  decide +kernel
/-- Cell 9 at j = 3015: u = 675 + 3015*1024 = 3088035, B = 1778708242, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1778708242 = 1 ∧ iter 96 16008374177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1778708242 ↔ P 16008374177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 1189829. -/
theorem cell9_meet : iter 47 1778708242 = iter 47 16008374177 := by
  decide +kernel
/-- Cell 10 at j = 3015: u = 163 + 3015*2048 = 6174883, B = 3556732690, arrivals 97/116. -/
theorem cell10_arrivals :
    iter 97 3556732690 = 1 ∧ iter 116 32010594209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3556732690 ↔ P 32010594209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3556732690 ≠ iter k 32010594209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3015: u = 1187 + 3015*4096 = 12350627, B = 7113961234, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 7113961234 = 1 ∧ iter 136 64025651105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7113961234 ↔ P 64025651105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 120728. -/
theorem cell11_meet : iter 84 7113961234 = iter 84 64025651105 := by
  decide +kernel
/-- Cell 12 at j = 3015: u = 7331 + 3015*8192 = 24706211, B = 14230777618, arrivals 156/240. -/
theorem cell12_arrivals :
    iter 156 14230777618 = 1 ∧ iter 240 128076998561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14230777618 ↔ P 128076998561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 14230777618 = iter 239 128076998561 := by
  decide +kernel
/-- Cell 13 at j = 3015: u = 3235 + 3015*16384 = 49400995, B = 28454973202, arrivals 184/103. -/
theorem cell13_arrivals :
    iter 184 28454973202 = 1 ∧ iter 103 256094758817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28454973202 ↔ P 256094758817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28454973202 ≠ iter k 256094758817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3015: u = 11427 + 3015*32768 = 98806947, B = 56912801554, arrivals 101/231. -/
theorem cell14_arrivals :
    iter 101 56912801554 = 1 ∧ iter 231 512215213985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56912801554 ↔ P 512215213985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 56912801554 = iter 230 512215213985 := by
  decide +kernel
/-- Cell 16 at j = 3015: u = 27811 + 3015*131072 = 395209891, B = 227640897298, arrivals 187/141. -/
theorem cell16_arrivals :
    iter 187 227640897298 = 1 ∧ iter 141 2048768075681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227640897298 ↔ P 2048768075681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 227640897298 = iter 186 2048768075681 := by
  decide +kernel
/-- Cell 17 at j = 3015: u = 224419 + 3015*262144 = 790588579, B = 455379021586, arrivals 123/169. -/
theorem cell17_arrivals :
    iter 123 455379021586 = 1 ∧ iter 169 4098411194273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455379021586 ↔ P 4098411194273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 455379021586 = iter 168 4098411194273 := by
  decide +kernel
/-- Cell 18 at j = 3015: u = 93347 + 3015*524288 = 1580821667, B = 910553280274, arrivals 108/246. -/
theorem cell18_arrivals :
    iter 108 910553280274 = 1 ∧ iter 246 8194979522465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910553280274 ↔ P 8194979522465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 910553280274 = iter 245 8194979522465 := by
  decide +kernel
/-- Cell 28 at j = 3015: u = 409824419 + 3015*452984832 = 1366159092899, B = 786907637509906, arrivals 270/129. -/
theorem cell28_arrivals :
    iter 270 786907637509906 = 1 ∧ iter 129 7082168737589153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786907637509906 ↔ P 7082168737589153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 786907637509906 ≠ iter k 7082168737589153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3015: [0, 1, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3473362 ≠ iter k 31260257 ∧
    iter k 6947218 ≠ iter k 62524961 ∧
    iter k 3556732690 ≠ iter k 32010594209 ∧
    iter k 28454973202 ≠ iter k 256094758817 ∧
    iter k 786907637509906 ≠ iter k 7082168737589153 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3015
