set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2751.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2751, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2751 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2751.  For the 0 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2751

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










/-- Cell 0 at j = 2751: u = 0 + 2751*2 = 5502, B = 3169234, arrivals 117/155. -/
theorem cell0_arrivals :
    iter 117 3169234 = 1 ∧ iter 155 28523105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3169234 ↔ P 28523105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3169234 = iter 154 28523105 := by
  decide +kernel
/-- Cell 1 at j = 2751: u = 1 + 2751*4 = 11005, B = 6338962, arrivals 86/86. -/
theorem cell1_arrivals :
    iter 86 6338962 = 1 ∧ iter 86 57050657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6338962 ↔ P 57050657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 150599. -/
theorem cell1_meet : iter 26 6338962 = iter 26 57050657 := by
  decide +kernel
/-- Cell 2 at j = 2751: u = 7 + 2751*8 = 22015, B = 12680722, arrivals 111/119. -/
theorem cell2_arrivals :
    iter 111 12680722 = 1 ∧ iter 119 114126497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12680722 ↔ P 114126497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 12680722 = iter 118 114126497 := by
  decide +kernel
/-- Cell 3 at j = 2751: u = 11 + 2751*16 = 44027, B = 25359634, arrivals 120/112. -/
theorem cell3_arrivals :
    iter 120 25359634 = 1 ∧ iter 112 228236705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25359634 ↔ P 228236705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 25359634 = iter 119 228236705 := by
  decide +kernel
/-- Cell 4 at j = 2751: u = 19 + 2751*32 = 88051, B = 50717458, arrivals 75/113. -/
theorem cell4_arrivals :
    iter 75 50717458 = 1 ∧ iter 113 456457121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50717458 ↔ P 456457121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 50717458 = iter 112 456457121 := by
  decide +kernel
/-- Cell 5 at j = 2751: u = 3 + 2751*64 = 176067, B = 101414674, arrivals 122/190. -/
theorem cell5_arrivals :
    iter 122 101414674 = 1 ∧ iter 190 912732065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101414674 ↔ P 912732065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 101414674 = iter 189 912732065 := by
  decide +kernel
/-- Cell 6 at j = 2751: u = 99 + 2751*128 = 352227, B = 202882834, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 202882834 = 1 ∧ iter 123 1825945505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202882834 ↔ P 1825945505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 160847. -/
theorem cell6_meet : iter 42 202882834 = iter 42 1825945505 := by
  decide +kernel
/-- Cell 7 at j = 2751: u = 35 + 2751*256 = 704291, B = 405671698, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 405671698 = 1 ∧ iter 162 3651045281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405671698 ↔ P 3651045281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 91379198. -/
theorem cell7_meet : iter 18 405671698 = iter 18 3651045281 := by
  decide +kernel
/-- Cell 8 at j = 2751: u = 419 + 2751*512 = 1408931, B = 811544338, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 811544338 = 1 ∧ iter 117 7303899041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811544338 ↔ P 7303899041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 571907. -/
theorem cell8_meet : iter 39 811544338 = iter 39 7303899041 := by
  decide +kernel
/-- Cell 9 at j = 2751: u = 675 + 2751*1024 = 2817699, B = 1622994706, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1622994706 = 1 ∧ iter 126 14606952353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1622994706 ↔ P 14606952353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 9639479. -/
theorem cell9_meet : iter 28 1622994706 = iter 28 14606952353 := by
  decide +kernel
/-- Cell 10 at j = 2751: u = 163 + 2751*2048 = 5634211, B = 3245305618, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 3245305618 = 1 ∧ iter 127 29207750561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3245305618 ↔ P 29207750561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 1044377. -/
theorem cell10_meet : iter 75 3245305618 = iter 75 29207750561 := by
  decide +kernel
/-- Cell 11 at j = 2751: u = 1187 + 2751*4096 = 11269283, B = 6491107090, arrivals 112/128. -/
theorem cell11_arrivals :
    iter 112 6491107090 = 1 ∧ iter 128 58419963809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6491107090 ↔ P 58419963809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 6491107090 = iter 127 58419963809 := by
  decide +kernel
/-- Cell 12 at j = 2751: u = 7331 + 2751*8192 = 22543523, B = 12985069330, arrivals 129/121. -/
theorem cell12_arrivals :
    iter 129 12985069330 = 1 ∧ iter 121 116865623969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12985069330 ↔ P 116865623969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 12985069330 = iter 128 116865623969 := by
  decide +kernel
/-- Cell 13 at j = 2751: u = 3235 + 2751*16384 = 45075619, B = 25963556626, arrivals 98/130. -/
theorem cell13_arrivals :
    iter 98 25963556626 = 1 ∧ iter 130 233672009633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25963556626 ↔ P 233672009633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 2. -/
theorem cell13_meet : iter 129 25963556626 = iter 129 233672009633 := by
  decide +kernel
/-- Cell 14 at j = 2751: u = 11427 + 2751*32768 = 90156195, B = 51929968402, arrivals 99/169. -/
theorem cell14_arrivals :
    iter 99 51929968402 = 1 ∧ iter 169 467369715617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51929968402 ↔ P 467369715617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 51929968402 = iter 168 467369715617 := by
  decide +kernel
/-- Cell 16 at j = 2751: u = 27811 + 2751*131072 = 360606883, B = 207709564690, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 207709564690 = 1 ∧ iter 190 1869386082209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207709564690 ↔ P 1869386082209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 36593948. -/
theorem cell16_meet : iter 41 207709564690 = iter 41 1869386082209 := by
  decide +kernel
/-- Cell 17 at j = 2751: u = 224419 + 2751*262144 = 721382563, B = 415516356370, arrivals 126/126. -/
theorem cell17_arrivals :
    iter 126 415516356370 = 1 ∧ iter 126 3739647207329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415516356370 ↔ P 3739647207329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 104, value 1640. -/
theorem cell17_meet : iter 104 415516356370 = iter 104 3739647207329 := by
  decide +kernel
/-- Cell 18 at j = 2751: u = 93347 + 2751*524288 = 1442409635, B = 830827949842, arrivals 103/295. -/
theorem cell18_arrivals :
    iter 103 830827949842 = 1 ∧ iter 295 7477451548577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830827949842 ↔ P 7477451548577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 294, value 2. -/
theorem cell18_meet : iter 294 830827949842 = iter 294 7477451548577 := by
  decide +kernel
/-- Cell 28 at j = 2751: u = 409824419 + 2751*452984832 = 1246571097251, B = 718024952016658, arrivals 132/132. -/
theorem cell28_arrivals :
    iter 132 718024952016658 = 1 ∧ iter 132 6462224568149921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718024952016658 ↔ P 6462224568149921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 84333677789. -/
theorem cell28_meet : iter 40 718024952016658 = iter 40 6462224568149921 := by
  decide +kernel
/-- The 0 opposite-parity cells at j = 2751: []. -/
theorem never_meet_cells (k : Nat) : True := trivial

end GuardedOutstandingJ2751
