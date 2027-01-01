set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1722.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1722, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1722 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1722.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1722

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










/-- Cell 0 at j = 1722: u = 0 + 1722*2 = 3444, B = 1983826, arrivals 83/113. -/
theorem cell0_arrivals :
    iter 83 1983826 = 1 ∧ iter 113 17854433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1983826 ↔ P 17854433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1983826 = iter 112 17854433 := by
  decide +kernel
/-- Cell 1 at j = 1722: u = 1 + 1722*4 = 6889, B = 3968146, arrivals 84/84. -/
theorem cell1_arrivals :
    iter 84 3968146 = 1 ∧ iter 84 35713313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3968146 ↔ P 35713313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 282818. -/
theorem cell1_meet : iter 26 3968146 = iter 26 35713313 := by
  decide +kernel
/-- Cell 2 at j = 1722: u = 7 + 1722*8 = 13783, B = 7939090, arrivals 112/112. -/
theorem cell2_arrivals :
    iter 112 7939090 = 1 ∧ iter 112 71451809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7939090 ↔ P 71451809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 1010. -/
theorem cell2_meet : iter 70 7939090 = iter 70 71451809 := by
  decide +kernel
/-- Cell 3 at j = 1722: u = 11 + 1722*16 = 27563, B = 15876370, arrivals 170/170. -/
theorem cell3_arrivals :
    iter 170 15876370 = 1 ∧ iter 170 142887329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15876370 ↔ P 142887329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 326990. -/
theorem cell3_meet : iter 69 15876370 = iter 69 142887329 := by
  decide +kernel
/-- Cell 4 at j = 1722: u = 19 + 1722*32 = 55123, B = 31750930, arrivals 98/87. -/
theorem cell4_arrivals :
    iter 98 31750930 = 1 ∧ iter 87 285758369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31750930 ↔ P 285758369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31750930 ≠ iter k 285758369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1722: u = 3 + 1722*64 = 110211, B = 63481618, arrivals 118/118. -/
theorem cell5_arrivals :
    iter 118 63481618 = 1 ∧ iter 118 571334561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63481618 ↔ P 571334561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 5090006. -/
theorem cell5_meet : iter 29 63481618 = iter 29 571334561 := by
  decide +kernel
/-- Cell 6 at j = 1722: u = 99 + 1722*128 = 220515, B = 127016722, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 127016722 = 1 ∧ iter 89 1143150497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127016722 ↔ P 1143150497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 12070280. -/
theorem cell6_meet : iter 24 127016722 = iter 24 1143150497 := by
  decide +kernel
/-- Cell 7 at j = 1722: u = 35 + 1722*256 = 440867, B = 253939474, arrivals 74/174. -/
theorem cell7_arrivals :
    iter 74 253939474 = 1 ∧ iter 174 2285455265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253939474 ↔ P 2285455265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 173, value 2. -/
theorem cell7_meet : iter 173 253939474 = iter 173 2285455265 := by
  decide +kernel
/-- Cell 8 at j = 1722: u = 419 + 1722*512 = 882083, B = 508079890, arrivals 137/91. -/
theorem cell8_arrivals :
    iter 137 508079890 = 1 ∧ iter 91 4572719009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508079890 ↔ P 4572719009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2. -/
theorem cell8_meet : iter 136 508079890 = iter 136 4572719009 := by
  decide +kernel
/-- Cell 9 at j = 1722: u = 675 + 1722*1024 = 1764003, B = 1016065810, arrivals 138/203. -/
theorem cell9_arrivals :
    iter 138 1016065810 = 1 ∧ iter 203 9144592289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016065810 ↔ P 9144592289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1016065810 ≠ iter k 9144592289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1722: u = 163 + 1722*2048 = 3526819, B = 2031447826, arrivals 123/142. -/
theorem cell10_arrivals :
    iter 123 2031447826 = 1 ∧ iter 142 18283030433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2031447826 ↔ P 18283030433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2031447826 ≠ iter k 18283030433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1722: u = 1187 + 1722*4096 = 7054499, B = 4063391506, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4063391506 = 1 ∧ iter 132 36570523553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4063391506 ↔ P 36570523553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 48267533. -/
theorem cell11_meet : iter 27 4063391506 = iter 27 36570523553 := by
  decide +kernel
/-- Cell 12 at j = 1722: u = 7331 + 1722*8192 = 14113955, B = 8129638162, arrivals 122/206. -/
theorem cell12_arrivals :
    iter 122 8129638162 = 1 ∧ iter 206 73166743457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8129638162 ↔ P 73166743457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8129638162 = iter 205 73166743457 := by
  decide +kernel
/-- Cell 13 at j = 1722: u = 3235 + 1722*16384 = 28216483, B = 16252694290, arrivals 145/180. -/
theorem cell13_arrivals :
    iter 145 16252694290 = 1 ∧ iter 180 146274248609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16252694290 ↔ P 146274248609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16252694290 ≠ iter k 146274248609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1722: u = 11427 + 1722*32768 = 56437923, B = 32508243730, arrivals 211/135. -/
theorem cell14_arrivals :
    iter 211 32508243730 = 1 ∧ iter 135 292574193569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32508243730 ↔ P 292574193569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 210, value 2. -/
theorem cell14_meet : iter 210 32508243730 = iter 210 292574193569 := by
  decide +kernel
/-- Cell 16 at j = 1722: u = 27811 + 1722*131072 = 225733795, B = 130022666002, arrivals 221/183. -/
theorem cell16_arrivals :
    iter 221 130022666002 = 1 ∧ iter 183 1170203994017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130022666002 ↔ P 1170203994017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 130022666002 = iter 220 1170203994017 := by
  decide +kernel
/-- Cell 17 at j = 1722: u = 224419 + 1722*262144 = 451636387, B = 260142558994, arrivals 127/127. -/
theorem cell17_arrivals :
    iter 127 260142558994 = 1 ∧ iter 127 2341283030945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260142558994 ↔ P 2341283030945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 8507. -/
theorem cell17_meet : iter 74 260142558994 = iter 74 2341283030945 := by
  decide +kernel
/-- Cell 18 at j = 1722: u = 93347 + 1722*524288 = 902917283, B = 520080355090, arrivals 261/261. -/
theorem cell18_arrivals :
    iter 261 520080355090 = 1 ∧ iter 261 4680723195809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520080355090 ↔ P 4680723195809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 2229048902. -/
theorem cell18_meet : iter 57 520080355090 = iter 57 4680723195809 := by
  decide +kernel
/-- Cell 28 at j = 1722: u = 409824419 + 1722*452984832 = 780449705123, B = 449539030150930, arrivals 155/220. -/
theorem cell28_arrivals :
    iter 155 449539030150930 = 1 ∧ iter 220 4045851271358369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449539030150930 ↔ P 4045851271358369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 449539030150930 ≠ iter k 4045851271358369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1722: [4, 9, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31750930 ≠ iter k 285758369 ∧
    iter k 1016065810 ≠ iter k 9144592289 ∧
    iter k 2031447826 ≠ iter k 18283030433 ∧
    iter k 16252694290 ≠ iter k 146274248609 ∧
    iter k 449539030150930 ≠ iter k 4045851271358369 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1722
