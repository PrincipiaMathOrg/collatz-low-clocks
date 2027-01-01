set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1014.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1014, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1014 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1014.  For the 14 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1014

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










/-- Cell 0 at j = 1014: u = 0 + 1014*2 = 2028, B = 1168210, arrivals 144/101. -/
theorem cell0_arrivals :
    iter 144 1168210 = 1 ∧ iter 101 10513889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168210 ↔ P 10513889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1168210 ≠ iter k 10513889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1014: u = 1 + 1014*4 = 4057, B = 2336914, arrivals 88/107. -/
theorem cell1_arrivals :
    iter 88 2336914 = 1 ∧ iter 107 21032225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2336914 ↔ P 21032225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2336914 ≠ iter k 21032225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1014: u = 7 + 1014*8 = 8119, B = 4676626, arrivals 108/103. -/
theorem cell2_arrivals :
    iter 108 4676626 = 1 ∧ iter 103 42089633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4676626 ↔ P 42089633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4676626 ≠ iter k 42089633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1014: u = 11 + 1014*16 = 16235, B = 9351442, arrivals 193/120. -/
theorem cell3_arrivals :
    iter 193 9351442 = 1 ∧ iter 120 84162977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9351442 ↔ P 84162977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9351442 ≠ iter k 84162977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1014: u = 19 + 1014*32 = 32467, B = 18701074, arrivals 56/105. -/
theorem cell4_arrivals :
    iter 56 18701074 = 1 ∧ iter 105 168309665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18701074 ↔ P 168309665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18701074 ≠ iter k 168309665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1014: u = 3 + 1014*64 = 64899, B = 37381906, arrivals 57/106. -/
theorem cell5_arrivals :
    iter 57 37381906 = 1 ∧ iter 106 336437153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37381906 ↔ P 336437153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37381906 ≠ iter k 336437153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1014: u = 99 + 1014*128 = 129891, B = 74817298, arrivals 107/196. -/
theorem cell6_arrivals :
    iter 107 74817298 = 1 ∧ iter 196 673355681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74817298 ↔ P 673355681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 74817298 ≠ iter k 673355681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1014: u = 35 + 1014*256 = 259619, B = 149540626, arrivals 124/151. -/
theorem cell7_arrivals :
    iter 124 149540626 = 1 ∧ iter 151 1345865633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149540626 ↔ P 1345865633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 149540626 ≠ iter k 1345865633 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1014: u = 419 + 1014*512 = 519587, B = 299282194, arrivals 109/144. -/
theorem cell8_arrivals :
    iter 109 299282194 = 1 ∧ iter 144 2693539745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299282194 ↔ P 2693539745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 299282194 ≠ iter k 2693539745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1014: u = 675 + 1014*1024 = 1039011, B = 598470418, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 598470418 = 1 ∧ iter 142 5386233761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598470418 ↔ P 5386233761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 21692. -/
theorem cell9_meet : iter 94 598470418 = iter 94 5386233761 := by
  decide +kernel
/-- Cell 10 at j = 1014: u = 163 + 1014*2048 = 2076835, B = 1196257042, arrivals 127/146. -/
theorem cell10_arrivals :
    iter 127 1196257042 = 1 ∧ iter 146 10766313377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196257042 ↔ P 10766313377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1196257042 ≠ iter k 10766313377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1014: u = 1187 + 1014*4096 = 4154531, B = 2393009938, arrivals 117/163. -/
theorem cell11_arrivals :
    iter 117 2393009938 = 1 ∧ iter 163 21537089441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2393009938 ↔ P 21537089441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 2393009938 = iter 162 21537089441 := by
  decide +kernel
/-- Cell 12 at j = 1014: u = 7331 + 1014*8192 = 8314019, B = 4788875026, arrivals 129/202. -/
theorem cell12_arrivals :
    iter 129 4788875026 = 1 ∧ iter 202 43099875233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4788875026 ↔ P 43099875233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4788875026 ≠ iter k 43099875233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1014: u = 3235 + 1014*16384 = 16616611, B = 9571168018, arrivals 184/146. -/
theorem cell13_arrivals :
    iter 184 9571168018 = 1 ∧ iter 146 86140512161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9571168018 ↔ P 86140512161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 9571168018 = iter 183 86140512161 := by
  decide +kernel
/-- Cell 14 at j = 1014: u = 11427 + 1014*32768 = 33238179, B = 19145191186, arrivals 115/185. -/
theorem cell14_arrivals :
    iter 115 19145191186 = 1 ∧ iter 185 172306720673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19145191186 ↔ P 172306720673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 19145191186 = iter 184 172306720673 := by
  decide +kernel
/-- Cell 16 at j = 1014: u = 27811 + 1014*131072 = 132934819, B = 76570455826, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 76570455826 = 1 ∧ iter 187 689134102433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76570455826 ↔ P 689134102433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 1382942342. -/
theorem cell16_meet : iter 47 76570455826 = iter 47 689134102433 := by
  decide +kernel
/-- Cell 17 at j = 1014: u = 224419 + 1014*262144 = 266038435, B = 153238138642, arrivals 134/207. -/
theorem cell17_arrivals :
    iter 134 153238138642 = 1 ∧ iter 207 1379143247777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153238138642 ↔ P 1379143247777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 153238138642 ≠ iter k 1379143247777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1014: u = 93347 + 1014*524288 = 531721379, B = 306271514386, arrivals 154/203. -/
theorem cell18_arrivals :
    iter 154 306271514386 = 1 ∧ iter 203 2756443629473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306271514386 ↔ P 2756443629473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 306271514386 ≠ iter k 2756443629473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1014: u = 409824419 + 1014*452984832 = 459736444067, B = 264808191782674, arrivals 213/316. -/
theorem cell28_arrivals :
    iter 213 264808191782674 = 1 ∧ iter 316 2383273726044065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264808191782674 ↔ P 2383273726044065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 264808191782674 ≠ iter k 2383273726044065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 14 opposite-parity cells at j = 1014: [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1168210 ≠ iter k 10513889 ∧
    iter k 2336914 ≠ iter k 21032225 ∧
    iter k 4676626 ≠ iter k 42089633 ∧
    iter k 9351442 ≠ iter k 84162977 ∧
    iter k 18701074 ≠ iter k 168309665 ∧
    iter k 37381906 ≠ iter k 336437153 ∧
    iter k 74817298 ≠ iter k 673355681 ∧
    iter k 149540626 ≠ iter k 1345865633 ∧
    iter k 299282194 ≠ iter k 2693539745 ∧
    iter k 1196257042 ≠ iter k 10766313377 ∧
    iter k 4788875026 ≠ iter k 43099875233 ∧
    iter k 153238138642 ≠ iter k 1379143247777 ∧
    iter k 306271514386 ≠ iter k 2756443629473 ∧
    iter k 264808191782674 ≠ iter k 2383273726044065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1014
