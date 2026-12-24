set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1531.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1531, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1531 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1531.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1531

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










/-- Cell 0 at j = 1531: u = 0 + 1531*2 = 3062, B = 1763794, arrivals 86/113. -/
theorem cell0_arrivals :
    iter 86 1763794 = 1 ∧ iter 113 15874145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1763794 ↔ P 15874145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1763794 ≠ iter k 15874145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1531: u = 1 + 1531*4 = 6125, B = 3528082, arrivals 87/98. -/
theorem cell1_arrivals :
    iter 87 3528082 = 1 ∧ iter 98 31752737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3528082 ↔ P 31752737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3528082 ≠ iter k 31752737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1531: u = 7 + 1531*8 = 12255, B = 7058962, arrivals 88/229. -/
theorem cell2_arrivals :
    iter 88 7058962 = 1 ∧ iter 229 63530657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7058962 ↔ P 63530657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7058962 ≠ iter k 63530657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1531: u = 11 + 1531*16 = 24507, B = 14116114, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 14116114 = 1 ∧ iter 116 127045025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14116114 ↔ P 127045025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 151085. -/
theorem cell3_meet : iter 43 14116114 = iter 43 127045025 := by
  decide +kernel
/-- Cell 4 at j = 1531: u = 19 + 1531*32 = 49011, B = 28230418, arrivals 90/117. -/
theorem cell4_arrivals :
    iter 90 28230418 = 1 ∧ iter 117 254073761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28230418 ↔ P 254073761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28230418 ≠ iter k 254073761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1531: u = 3 + 1531*64 = 97987, B = 56440594, arrivals 118/148. -/
theorem cell5_arrivals :
    iter 118 56440594 = 1 ∧ iter 148 507965345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56440594 ↔ P 507965345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 56440594 = iter 147 507965345 := by
  decide +kernel
/-- Cell 6 at j = 1531: u = 99 + 1531*128 = 196067, B = 112934674, arrivals 149/176. -/
theorem cell6_arrivals :
    iter 149 112934674 = 1 ∧ iter 176 1016412065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112934674 ↔ P 1016412065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 112934674 ≠ iter k 1016412065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1531: u = 35 + 1531*256 = 391971, B = 225775378, arrivals 215/215. -/
theorem cell7_arrivals :
    iter 215 225775378 = 1 ∧ iter 215 2031978401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225775378 ↔ P 2031978401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 171641774. -/
theorem cell7_meet : iter 21 225775378 = iter 21 2031978401 := by
  decide +kernel
/-- Cell 8 at j = 1531: u = 419 + 1531*512 = 784291, B = 451751698, arrivals 124/151. -/
theorem cell8_arrivals :
    iter 124 451751698 = 1 ∧ iter 151 4065765281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451751698 ↔ P 4065765281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 451751698 ≠ iter k 4065765281 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1531: u = 675 + 1531*1024 = 1568419, B = 903409426, arrivals 95/133. -/
theorem cell9_arrivals :
    iter 95 903409426 = 1 ∧ iter 133 8130684833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903409426 ↔ P 8130684833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 132, value 2. -/
theorem cell9_meet : iter 132 903409426 = iter 132 8130684833 := by
  decide +kernel
/-- Cell 10 at j = 1531: u = 163 + 1531*2048 = 3135651, B = 1806135058, arrivals 123/199. -/
theorem cell10_arrivals :
    iter 123 1806135058 = 1 ∧ iter 199 16255215521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1806135058 ↔ P 16255215521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 198, value 2. -/
theorem cell10_meet : iter 198 1806135058 = iter 198 16255215521 := by
  decide +kernel
/-- Cell 11 at j = 1531: u = 1187 + 1531*4096 = 6272163, B = 3612765970, arrivals 111/97. -/
theorem cell11_arrivals :
    iter 111 3612765970 = 1 ∧ iter 97 32514893729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3612765970 ↔ P 32514893729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 110, value 2. -/
theorem cell11_meet : iter 110 3612765970 = iter 110 32514893729 := by
  decide +kernel
/-- Cell 12 at j = 1531: u = 7331 + 1531*8192 = 12549283, B = 7228387090, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 7228387090 = 1 ∧ iter 128 65055483809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7228387090 ↔ P 65055483809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 40751552. -/
theorem cell12_meet : iter 36 7228387090 = iter 36 65055483809 := by
  decide +kernel
/-- Cell 13 at j = 1531: u = 3235 + 1531*16384 = 25087139, B = 14450192146, arrivals 221/137. -/
theorem cell13_arrivals :
    iter 221 14450192146 = 1 ∧ iter 137 130051729313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14450192146 ↔ P 130051729313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 220, value 2. -/
theorem cell13_meet : iter 220 14450192146 = iter 220 130051729313 := by
  decide +kernel
/-- Cell 14 at j = 1531: u = 11427 + 1531*32768 = 50179235, B = 28903239442, arrivals 287/211. -/
theorem cell14_arrivals :
    iter 287 28903239442 = 1 ∧ iter 211 260129154977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28903239442 ↔ P 260129154977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 286, value 2. -/
theorem cell14_meet : iter 286 28903239442 = iter 286 260129154977 := by
  decide +kernel
/-- Cell 16 at j = 1531: u = 27811 + 1531*131072 = 200699043, B = 115602648850, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 115602648850 = 1 ∧ iter 132 1040423839649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115602648850 ↔ P 1040423839649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 228866888. -/
theorem cell16_meet : iter 28 115602648850 = iter 28 1040423839649 := by
  decide +kernel
/-- Cell 17 at j = 1531: u = 224419 + 1531*262144 = 401566883, B = 231302524690, arrivals 152/187. -/
theorem cell17_arrivals :
    iter 152 231302524690 = 1 ∧ iter 187 2081722722209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231302524690 ↔ P 2081722722209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 231302524690 ≠ iter k 2081722722209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1531: u = 93347 + 1531*524288 = 802778275, B = 462400286482, arrivals 134/150. -/
theorem cell18_arrivals :
    iter 134 462400286482 = 1 ∧ iter 150 4161602578337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462400286482 ↔ P 4161602578337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 462400286482 = iter 149 4161602578337 := by
  decide +kernel
/-- Cell 28 at j = 1531: u = 409824419 + 1531*452984832 = 693929602211, B = 399703450873618, arrivals 193/231. -/
theorem cell28_arrivals :
    iter 193 399703450873618 = 1 ∧ iter 231 3597331057862561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399703450873618 ↔ P 3597331057862561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 230, value 2. -/
theorem cell28_meet : iter 230 399703450873618 = iter 230 3597331057862561 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1531: [0, 1, 2, 4, 6, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1763794 ≠ iter k 15874145 ∧
    iter k 3528082 ≠ iter k 31752737 ∧
    iter k 7058962 ≠ iter k 63530657 ∧
    iter k 28230418 ≠ iter k 254073761 ∧
    iter k 112934674 ≠ iter k 1016412065 ∧
    iter k 451751698 ≠ iter k 4065765281 ∧
    iter k 231302524690 ≠ iter k 2081722722209 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1531
