set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1461.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1461, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1461 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1461.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1461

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










/-- Cell 0 at j = 1461: u = 0 + 1461*2 = 2922, B = 1683154, arrivals 143/89. -/
theorem cell0_arrivals :
    iter 143 1683154 = 1 ∧ iter 89 15148385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1683154 ↔ P 15148385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1683154 = iter 142 15148385 := by
  decide +kernel
/-- Cell 1 at j = 1461: u = 1 + 1461*4 = 5845, B = 3366802, arrivals 182/163. -/
theorem cell1_arrivals :
    iter 182 3366802 = 1 ∧ iter 163 30301217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3366802 ↔ P 30301217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3366802 ≠ iter k 30301217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1461: u = 7 + 1461*8 = 11695, B = 6736402, arrivals 156/248. -/
theorem cell2_arrivals :
    iter 156 6736402 = 1 ∧ iter 248 60627617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6736402 ↔ P 60627617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 247, value 2. -/
theorem cell2_meet : iter 247 6736402 = iter 247 60627617 := by
  decide +kernel
/-- Cell 3 at j = 1461: u = 11 + 1461*16 = 23387, B = 13470994, arrivals 92/119. -/
theorem cell3_arrivals :
    iter 92 13470994 = 1 ∧ iter 119 121238945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13470994 ↔ P 121238945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13470994 ≠ iter k 121238945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1461: u = 19 + 1461*32 = 46771, B = 26940178, arrivals 77/109. -/
theorem cell4_arrivals :
    iter 77 26940178 = 1 ∧ iter 109 242461601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26940178 ↔ P 242461601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 26940178 = iter 108 242461601 := by
  decide +kernel
/-- Cell 5 at j = 1461: u = 3 + 1461*64 = 93507, B = 53860114, arrivals 205/102. -/
theorem cell5_arrivals :
    iter 205 53860114 = 1 ∧ iter 102 484741025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53860114 ↔ P 484741025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53860114 ≠ iter k 484741025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1461: u = 99 + 1461*128 = 187107, B = 107773714, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 107773714 = 1 ∧ iter 111 969963425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107773714 ↔ P 969963425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 45623. -/
theorem cell6_meet : iter 54 107773714 = iter 54 969963425 := by
  decide +kernel
/-- Cell 7 at j = 1461: u = 35 + 1461*256 = 374051, B = 215453458, arrivals 142/104. -/
theorem cell7_arrivals :
    iter 142 215453458 = 1 ∧ iter 104 1939081121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215453458 ↔ P 1939081121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 141, value 2. -/
theorem cell7_meet : iter 141 215453458 = iter 141 1939081121 := by
  decide +kernel
/-- Cell 8 at j = 1461: u = 419 + 1461*512 = 748451, B = 431107858, arrivals 254/124. -/
theorem cell8_arrivals :
    iter 254 431107858 = 1 ∧ iter 124 3879970721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431107858 ↔ P 3879970721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 253, value 2. -/
theorem cell8_meet : iter 253 431107858 = iter 253 3879970721 := by
  decide +kernel
/-- Cell 9 at j = 1461: u = 675 + 1461*1024 = 1496739, B = 862121746, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 862121746 = 1 ∧ iter 98 7759095713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862121746 ↔ P 7759095713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 27308873. -/
theorem cell9_meet : iter 24 862121746 = iter 24 7759095713 := by
  decide +kernel
/-- Cell 10 at j = 1461: u = 163 + 1461*2048 = 2992291, B = 1723559698, arrivals 167/210. -/
theorem cell10_arrivals :
    iter 167 1723559698 = 1 ∧ iter 210 15512037281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1723559698 ↔ P 15512037281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1723559698 ≠ iter k 15512037281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1461: u = 1187 + 1461*4096 = 5985443, B = 3447615250, arrivals 192/192. -/
theorem cell11_arrivals :
    iter 192 3447615250 = 1 ∧ iter 192 31028537249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3447615250 ↔ P 31028537249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 61429430. -/
theorem cell11_meet : iter 28 3447615250 = iter 28 31028537249 := by
  decide +kernel
/-- Cell 12 at j = 1461: u = 7331 + 1461*8192 = 11975843, B = 6898085650, arrivals 101/117. -/
theorem cell12_arrivals :
    iter 101 6898085650 = 1 ∧ iter 117 62082770849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6898085650 ↔ P 62082770849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 116, value 2. -/
theorem cell12_meet : iter 116 6898085650 = iter 116 62082770849 := by
  decide +kernel
/-- Cell 13 at j = 1461: u = 3235 + 1461*16384 = 23940259, B = 13789589266, arrivals 118/118. -/
theorem cell13_arrivals :
    iter 118 13789589266 = 1 ∧ iter 118 124106303393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13789589266 ↔ P 124106303393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 607358. -/
theorem cell13_meet : iter 43 13789589266 = iter 43 124106303393 := by
  decide +kernel
/-- Cell 14 at j = 1461: u = 11427 + 1461*32768 = 47885475, B = 27582033682, arrivals 260/260. -/
theorem cell14_arrivals :
    iter 260 27582033682 = 1 ∧ iter 260 248238303137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27582033682 ↔ P 248238303137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 69110894. -/
theorem cell14_meet : iter 34 27582033682 = iter 34 248238303137 := by
  decide +kernel
/-- Cell 16 at j = 1461: u = 27811 + 1461*131072 = 191524003, B = 110317825810, arrivals 121/170. -/
theorem cell16_arrivals :
    iter 121 110317825810 = 1 ∧ iter 170 992860432289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110317825810 ↔ P 992860432289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 110317825810 ≠ iter k 992860432289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1461: u = 224419 + 1461*262144 = 383216803, B = 220732878610, arrivals 106/190. -/
theorem cell17_arrivals :
    iter 106 220732878610 = 1 ∧ iter 190 1986595907489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220732878610 ↔ P 1986595907489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 220732878610 = iter 189 1986595907489 := by
  decide +kernel
/-- Cell 18 at j = 1461: u = 93347 + 1461*524288 = 766078115, B = 441260994322, arrivals 172/207. -/
theorem cell18_arrivals :
    iter 172 441260994322 = 1 ∧ iter 207 3971348948897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441260994322 ↔ P 3971348948897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 441260994322 ≠ iter k 3971348948897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1461: u = 409824419 + 1461*452984832 = 662220663971, B = 381439102447378, arrivals 288/196. -/
theorem cell28_arrivals :
    iter 288 381439102447378 = 1 ∧ iter 196 3432951922026401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381439102447378 ↔ P 3432951922026401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 287, value 2. -/
theorem cell28_meet : iter 287 381439102447378 = iter 287 3432951922026401 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1461: [1, 3, 5, 10, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3366802 ≠ iter k 30301217 ∧
    iter k 13470994 ≠ iter k 121238945 ∧
    iter k 53860114 ≠ iter k 484741025 ∧
    iter k 1723559698 ≠ iter k 15512037281 ∧
    iter k 110317825810 ≠ iter k 992860432289 ∧
    iter k 441260994322 ≠ iter k 3971348948897 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1461
