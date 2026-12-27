set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2260.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2260, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2260 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2260.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2260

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










/-- Cell 0 at j = 2260: u = 0 + 2260*2 = 4520, B = 2603602, arrivals 134/134. -/
theorem cell0_arrivals :
    iter 134 2603602 = 1 ∧ iter 134 23432417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2603602 ↔ P 23432417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 911. -/
theorem cell0_meet : iter 105 2603602 = iter 105 23432417 := by
  decide +kernel
/-- Cell 1 at j = 2260: u = 1 + 2260*4 = 9041, B = 5207698, arrivals 51/105. -/
theorem cell1_arrivals :
    iter 51 5207698 = 1 ∧ iter 105 46869281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5207698 ↔ P 46869281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5207698 = iter 104 46869281 := by
  decide +kernel
/-- Cell 2 at j = 2260: u = 7 + 2260*8 = 18087, B = 10418194, arrivals 144/144. -/
theorem cell2_arrivals :
    iter 144 10418194 = 1 ∧ iter 144 93763745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10418194 ↔ P 93763745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 41, value 148673. -/
theorem cell2_meet : iter 41 10418194 = iter 41 93763745 := by
  decide +kernel
/-- Cell 3 at j = 2260: u = 11 + 2260*16 = 36171, B = 20834578, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 20834578 = 1 ∧ iter 107 187511201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20834578 ↔ P 187511201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 469838. -/
theorem cell3_meet : iter 34 20834578 = iter 34 187511201 := by
  decide +kernel
/-- Cell 4 at j = 2260: u = 19 + 2260*32 = 72339, B = 41667346, arrivals 73/92. -/
theorem cell4_arrivals :
    iter 73 41667346 = 1 ∧ iter 92 375006113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41667346 ↔ P 375006113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41667346 ≠ iter k 375006113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2260: u = 3 + 2260*64 = 144643, B = 83314450, arrivals 139/123. -/
theorem cell5_arrivals :
    iter 139 83314450 = 1 ∧ iter 123 749830049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83314450 ↔ P 749830049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 83314450 = iter 138 749830049 := by
  decide +kernel
/-- Cell 6 at j = 2260: u = 99 + 2260*128 = 289379, B = 166682386, arrivals 94/75. -/
theorem cell6_arrivals :
    iter 94 166682386 = 1 ∧ iter 75 1500141473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166682386 ↔ P 1500141473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166682386 ≠ iter k 1500141473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2260: u = 35 + 2260*256 = 578595, B = 333270802, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 333270802 = 1 ∧ iter 122 2999437217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333270802 ↔ P 2999437217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33364712. -/
theorem cell7_meet : iter 16 333270802 = iter 16 2999437217 := by
  decide +kernel
/-- Cell 8 at j = 2260: u = 419 + 2260*512 = 1157539, B = 666742546, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 666742546 = 1 ∧ iter 158 6000682913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666742546 ↔ P 6000682913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 5939993. -/
theorem cell8_meet : iter 29 666742546 = iter 29 6000682913 := by
  decide +kernel
/-- Cell 9 at j = 2260: u = 675 + 2260*1024 = 2314915, B = 1333391122, arrivals 159/319. -/
theorem cell9_arrivals :
    iter 159 1333391122 = 1 ∧ iter 319 12000520097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1333391122 ↔ P 12000520097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 318, value 2. -/
theorem cell9_meet : iter 318 1333391122 = iter 318 12000520097 := by
  decide +kernel
/-- Cell 10 at j = 2260: u = 163 + 2260*2048 = 4628643, B = 2666098450, arrivals 114/236. -/
theorem cell10_arrivals :
    iter 114 2666098450 = 1 ∧ iter 236 23994886049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2666098450 ↔ P 23994886049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 235, value 2. -/
theorem cell10_meet : iter 235 2666098450 = iter 235 23994886049 := by
  decide +kernel
/-- Cell 11 at j = 2260: u = 1187 + 2260*4096 = 9258147, B = 5332692754, arrivals 161/134. -/
theorem cell11_arrivals :
    iter 161 5332692754 = 1 ∧ iter 134 47994234785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5332692754 ↔ P 47994234785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5332692754 ≠ iter k 47994234785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2260: u = 7331 + 2260*8192 = 18521251, B = 10668240658, arrivals 154/116. -/
theorem cell12_arrivals :
    iter 154 10668240658 = 1 ∧ iter 116 96014165921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10668240658 ↔ P 96014165921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10668240658 = iter 153 96014165921 := by
  decide +kernel
/-- Cell 13 at j = 2260: u = 3235 + 2260*16384 = 37031075, B = 21329899282, arrivals 117/212. -/
theorem cell13_arrivals :
    iter 117 21329899282 = 1 ∧ iter 212 191969093537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21329899282 ↔ P 191969093537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21329899282 ≠ iter k 191969093537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2260: u = 11427 + 2260*32768 = 74067107, B = 42662653714, arrivals 202/202. -/
theorem cell14_arrivals :
    iter 202 42662653714 = 1 ∧ iter 202 383963883425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42662653714 ↔ P 383963883425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 67646159. -/
theorem cell14_meet : iter 41 42662653714 = iter 41 383963883425 := by
  decide +kernel
/-- Cell 16 at j = 2260: u = 27811 + 2260*131072 = 296250531, B = 170640305938, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 170640305938 = 1 ∧ iter 158 1535762753441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170640305938 ↔ P 1535762753441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 1640. -/
theorem cell16_meet : iter 136 170640305938 = iter 136 1535762753441 := by
  decide +kernel
/-- Cell 17 at j = 2260: u = 224419 + 2260*262144 = 592669859, B = 341377838866, arrivals 148/205. -/
theorem cell17_arrivals :
    iter 148 341377838866 = 1 ∧ iter 205 3072400549793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341377838866 ↔ P 3072400549793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 341377838866 ≠ iter k 3072400549793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2260: u = 93347 + 2260*524288 = 1184984227, B = 682550914834, arrivals 217/152. -/
theorem cell18_arrivals :
    iter 217 682550914834 = 1 ∧ iter 152 6142958233505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682550914834 ↔ P 6142958233505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 682550914834 ≠ iter k 6142958233505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2260: u = 409824419 + 2260*452984832 = 1024155544739, B = 589913593769746, arrivals 333/154. -/
theorem cell28_arrivals :
    iter 333 589913593769746 = 1 ∧ iter 154 5309222343927713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589913593769746 ↔ P 5309222343927713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 589913593769746 ≠ iter k 5309222343927713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2260: [4, 6, 11, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 41667346 ≠ iter k 375006113 ∧
    iter k 166682386 ≠ iter k 1500141473 ∧
    iter k 5332692754 ≠ iter k 47994234785 ∧
    iter k 21329899282 ≠ iter k 191969093537 ∧
    iter k 341377838866 ≠ iter k 3072400549793 ∧
    iter k 682550914834 ≠ iter k 6142958233505 ∧
    iter k 589913593769746 ≠ iter k 5309222343927713 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2260
