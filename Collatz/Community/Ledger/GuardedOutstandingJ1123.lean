set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1123.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1123, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1123 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1123.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1123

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










/-- Cell 0 at j = 1123: u = 0 + 1123*2 = 2246, B = 1293778, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 1293778 = 1 ∧ iter 95 11644001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1293778 ↔ P 11644001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 11846. -/
theorem cell0_meet : iter 67 1293778 = iter 67 11644001 := by
  decide +kernel
/-- Cell 1 at j = 1123: u = 1 + 1123*4 = 4493, B = 2588050, arrivals 66/104. -/
theorem cell1_arrivals :
    iter 66 2588050 = 1 ∧ iter 104 23292449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2588050 ↔ P 23292449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 2588050 = iter 103 23292449 := by
  decide +kernel
/-- Cell 2 at j = 1123: u = 7 + 1123*8 = 8991, B = 5178898, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 5178898 = 1 ∧ iter 143 46610081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5178898 ↔ P 46610081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 67, value 587. -/
theorem cell2_meet : iter 67 5178898 = iter 67 46610081 := by
  decide +kernel
/-- Cell 3 at j = 1123: u = 11 + 1123*16 = 17979, B = 10355986, arrivals 71/120. -/
theorem cell3_arrivals :
    iter 71 10355986 = 1 ∧ iter 120 93203873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10355986 ↔ P 93203873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10355986 ≠ iter k 93203873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1123: u = 19 + 1123*32 = 35955, B = 20710162, arrivals 72/107. -/
theorem cell4_arrivals :
    iter 72 20710162 = 1 ∧ iter 107 186391457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20710162 ↔ P 186391457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20710162 ≠ iter k 186391457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1123: u = 3 + 1123*64 = 71875, B = 41400082, arrivals 100/108. -/
theorem cell5_arrivals :
    iter 100 41400082 = 1 ∧ iter 108 372600737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41400082 ↔ P 372600737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 41400082 = iter 107 372600737 := by
  decide +kernel
/-- Cell 6 at j = 1123: u = 99 + 1123*128 = 143843, B = 82853650, arrivals 109/123. -/
theorem cell6_arrivals :
    iter 109 82853650 = 1 ∧ iter 123 745682849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82853650 ↔ P 745682849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 82853650 = iter 122 745682849 := by
  decide +kernel
/-- Cell 7 at j = 1123: u = 35 + 1123*256 = 287523, B = 165613330, arrivals 213/91. -/
theorem cell7_arrivals :
    iter 213 165613330 = 1 ∧ iter 91 1490519969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165613330 ↔ P 1490519969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 212, value 2. -/
theorem cell7_meet : iter 212 165613330 = iter 212 1490519969 := by
  decide +kernel
/-- Cell 8 at j = 1123: u = 419 + 1123*512 = 575395, B = 331427602, arrivals 103/206. -/
theorem cell8_arrivals :
    iter 103 331427602 = 1 ∧ iter 206 2982848417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331427602 ↔ P 2982848417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 331427602 ≠ iter k 2982848417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1123: u = 675 + 1123*1024 = 1150627, B = 662761234, arrivals 104/158. -/
theorem cell9_arrivals :
    iter 104 662761234 = 1 ∧ iter 158 5964851105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662761234 ↔ P 5964851105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 662761234 = iter 157 5964851105 := by
  decide +kernel
/-- Cell 10 at j = 1123: u = 163 + 1123*2048 = 2300067, B = 1324838674, arrivals 143/132. -/
theorem cell10_arrivals :
    iter 143 1324838674 = 1 ∧ iter 132 11923548065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1324838674 ↔ P 11923548065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1324838674 ≠ iter k 11923548065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1123: u = 1187 + 1123*4096 = 4600995, B = 2650173202, arrivals 228/190. -/
theorem cell11_arrivals :
    iter 228 2650173202 = 1 ∧ iter 190 23851558817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2650173202 ↔ P 23851558817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 2650173202 = iter 227 23851558817 := by
  decide +kernel
/-- Cell 12 at j = 1123: u = 7331 + 1123*8192 = 9206947, B = 5303201554, arrivals 153/129. -/
theorem cell12_arrivals :
    iter 153 5303201554 = 1 ∧ iter 129 47728813985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5303201554 ↔ P 47728813985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 5303201554 = iter 152 47728813985 := by
  decide +kernel
/-- Cell 13 at j = 1123: u = 3235 + 1123*16384 = 18402467, B = 10599821074, arrivals 130/257. -/
theorem cell13_arrivals :
    iter 130 10599821074 = 1 ∧ iter 257 95398389665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10599821074 ↔ P 95398389665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10599821074 ≠ iter k 95398389665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1123: u = 11427 + 1123*32768 = 36809891, B = 21202497298, arrivals 147/136. -/
theorem cell14_arrivals :
    iter 147 21202497298 = 1 ∧ iter 136 190822475681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21202497298 ↔ P 190822475681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21202497298 ≠ iter k 190822475681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1123: u = 27811 + 1123*131072 = 147221667, B = 84799680274, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 84799680274 = 1 ∧ iter 138 763197122465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84799680274 ↔ P 763197122465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 251826050. -/
theorem cell16_meet : iter 29 84799680274 = iter 29 763197122465 := by
  decide +kernel
/-- Cell 17 at j = 1123: u = 224419 + 1123*262144 = 294612131, B = 169696587538, arrivals 112/134. -/
theorem cell17_arrivals :
    iter 112 169696587538 = 1 ∧ iter 134 1527269287841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169696587538 ↔ P 1527269287841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 169696587538 = iter 133 1527269287841 := by
  decide +kernel
/-- Cell 18 at j = 1123: u = 93347 + 1123*524288 = 588868771, B = 339188412178, arrivals 113/251. -/
theorem cell18_arrivals :
    iter 113 339188412178 = 1 ∧ iter 251 3052695709601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339188412178 ↔ P 3052695709601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 339188412178 = iter 250 3052695709601 := by
  decide +kernel
/-- Cell 28 at j = 1123: u = 409824419 + 1123*452984832 = 509111790755, B = 293248391474962, arrivals 140/140. -/
theorem cell28_arrivals :
    iter 140 293248391474962 = 1 ∧ iter 140 2639235523274657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293248391474962 ↔ P 2639235523274657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 12260119925. -/
theorem cell28_meet : iter 51 293248391474962 = iter 51 2639235523274657 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1123: [3, 4, 8, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10355986 ≠ iter k 93203873 ∧
    iter k 20710162 ≠ iter k 186391457 ∧
    iter k 331427602 ≠ iter k 2982848417 ∧
    iter k 1324838674 ≠ iter k 11923548065 ∧
    iter k 10599821074 ≠ iter k 95398389665 ∧
    iter k 21202497298 ≠ iter k 190822475681 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1123
