set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 308.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 308, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 308 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 308.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ308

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










/-- Cell 0 at j = 308: u = 0 + 308*2 = 616, B = 354898, arrivals 90/128. -/
theorem cell0_arrivals :
    iter 90 354898 = 1 ∧ iter 128 3194081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354898 ↔ P 3194081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 354898 = iter 127 3194081 := by
  decide +kernel
/-- Cell 1 at j = 308: u = 1 + 308*4 = 1233, B = 710290, arrivals 67/45. -/
theorem cell1_arrivals :
    iter 67 710290 = 1 ∧ iter 45 6392609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710290 ↔ P 6392609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 2. -/
theorem cell1_meet : iter 66 710290 = iter 66 6392609 := by
  decide +kernel
/-- Cell 2 at j = 308: u = 7 + 308*8 = 2471, B = 1423378, arrivals 68/100. -/
theorem cell2_arrivals :
    iter 68 1423378 = 1 ∧ iter 100 12810401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1423378 ↔ P 12810401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 1423378 = iter 99 12810401 := by
  decide +kernel
/-- Cell 3 at j = 308: u = 11 + 308*16 = 4939, B = 2844946, arrivals 85/120. -/
theorem cell3_arrivals :
    iter 85 2844946 = 1 ∧ iter 120 25604513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2844946 ↔ P 25604513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2844946 ≠ iter k 25604513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 308: u = 19 + 308*32 = 9875, B = 5688082, arrivals 70/48. -/
theorem cell4_arrivals :
    iter 70 5688082 = 1 ∧ iter 48 51192737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5688082 ↔ P 51192737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 2. -/
theorem cell4_meet : iter 69 5688082 = iter 69 51192737 := by
  decide +kernel
/-- Cell 5 at j = 308: u = 3 + 308*64 = 19715, B = 11355922, arrivals 155/95. -/
theorem cell5_arrivals :
    iter 155 11355922 = 1 ∧ iter 95 102203297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11355922 ↔ P 102203297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 11355922 = iter 154 102203297 := by
  decide +kernel
/-- Cell 6 at j = 308: u = 99 + 308*128 = 39523, B = 22765330, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 22765330 = 1 ∧ iter 134 204887969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22765330 ↔ P 204887969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 38549. -/
theorem cell6_meet : iter 52 22765330 = iter 52 204887969 := by
  decide +kernel
/-- Cell 7 at j = 308: u = 35 + 308*256 = 78883, B = 45436690, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 45436690 = 1 ∧ iter 73 408930209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45436690 ↔ P 408930209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4548800. -/
theorem cell7_meet : iter 16 45436690 = iter 16 408930209 := by
  decide +kernel
/-- Cell 8 at j = 308: u = 419 + 308*512 = 158115, B = 91074322, arrivals 144/79. -/
theorem cell8_arrivals :
    iter 144 91074322 = 1 ∧ iter 79 819668897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91074322 ↔ P 819668897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 91074322 ≠ iter k 819668897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 308: u = 675 + 308*1024 = 316067, B = 182054674, arrivals 91/159. -/
theorem cell9_arrivals :
    iter 91 182054674 = 1 ∧ iter 159 1638492065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182054674 ↔ P 1638492065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 182054674 = iter 158 1638492065 := by
  decide +kernel
/-- Cell 10 at j = 308: u = 163 + 308*2048 = 630947, B = 363425554, arrivals 165/184. -/
theorem cell10_arrivals :
    iter 165 363425554 = 1 ∧ iter 184 3270829985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363425554 ↔ P 3270829985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 363425554 ≠ iter k 3270829985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 308: u = 1187 + 308*4096 = 1262755, B = 727346962, arrivals 93/93. -/
theorem cell11_arrivals :
    iter 93 727346962 = 1 ∧ iter 93 6546122657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727346962 ↔ P 6546122657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 7679900. -/
theorem cell11_meet : iter 24 727346962 = iter 24 6546122657 := by
  decide +kernel
/-- Cell 12 at j = 308: u = 7331 + 308*8192 = 2530467, B = 1457549074, arrivals 148/148. -/
theorem cell12_arrivals :
    iter 148 1457549074 = 1 ∧ iter 148 13117941665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1457549074 ↔ P 13117941665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 11. -/
theorem cell12_meet : iter 138 1457549074 = iter 138 13117941665 := by
  decide +kernel
/-- Cell 13 at j = 308: u = 3235 + 308*16384 = 5049507, B = 2908516114, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 2908516114 = 1 ∧ iter 187 26176645025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2908516114 ↔ P 26176645025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 10376462. -/
theorem cell13_meet : iter 43 2908516114 = iter 43 26176645025 := by
  decide +kernel
/-- Cell 14 at j = 308: u = 11427 + 308*32768 = 10103971, B = 5819887378, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 5819887378 = 1 ∧ iter 188 52378986401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5819887378 ↔ P 52378986401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 246638. -/
theorem cell14_meet : iter 70 5819887378 = iter 70 52378986401 := by
  decide +kernel
/-- Cell 16 at j = 308: u = 27811 + 308*131072 = 40397987, B = 23269240594, arrivals 190/106. -/
theorem cell16_arrivals :
    iter 190 23269240594 = 1 ∧ iter 106 209423165345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23269240594 ↔ P 209423165345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 23269240594 = iter 189 209423165345 := by
  decide +kernel
/-- Cell 17 at j = 308: u = 224419 + 308*262144 = 80964771, B = 46635708178, arrivals 191/191. -/
theorem cell17_arrivals :
    iter 191 46635708178 = 1 ∧ iter 191 419721373601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46635708178 ↔ P 419721373601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 94, value 62606. -/
theorem cell17_meet : iter 94 46635708178 = iter 94 419721373601 := by
  decide +kernel
/-- Cell 18 at j = 308: u = 93347 + 308*524288 = 161574051, B = 93066653458, arrivals 192/100. -/
theorem cell18_arrivals :
    iter 192 93066653458 = 1 ∧ iter 100 837599881121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93066653458 ↔ P 837599881121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 93066653458 = iter 191 837599881121 := by
  decide +kernel
/-- Cell 28 at j = 308: u = 409824419 + 308*452984832 = 139929152675, B = 80599191940882, arrivals 262/243. -/
theorem cell28_arrivals :
    iter 262 80599191940882 = 1 ∧ iter 243 725392727467937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80599191940882 ↔ P 725392727467937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 80599191940882 ≠ iter k 725392727467937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 308: [3, 8, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2844946 ≠ iter k 25604513 ∧
    iter k 91074322 ≠ iter k 819668897 ∧
    iter k 363425554 ≠ iter k 3270829985 ∧
    iter k 80599191940882 ≠ iter k 725392727467937 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ308
