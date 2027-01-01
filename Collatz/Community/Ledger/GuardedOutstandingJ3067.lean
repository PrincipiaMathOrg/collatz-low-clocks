set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3067.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3067, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3067 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3067.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3067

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










/-- Cell 0 at j = 3067: u = 0 + 3067*2 = 6134, B = 3533266, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 3533266 = 1 ∧ iter 68 31799393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3533266 ↔ P 31799393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 23609. -/
theorem cell0_meet : iter 31 3533266 = iter 31 31799393 := by
  decide +kernel
/-- Cell 1 at j = 3067: u = 1 + 3067*4 = 12269, B = 7067026, arrivals 88/145. -/
theorem cell1_arrivals :
    iter 88 7067026 = 1 ∧ iter 145 63603233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7067026 ↔ P 63603233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7067026 ≠ iter k 63603233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3067: u = 7 + 3067*8 = 24543, B = 14136850, arrivals 146/127. -/
theorem cell2_arrivals :
    iter 146 14136850 = 1 ∧ iter 127 127231649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14136850 ↔ P 127231649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14136850 ≠ iter k 127231649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3067: u = 11 + 3067*16 = 49083, B = 28271890, arrivals 139/128. -/
theorem cell3_arrivals :
    iter 139 28271890 = 1 ∧ iter 128 254447009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28271890 ↔ P 254447009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28271890 ≠ iter k 254447009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3067: u = 19 + 3067*32 = 98163, B = 56541970, arrivals 148/94. -/
theorem cell4_arrivals :
    iter 148 56541970 = 1 ∧ iter 94 508877729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56541970 ↔ P 508877729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56541970 = iter 147 508877729 := by
  decide +kernel
/-- Cell 5 at j = 3067: u = 3 + 3067*64 = 196291, B = 113063698, arrivals 92/157. -/
theorem cell5_arrivals :
    iter 92 113063698 = 1 ∧ iter 157 1017573281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113063698 ↔ P 1017573281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113063698 ≠ iter k 1017573281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3067: u = 99 + 3067*128 = 392675, B = 226180882, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 226180882 = 1 ∧ iter 158 2035627937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226180882 ↔ P 2035627937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 51643271. -/
theorem cell6_meet : iter 37 226180882 = iter 37 2035627937 := by
  decide +kernel
/-- Cell 7 at j = 3067: u = 35 + 3067*256 = 785187, B = 452267794, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 452267794 = 1 ∧ iter 197 4070410145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452267794 ↔ P 4070410145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 343828658. -/
theorem cell7_meet : iter 21 452267794 = iter 21 4070410145 := by
  decide +kernel
/-- Cell 8 at j = 3067: u = 419 + 3067*512 = 1570723, B = 904736530, arrivals 122/133. -/
theorem cell8_arrivals :
    iter 122 904736530 = 1 ∧ iter 133 8142628769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904736530 ↔ P 8142628769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 904736530 ≠ iter k 8142628769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3067: u = 675 + 3067*1024 = 3141283, B = 1809379090, arrivals 153/172. -/
theorem cell9_arrivals :
    iter 153 1809379090 = 1 ∧ iter 172 16284411809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1809379090 ↔ P 16284411809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1809379090 ≠ iter k 16284411809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3067: u = 163 + 3067*2048 = 6281379, B = 3618074386, arrivals 78/200. -/
theorem cell10_arrivals :
    iter 78 3618074386 = 1 ∧ iter 200 32562669473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3618074386 ↔ P 32562669473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3618074386 = iter 199 32562669473 := by
  decide +kernel
/-- Cell 11 at j = 3067: u = 1187 + 3067*4096 = 12563619, B = 7236644626, arrivals 182/201. -/
theorem cell11_arrivals :
    iter 182 7236644626 = 1 ∧ iter 201 65129801633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7236644626 ↔ P 65129801633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7236644626 ≠ iter k 65129801633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3067: u = 7331 + 3067*8192 = 25132195, B = 14476144402, arrivals 126/324. -/
theorem cell12_arrivals :
    iter 126 14476144402 = 1 ∧ iter 324 130285299617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14476144402 ↔ P 130285299617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 323, value 2. -/
theorem cell12_meet : iter 323 14476144402 = iter 323 130285299617 := by
  decide +kernel
/-- Cell 13 at j = 3067: u = 3235 + 3067*16384 = 50252963, B = 28945706770, arrivals 371/371. -/
theorem cell13_arrivals :
    iter 371 28945706770 = 1 ∧ iter 371 260511360929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28945706770 ↔ P 260511360929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 279135983. -/
theorem cell13_meet : iter 59 28945706770 = iter 59 260511360929 := by
  decide +kernel
/-- Cell 14 at j = 3067: u = 11427 + 3067*32768 = 100510883, B = 57894268690, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 57894268690 = 1 ∧ iter 166 521048418209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57894268690 ↔ P 521048418209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 1035056. -/
theorem cell14_meet : iter 76 57894268690 = iter 76 521048418209 := by
  decide +kernel
/-- Cell 16 at j = 3067: u = 27811 + 3067*131072 = 402025635, B = 231566765842, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 231566765842 = 1 ∧ iter 179 2084100892577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231566765842 ↔ P 2084100892577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 458449400. -/
theorem cell16_meet : iter 28 231566765842 = iter 28 2084100892577 := by
  decide +kernel
/-- Cell 17 at j = 3067: u = 224419 + 3067*262144 = 804220067, B = 463230758674, arrivals 188/169. -/
theorem cell17_arrivals :
    iter 188 463230758674 = 1 ∧ iter 169 4169076828065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463230758674 ↔ P 4169076828065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 463230758674 ≠ iter k 4169076828065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3067: u = 93347 + 3067*524288 = 1608084643, B = 926256754450, arrivals 105/208. -/
theorem cell18_arrivals :
    iter 105 926256754450 = 1 ∧ iter 208 8336310790049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926256754450 ↔ P 8336310790049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 926256754450 ≠ iter k 8336310790049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3067: u = 409824419 + 3067*452984832 = 1389714304163, B = 800475439197970, arrivals 148/159. -/
theorem cell28_arrivals :
    iter 148 800475439197970 = 1 ∧ iter 159 7204278952781729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800475439197970 ↔ P 7204278952781729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 800475439197970 ≠ iter k 7204278952781729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3067: [1, 2, 3, 5, 8, 9, 11, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7067026 ≠ iter k 63603233 ∧
    iter k 14136850 ≠ iter k 127231649 ∧
    iter k 28271890 ≠ iter k 254447009 ∧
    iter k 113063698 ≠ iter k 1017573281 ∧
    iter k 904736530 ≠ iter k 8142628769 ∧
    iter k 1809379090 ≠ iter k 16284411809 ∧
    iter k 7236644626 ≠ iter k 65129801633 ∧
    iter k 463230758674 ≠ iter k 4169076828065 ∧
    iter k 926256754450 ≠ iter k 8336310790049 ∧
    iter k 800475439197970 ≠ iter k 7204278952781729 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3067
