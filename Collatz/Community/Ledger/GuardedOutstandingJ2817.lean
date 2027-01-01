set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2817.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2817, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2817 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2817.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2817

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










/-- Cell 0 at j = 2817: u = 0 + 2817*2 = 5634, B = 3245266, arrivals 63/266. -/
theorem cell0_arrivals :
    iter 63 3245266 = 1 ∧ iter 266 29207393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3245266 ↔ P 29207393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3245266 ≠ iter k 29207393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2817: u = 1 + 2817*4 = 11269, B = 6491026, arrivals 137/80. -/
theorem cell1_arrivals :
    iter 137 6491026 = 1 ∧ iter 80 58419233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6491026 ↔ P 58419233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6491026 ≠ iter k 58419233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2817: u = 7 + 2817*8 = 22543, B = 12984850, arrivals 100/119. -/
theorem cell2_arrivals :
    iter 100 12984850 = 1 ∧ iter 119 116863649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12984850 ↔ P 116863649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12984850 ≠ iter k 116863649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2817: u = 11 + 2817*16 = 45083, B = 25967890, arrivals 112/166. -/
theorem cell3_arrivals :
    iter 112 25967890 = 1 ∧ iter 166 233711009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25967890 ↔ P 233711009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 25967890 = iter 165 233711009 := by
  decide +kernel
/-- Cell 4 at j = 2817: u = 19 + 2817*32 = 90163, B = 51933970, arrivals 159/140. -/
theorem cell4_arrivals :
    iter 159 51933970 = 1 ∧ iter 140 467405729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51933970 ↔ P 467405729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51933970 ≠ iter k 467405729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2817: u = 3 + 2817*64 = 180291, B = 103847698, arrivals 152/168. -/
theorem cell5_arrivals :
    iter 152 103847698 = 1 ∧ iter 168 934629281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103847698 ↔ P 934629281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 103847698 = iter 167 934629281 := by
  decide +kernel
/-- Cell 6 at j = 2817: u = 99 + 2817*128 = 360675, B = 207748882, arrivals 142/161. -/
theorem cell6_arrivals :
    iter 142 207748882 = 1 ∧ iter 161 1869739937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207748882 ↔ P 1869739937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 207748882 ≠ iter k 1869739937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2817: u = 35 + 2817*256 = 721187, B = 415403794, arrivals 70/70. -/
theorem cell7_arrivals :
    iter 70 415403794 = 1 ∧ iter 70 3738634145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415403794 ↔ P 3738634145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 62380928. -/
theorem cell7_meet : iter 17 415403794 = iter 17 3738634145 := by
  decide +kernel
/-- Cell 8 at j = 2817: u = 419 + 2817*512 = 1442723, B = 831008530, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 831008530 = 1 ∧ iter 125 7479076769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831008530 ↔ P 7479076769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 236909873. -/
theorem cell8_meet : iter 24 831008530 = iter 24 7479076769 := by
  decide +kernel
/-- Cell 9 at j = 2817: u = 675 + 2817*1024 = 2885283, B = 1661923090, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1661923090 = 1 ∧ iter 126 14957307809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1661923090 ↔ P 14957307809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 157930985. -/
theorem cell9_meet : iter 24 1661923090 = iter 24 14957307809 := by
  decide +kernel
/-- Cell 10 at j = 2817: u = 163 + 2817*2048 = 5769379, B = 3323162386, arrivals 127/157. -/
theorem cell10_arrivals :
    iter 127 3323162386 = 1 ∧ iter 157 29908461473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3323162386 ↔ P 29908461473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 3323162386 = iter 156 29908461473 := by
  decide +kernel
/-- Cell 11 at j = 2817: u = 1187 + 2817*4096 = 11539619, B = 6646820626, arrivals 158/166. -/
theorem cell11_arrivals :
    iter 158 6646820626 = 1 ∧ iter 166 59821385633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6646820626 ↔ P 59821385633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 6646820626 = iter 165 59821385633 := by
  decide +kernel
/-- Cell 12 at j = 2817: u = 7331 + 2817*8192 = 23084195, B = 13296496402, arrivals 129/194. -/
theorem cell12_arrivals :
    iter 129 13296496402 = 1 ∧ iter 194 119668467617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13296496402 ↔ P 119668467617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13296496402 ≠ iter k 119668467617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2817: u = 3235 + 2817*16384 = 46156963, B = 26586410770, arrivals 195/168. -/
theorem cell13_arrivals :
    iter 195 26586410770 = 1 ∧ iter 168 239277696929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26586410770 ↔ P 239277696929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26586410770 ≠ iter k 239277696929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2817: u = 11427 + 2817*32768 = 92318883, B = 53175676690, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 53175676690 = 1 ∧ iter 131 478581090209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53175676690 ↔ P 478581090209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 1756577. -/
theorem cell14_meet : iter 45 53175676690 = iter 45 478581090209 := by
  decide +kernel
/-- Cell 16 at j = 2817: u = 27811 + 2817*131072 = 369257635, B = 212692397842, arrivals 236/236. -/
theorem cell16_arrivals :
    iter 236 212692397842 = 1 ∧ iter 236 1914231580577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212692397842 ↔ P 1914231580577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 94850534. -/
theorem cell16_meet : iter 46 212692397842 = iter 46 1914231580577 := by
  decide +kernel
/-- Cell 17 at j = 2817: u = 224419 + 2817*262144 = 738684067, B = 425482022674, arrivals 237/237. -/
theorem cell17_arrivals :
    iter 237 425482022674 = 1 ∧ iter 237 3829338204065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425482022674 ↔ P 3829338204065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 136, value 110036. -/
theorem cell17_meet : iter 136 425482022674 = iter 136 3829338204065 := by
  decide +kernel
/-- Cell 18 at j = 2817: u = 93347 + 2817*524288 = 1477012643, B = 850759282450, arrivals 284/200. -/
theorem cell18_arrivals :
    iter 284 850759282450 = 1 ∧ iter 200 7656833542049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850759282450 ↔ P 7656833542049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 283, value 2. -/
theorem cell18_meet : iter 283 850759282450 = iter 283 7656833542049 := by
  decide +kernel
/-- Cell 28 at j = 2817: u = 409824419 + 2817*452984832 = 1276468096163, B = 735245623389970, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 735245623389970 = 1 ∧ iter 186 6617210610509729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735245623389970 ↔ P 6617210610509729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 130, value 7634. -/
theorem cell28_meet : iter 130 735245623389970 = iter 130 6617210610509729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2817: [0, 1, 2, 4, 6, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3245266 ≠ iter k 29207393 ∧
    iter k 6491026 ≠ iter k 58419233 ∧
    iter k 12984850 ≠ iter k 116863649 ∧
    iter k 51933970 ≠ iter k 467405729 ∧
    iter k 207748882 ≠ iter k 1869739937 ∧
    iter k 13296496402 ≠ iter k 119668467617 ∧
    iter k 26586410770 ≠ iter k 239277696929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2817
