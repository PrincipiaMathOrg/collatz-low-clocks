set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1996.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1996, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1996 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1996.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1996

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










/-- Cell 0 at j = 1996: u = 0 + 1996*2 = 3992, B = 2299474, arrivals 80/121. -/
theorem cell0_arrivals :
    iter 80 2299474 = 1 ∧ iter 121 20695265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2299474 ↔ P 20695265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2299474 ≠ iter k 20695265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1996: u = 1 + 1996*4 = 7985, B = 4599442, arrivals 146/146. -/
theorem cell1_arrivals :
    iter 146 4599442 = 1 ∧ iter 146 41394977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4599442 ↔ P 41394977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 25931. -/
theorem cell1_meet : iter 36 4599442 = iter 36 41394977 := by
  decide +kernel
/-- Cell 2 at j = 1996: u = 7 + 1996*8 = 15975, B = 9201682, arrivals 63/90. -/
theorem cell2_arrivals :
    iter 63 9201682 = 1 ∧ iter 90 82815137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9201682 ↔ P 82815137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9201682 ≠ iter k 82815137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1996: u = 11 + 1996*16 = 31947, B = 18401554, arrivals 91/148. -/
theorem cell3_arrivals :
    iter 91 18401554 = 1 ∧ iter 148 165613985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18401554 ↔ P 165613985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18401554 ≠ iter k 165613985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1996: u = 19 + 1996*32 = 63891, B = 36801298, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 36801298 = 1 ∧ iter 103 331211681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36801298 ↔ P 331211681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 3497195. -/
theorem cell4_meet : iter 24 36801298 = iter 24 331211681 := by
  decide +kernel
/-- Cell 5 at j = 1996: u = 3 + 1996*64 = 127747, B = 73582354, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 73582354 = 1 ∧ iter 150 662241185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73582354 ↔ P 662241185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 122915. -/
theorem cell5_meet : iter 33 73582354 = iter 33 662241185 := by
  decide +kernel
/-- Cell 6 at j = 1996: u = 99 + 1996*128 = 255587, B = 147218194, arrivals 132/113. -/
theorem cell6_arrivals :
    iter 132 147218194 = 1 ∧ iter 113 1324963745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147218194 ↔ P 1324963745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 147218194 ≠ iter k 1324963745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1996: u = 35 + 1996*256 = 511011, B = 294342418, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 294342418 = 1 ∧ iter 144 2649081761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294342418 ↔ P 2649081761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29467478. -/
theorem cell7_meet : iter 16 294342418 = iter 16 2649081761 := by
  decide +kernel
/-- Cell 8 at j = 1996: u = 419 + 1996*512 = 1022371, B = 588885778, arrivals 199/77. -/
theorem cell8_arrivals :
    iter 199 588885778 = 1 ∧ iter 77 5299972001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588885778 ↔ P 5299972001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 198, value 2. -/
theorem cell8_meet : iter 198 588885778 = iter 198 5299972001 := by
  decide +kernel
/-- Cell 9 at j = 1996: u = 675 + 1996*1024 = 2044579, B = 1177677586, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1177677586 = 1 ∧ iter 135 10599098273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177677586 ↔ P 10599098273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 20983799. -/
theorem cell9_meet : iter 28 1177677586 = iter 28 10599098273 := by
  decide +kernel
/-- Cell 10 at j = 1996: u = 163 + 1996*2048 = 4087971, B = 2354671378, arrivals 90/163. -/
theorem cell10_arrivals :
    iter 90 2354671378 = 1 ∧ iter 163 21192042401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2354671378 ↔ P 21192042401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2354671378 ≠ iter k 21192042401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1996: u = 1187 + 1996*4096 = 8176803, B = 4709838610, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4709838610 = 1 ∧ iter 156 42388547489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4709838610 ↔ P 42388547489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 7867469. -/
theorem cell11_meet : iter 33 4709838610 = iter 33 42388547489 := by
  decide +kernel
/-- Cell 12 at j = 1996: u = 7331 + 1996*8192 = 16358563, B = 9422532370, arrivals 119/203. -/
theorem cell12_arrivals :
    iter 119 9422532370 = 1 ∧ iter 203 84802791329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9422532370 ↔ P 84802791329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 9422532370 = iter 202 84802791329 := by
  decide +kernel
/-- Cell 13 at j = 1996: u = 3235 + 1996*16384 = 32705699, B = 18838482706, arrivals 112/196. -/
theorem cell13_arrivals :
    iter 112 18838482706 = 1 ∧ iter 196 169546344353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18838482706 ↔ P 169546344353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 18838482706 = iter 195 169546344353 := by
  decide +kernel
/-- Cell 14 at j = 1996: u = 11427 + 1996*32768 = 65416355, B = 37679820562, arrivals 205/121. -/
theorem cell14_arrivals :
    iter 205 37679820562 = 1 ∧ iter 121 339118385057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37679820562 ↔ P 339118385057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 37679820562 = iter 204 339118385057 := by
  decide +kernel
/-- Cell 16 at j = 1996: u = 27811 + 1996*131072 = 261647523, B = 150708973330, arrivals 153/169. -/
theorem cell16_arrivals :
    iter 153 150708973330 = 1 ∧ iter 169 1356380759969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150708973330 ↔ P 1356380759969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 150708973330 = iter 168 1356380759969 := by
  decide +kernel
/-- Cell 17 at j = 1996: u = 224419 + 1996*262144 = 523463843, B = 301515173650, arrivals 124/227. -/
theorem cell17_arrivals :
    iter 124 301515173650 = 1 ∧ iter 227 2713636562849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301515173650 ↔ P 2713636562849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 301515173650 ≠ iter k 2713636562849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1996: u = 93347 + 1996*524288 = 1046572195, B = 602825584402, arrivals 266/266. -/
theorem cell18_arrivals :
    iter 266 602825584402 = 1 ∧ iter 266 5425430259617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602825584402 ↔ P 5425430259617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 2419479740. -/
theorem cell18_meet : iter 46 602825584402 = iter 46 5425430259617 := by
  decide +kernel
/-- Cell 28 at j = 1996: u = 409824419 + 1996*452984832 = 904567549091, B = 521030908276498, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 521030908276498 = 1 ∧ iter 206 4689278174488481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521030908276498 ↔ P 4689278174488481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 109, value 15560390. -/
theorem cell28_meet : iter 109 521030908276498 = iter 109 4689278174488481 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1996: [0, 2, 3, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2299474 ≠ iter k 20695265 ∧
    iter k 9201682 ≠ iter k 82815137 ∧
    iter k 18401554 ≠ iter k 165613985 ∧
    iter k 147218194 ≠ iter k 1324963745 ∧
    iter k 2354671378 ≠ iter k 21192042401 ∧
    iter k 301515173650 ≠ iter k 2713636562849 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1996
