set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 644.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 644, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 644 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 644.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ644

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










/-- Cell 0 at j = 644: u = 0 + 644*2 = 1288, B = 741970, arrivals 64/110. -/
theorem cell0_arrivals :
    iter 64 741970 = 1 ∧ iter 110 6677729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741970 ↔ P 6677729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 741970 = iter 109 6677729 := by
  decide +kernel
/-- Cell 1 at j = 644: u = 1 + 644*4 = 2577, B = 1484434, arrivals 81/65. -/
theorem cell1_arrivals :
    iter 81 1484434 = 1 ∧ iter 65 13359905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1484434 ↔ P 13359905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 2. -/
theorem cell1_meet : iter 80 1484434 = iter 80 13359905 := by
  decide +kernel
/-- Cell 2 at j = 644: u = 7 + 644*8 = 5159, B = 2971666, arrivals 128/120. -/
theorem cell2_arrivals :
    iter 128 2971666 = 1 ∧ iter 120 26744993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2971666 ↔ P 26744993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 2971666 = iter 127 26744993 := by
  decide +kernel
/-- Cell 3 at j = 644: u = 11 + 644*16 = 10315, B = 5941522, arrivals 186/102. -/
theorem cell3_arrivals :
    iter 186 5941522 = 1 ∧ iter 102 53473697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5941522 ↔ P 53473697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 5941522 = iter 185 53473697 := by
  decide +kernel
/-- Cell 4 at j = 644: u = 19 + 644*32 = 20627, B = 11881234, arrivals 65/122. -/
theorem cell4_arrivals :
    iter 65 11881234 = 1 ∧ iter 122 106931105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11881234 ↔ P 106931105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11881234 ≠ iter k 106931105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 644: u = 3 + 644*64 = 41219, B = 23742226, arrivals 115/85. -/
theorem cell5_arrivals :
    iter 115 23742226 = 1 ∧ iter 85 213680033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23742226 ↔ P 213680033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 114, value 2. -/
theorem cell5_meet : iter 114 23742226 = iter 114 213680033 := by
  decide +kernel
/-- Cell 6 at j = 644: u = 99 + 644*128 = 82531, B = 47537938, arrivals 132/70. -/
theorem cell6_arrivals :
    iter 132 47537938 = 1 ∧ iter 70 427841441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47537938 ↔ P 427841441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 47537938 = iter 131 427841441 := by
  decide +kernel
/-- Cell 7 at j = 644: u = 35 + 644*256 = 164899, B = 94981906, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 94981906 = 1 ∧ iter 71 854837153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94981906 ↔ P 854837153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9508916. -/
theorem cell7_meet : iter 16 94981906 = iter 16 854837153 := by
  decide +kernel
/-- Cell 8 at j = 644: u = 419 + 644*512 = 330147, B = 190164754, arrivals 88/210. -/
theorem cell8_arrivals :
    iter 88 190164754 = 1 ∧ iter 210 1711482785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190164754 ↔ P 1711482785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 209, value 2. -/
theorem cell8_meet : iter 209 190164754 = iter 209 1711482785 := by
  decide +kernel
/-- Cell 9 at j = 644: u = 675 + 644*1024 = 660131, B = 380235538, arrivals 200/200. -/
theorem cell9_arrivals :
    iter 200 380235538 = 1 ∧ iter 200 3422119841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380235538 ↔ P 3422119841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 2575295. -/
theorem cell9_meet : iter 50 380235538 = iter 50 3422119841 := by
  decide +kernel
/-- Cell 10 at j = 644: u = 163 + 644*2048 = 1319075, B = 759787282, arrivals 74/193. -/
theorem cell10_arrivals :
    iter 74 759787282 = 1 ∧ iter 193 6838085537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759787282 ↔ P 6838085537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 759787282 ≠ iter k 6838085537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 644: u = 1187 + 644*4096 = 2639011, B = 1520070418, arrivals 205/105. -/
theorem cell11_arrivals :
    iter 205 1520070418 = 1 ∧ iter 105 13680633761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1520070418 ↔ P 13680633761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 204, value 2. -/
theorem cell11_meet : iter 204 1520070418 = iter 204 13680633761 := by
  decide +kernel
/-- Cell 12 at j = 644: u = 7331 + 644*8192 = 5282979, B = 3042995986, arrivals 111/111. -/
theorem cell12_arrivals :
    iter 111 3042995986 = 1 ∧ iter 111 27386963873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3042995986 ↔ P 27386963873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 4304. -/
theorem cell12_meet : iter 86 3042995986 = iter 86 27386963873 := by
  decide +kernel
/-- Cell 13 at j = 644: u = 3235 + 644*16384 = 10554531, B = 6079409938, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 6079409938 = 1 ∧ iter 177 54714689441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6079409938 ↔ P 54714689441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 51410927. -/
theorem cell13_meet : iter 37 6079409938 = iter 37 54714689441 := by
  decide +kernel
/-- Cell 14 at j = 644: u = 11427 + 644*32768 = 21114019, B = 12161675026, arrivals 108/108. -/
theorem cell14_arrivals :
    iter 108 12161675026 = 1 ∧ iter 108 109455075233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12161675026 ↔ P 109455075233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 77134499. -/
theorem cell14_meet : iter 39 12161675026 = iter 39 109455075233 := by
  decide +kernel
/-- Cell 16 at j = 644: u = 27811 + 644*131072 = 84438179, B = 48636391186, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 48636391186 = 1 ∧ iter 226 437727520673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48636391186 ↔ P 437727520673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 2964680858. -/
theorem cell16_meet : iter 50 48636391186 = iter 50 437727520673 := by
  decide +kernel
/-- Cell 17 at j = 644: u = 224419 + 644*262144 = 169045155, B = 97370009362, arrivals 154/135. -/
theorem cell17_arrivals :
    iter 154 97370009362 = 1 ∧ iter 135 876330084257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97370009362 ↔ P 876330084257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 97370009362 ≠ iter k 876330084257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 644: u = 93347 + 644*524288 = 337734819, B = 194535255826, arrivals 136/128. -/
theorem cell18_arrivals :
    iter 136 194535255826 = 1 ∧ iter 128 1750817302433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194535255826 ↔ P 1750817302433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 194535255826 = iter 135 1750817302433 := by
  decide +kernel
/-- Cell 28 at j = 644: u = 409824419 + 644*452984832 = 292132056227, B = 168268064386834, arrivals 217/328. -/
theorem cell28_arrivals :
    iter 217 168268064386834 = 1 ∧ iter 328 1514412579481505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168268064386834 ↔ P 1514412579481505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 168268064386834 ≠ iter k 1514412579481505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 644: [4, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11881234 ≠ iter k 106931105 ∧
    iter k 759787282 ≠ iter k 6838085537 ∧
    iter k 97370009362 ≠ iter k 876330084257 ∧
    iter k 168268064386834 ≠ iter k 1514412579481505 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ644
