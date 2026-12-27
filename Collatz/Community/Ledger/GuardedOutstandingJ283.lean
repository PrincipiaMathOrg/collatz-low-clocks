set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 283.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 283, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 283 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 283.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ283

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










/-- Cell 0 at j = 283: u = 0 + 283*2 = 566, B = 326098, arrivals 63/101. -/
theorem cell0_arrivals :
    iter 63 326098 = 1 ∧ iter 101 2934881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326098 ↔ P 2934881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 326098 = iter 100 2934881 := by
  decide +kernel
/-- Cell 1 at j = 283: u = 1 + 283*4 = 1133, B = 652690, arrivals 64/140. -/
theorem cell1_arrivals :
    iter 64 652690 = 1 ∧ iter 140 5874209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652690 ↔ P 5874209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 652690 = iter 139 5874209 := by
  decide +kernel
/-- Cell 2 at j = 283: u = 7 + 283*8 = 2271, B = 1308178, arrivals 57/68. -/
theorem cell2_arrivals :
    iter 57 1308178 = 1 ∧ iter 68 11773601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1308178 ↔ P 11773601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1308178 ≠ iter k 11773601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 283: u = 11 + 283*16 = 4539, B = 2614546, arrivals 123/69. -/
theorem cell3_arrivals :
    iter 123 2614546 = 1 ∧ iter 69 23530913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2614546 ↔ P 23530913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 2614546 = iter 122 23530913 := by
  decide +kernel
/-- Cell 4 at j = 283: u = 19 + 283*32 = 9075, B = 5227282, arrivals 86/105. -/
theorem cell4_arrivals :
    iter 86 5227282 = 1 ∧ iter 105 47045537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5227282 ↔ P 47045537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5227282 ≠ iter k 47045537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 283: u = 3 + 283*64 = 18115, B = 10434322, arrivals 106/117. -/
theorem cell5_arrivals :
    iter 106 10434322 = 1 ∧ iter 117 93908897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10434322 ↔ P 93908897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10434322 ≠ iter k 93908897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 283: u = 99 + 283*128 = 36323, B = 20922130, arrivals 107/134. -/
theorem cell6_arrivals :
    iter 107 20922130 = 1 ∧ iter 134 188299169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20922130 ↔ P 188299169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20922130 ≠ iter k 188299169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 283: u = 35 + 283*256 = 72483, B = 41750290, arrivals 165/230. -/
theorem cell7_arrivals :
    iter 165 41750290 = 1 ∧ iter 230 375752609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41750290 ↔ P 375752609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 41750290 ≠ iter k 375752609 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 283: u = 419 + 283*512 = 145315, B = 83701522, arrivals 63/109. -/
theorem cell8_arrivals :
    iter 63 83701522 = 1 ∧ iter 109 753313697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83701522 ↔ P 753313697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 2. -/
theorem cell8_meet : iter 108 83701522 = iter 108 753313697 := by
  decide +kernel
/-- Cell 9 at j = 283: u = 675 + 283*1024 = 290467, B = 167309074, arrivals 91/110. -/
theorem cell9_arrivals :
    iter 91 167309074 = 1 ∧ iter 110 1505781665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167309074 ↔ P 1505781665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 167309074 ≠ iter k 1505781665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 283: u = 163 + 283*2048 = 579747, B = 333934354, arrivals 111/168. -/
theorem cell10_arrivals :
    iter 111 333934354 = 1 ∧ iter 168 3005409185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333934354 ↔ P 3005409185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 333934354 ≠ iter k 3005409185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 283: u = 1187 + 283*4096 = 1160355, B = 668364562, arrivals 150/139. -/
theorem cell11_arrivals :
    iter 150 668364562 = 1 ∧ iter 139 6015281057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668364562 ↔ P 6015281057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 668364562 ≠ iter k 6015281057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 283: u = 7331 + 283*8192 = 2325667, B = 1339584274, arrivals 140/143. -/
theorem cell12_arrivals :
    iter 140 1339584274 = 1 ∧ iter 143 12056258465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1339584274 ↔ P 12056258465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1339584274 ≠ iter k 12056258465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 283: u = 3235 + 283*16384 = 4639907, B = 2672586514, arrivals 236/144. -/
theorem cell13_arrivals :
    iter 236 2672586514 = 1 ∧ iter 144 24053278625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2672586514 ↔ P 24053278625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 2672586514 = iter 235 24053278625 := by
  decide +kernel
/-- Cell 14 at j = 283: u = 11427 + 283*32768 = 9284771, B = 5348028178, arrivals 218/172. -/
theorem cell14_arrivals :
    iter 218 5348028178 = 1 ∧ iter 172 48132253601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5348028178 ↔ P 48132253601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 5348028178 = iter 217 48132253601 := by
  decide +kernel
/-- Cell 16 at j = 283: u = 27811 + 283*131072 = 37121187, B = 21381803794, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 21381803794 = 1 ∧ iter 117 192436234145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21381803794 ↔ P 192436234145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 42331097. -/
theorem cell16_meet : iter 28 21381803794 = iter 28 192436234145 := by
  decide +kernel
/-- Cell 17 at j = 283: u = 224419 + 283*262144 = 74411171, B = 42860834578, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 42860834578 = 1 ∧ iter 118 385747511201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42860834578 ↔ P 385747511201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 119. -/
theorem cell17_meet : iter 95 42860834578 = iter 95 385747511201 := by
  decide +kernel
/-- Cell 18 at j = 283: u = 93347 + 283*524288 = 148466851, B = 85516906258, arrivals 241/241. -/
theorem cell18_arrivals :
    iter 241 85516906258 = 1 ∧ iter 241 769652156321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85516906258 ↔ P 769652156321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 178967. -/
theorem cell18_meet : iter 68 85516906258 = iter 68 769652156321 := by
  decide +kernel
/-- Cell 28 at j = 283: u = 409824419 + 283*452984832 = 128604531875, B = 74076210360082, arrivals 265/151. -/
theorem cell28_arrivals :
    iter 265 74076210360082 = 1 ∧ iter 151 666685893240737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74076210360082 ↔ P 666685893240737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 74076210360082 = iter 264 666685893240737 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 283: [2, 4, 5, 6, 7, 9, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1308178 ≠ iter k 11773601 ∧
    iter k 5227282 ≠ iter k 47045537 ∧
    iter k 10434322 ≠ iter k 93908897 ∧
    iter k 20922130 ≠ iter k 188299169 ∧
    iter k 41750290 ≠ iter k 375752609 ∧
    iter k 167309074 ≠ iter k 1505781665 ∧
    iter k 333934354 ≠ iter k 3005409185 ∧
    iter k 668364562 ≠ iter k 6015281057 ∧
    iter k 1339584274 ≠ iter k 12056258465 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ283
