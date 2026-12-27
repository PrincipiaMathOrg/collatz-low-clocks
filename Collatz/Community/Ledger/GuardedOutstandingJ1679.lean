set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1679.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1679, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1679 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1679.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1679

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










/-- Cell 0 at j = 1679: u = 0 + 1679*2 = 3358, B = 1934290, arrivals 140/124. -/
theorem cell0_arrivals :
    iter 140 1934290 = 1 ∧ iter 124 17408609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1934290 ↔ P 17408609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1934290 = iter 139 17408609 := by
  decide +kernel
/-- Cell 1 at j = 1679: u = 1 + 1679*4 = 6717, B = 3869074, arrivals 141/141. -/
theorem cell1_arrivals :
    iter 141 3869074 = 1 ∧ iter 141 34821665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3869074 ↔ P 34821665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 20. -/
theorem cell1_meet : iter 135 3869074 = iter 135 34821665 := by
  decide +kernel
/-- Cell 2 at j = 1679: u = 7 + 1679*8 = 13439, B = 7740946, arrivals 142/85. -/
theorem cell2_arrivals :
    iter 142 7740946 = 1 ∧ iter 85 69668513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7740946 ↔ P 69668513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7740946 ≠ iter k 69668513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1679: u = 11 + 1679*16 = 26875, B = 15480082, arrivals 124/127. -/
theorem cell3_arrivals :
    iter 124 15480082 = 1 ∧ iter 127 139320737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15480082 ↔ P 139320737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15480082 ≠ iter k 139320737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1679: u = 19 + 1679*32 = 53747, B = 30958354, arrivals 125/90. -/
theorem cell4_arrivals :
    iter 125 30958354 = 1 ∧ iter 90 278625185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30958354 ↔ P 278625185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30958354 ≠ iter k 278625185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1679: u = 3 + 1679*64 = 107459, B = 61896466, arrivals 126/107. -/
theorem cell5_arrivals :
    iter 126 61896466 = 1 ∧ iter 107 557068193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61896466 ↔ P 557068193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61896466 ≠ iter k 557068193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1679: u = 99 + 1679*128 = 215011, B = 123846418, arrivals 81/146. -/
theorem cell6_arrivals :
    iter 81 123846418 = 1 ∧ iter 146 1114617761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123846418 ↔ P 1114617761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 123846418 ≠ iter k 1114617761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1679: u = 35 + 1679*256 = 429859, B = 247598866, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 247598866 = 1 ∧ iter 128 2228389793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247598866 ↔ P 2228389793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 55772651. -/
theorem cell7_meet : iter 18 247598866 = iter 18 2228389793 := by
  decide +kernel
/-- Cell 8 at j = 1679: u = 419 + 1679*512 = 860067, B = 495398674, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 495398674 = 1 ∧ iter 167 4458588065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495398674 ↔ P 4458588065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 39721448. -/
theorem cell8_meet : iter 29 495398674 = iter 29 4458588065 := by
  decide +kernel
/-- Cell 9 at j = 1679: u = 675 + 1679*1024 = 1719971, B = 990703378, arrivals 92/130. -/
theorem cell9_arrivals :
    iter 92 990703378 = 1 ∧ iter 130 8916330401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990703378 ↔ P 8916330401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 990703378 = iter 129 8916330401 := by
  decide +kernel
/-- Cell 10 at j = 1679: u = 163 + 1679*2048 = 3438755, B = 1980722962, arrivals 96/272. -/
theorem cell10_arrivals :
    iter 96 1980722962 = 1 ∧ iter 272 17826506657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1980722962 ↔ P 17826506657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 271, value 2. -/
theorem cell10_meet : iter 271 1980722962 = iter 271 17826506657 := by
  decide +kernel
/-- Cell 11 at j = 1679: u = 1187 + 1679*4096 = 6878371, B = 3961941778, arrivals 197/132. -/
theorem cell11_arrivals :
    iter 197 3961941778 = 1 ∧ iter 132 35657476001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3961941778 ↔ P 35657476001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3961941778 ≠ iter k 35657476001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1679: u = 7331 + 1679*8192 = 13761699, B = 7926738706, arrivals 171/160. -/
theorem cell12_arrivals :
    iter 171 7926738706 = 1 ∧ iter 160 71340648353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7926738706 ↔ P 71340648353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7926738706 ≠ iter k 71340648353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1679: u = 3235 + 1679*16384 = 27511971, B = 15846895378, arrivals 88/199. -/
theorem cell13_arrivals :
    iter 88 15846895378 = 1 ∧ iter 199 142622058401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15846895378 ↔ P 142622058401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15846895378 ≠ iter k 142622058401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1679: u = 11427 + 1679*32768 = 55028899, B = 31696645906, arrivals 127/200. -/
theorem cell14_arrivals :
    iter 127 31696645906 = 1 ∧ iter 200 285269813153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31696645906 ↔ P 285269813153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31696645906 ≠ iter k 285269813153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1679: u = 27811 + 1679*131072 = 220097699, B = 126776274706, arrivals 148/194. -/
theorem cell16_arrivals :
    iter 148 126776274706 = 1 ∧ iter 194 1140986472353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126776274706 ↔ P 1140986472353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 126776274706 = iter 193 1140986472353 := by
  decide +kernel
/-- Cell 17 at j = 1679: u = 224419 + 1679*262144 = 440364195, B = 253649776402, arrivals 103/165. -/
theorem cell17_arrivals :
    iter 103 253649776402 = 1 ∧ iter 165 2282847987617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253649776402 ↔ P 2282847987617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 253649776402 = iter 164 2282847987617 := by
  decide +kernel
/-- Cell 18 at j = 1679: u = 93347 + 1679*524288 = 880372899, B = 507094789906, arrivals 204/196. -/
theorem cell18_arrivals :
    iter 204 507094789906 = 1 ∧ iter 196 4563853109153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507094789906 ↔ P 4563853109153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 507094789906 = iter 203 4563853109153 := by
  decide +kernel
/-- Cell 28 at j = 1679: u = 409824419 + 1679*452984832 = 760971357347, B = 438319501831954, arrivals 247/171. -/
theorem cell28_arrivals :
    iter 247 438319501831954 = 1 ∧ iter 171 3944875516487585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438319501831954 ↔ P 3944875516487585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 438319501831954 = iter 246 3944875516487585 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1679: [2, 3, 4, 5, 6, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7740946 ≠ iter k 69668513 ∧
    iter k 15480082 ≠ iter k 139320737 ∧
    iter k 30958354 ≠ iter k 278625185 ∧
    iter k 61896466 ≠ iter k 557068193 ∧
    iter k 123846418 ≠ iter k 1114617761 ∧
    iter k 3961941778 ≠ iter k 35657476001 ∧
    iter k 7926738706 ≠ iter k 71340648353 ∧
    iter k 15846895378 ≠ iter k 142622058401 ∧
    iter k 31696645906 ≠ iter k 285269813153 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1679
