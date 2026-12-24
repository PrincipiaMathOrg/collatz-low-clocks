set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1990.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1990, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1990 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1990.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1990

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










/-- Cell 0 at j = 1990: u = 0 + 1990*2 = 3980, B = 2292562, arrivals 145/80. -/
theorem cell0_arrivals :
    iter 145 2292562 = 1 ∧ iter 80 20633057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2292562 ↔ P 20633057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2292562 ≠ iter k 20633057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1990: u = 1 + 1990*4 = 7961, B = 4585618, arrivals 146/127. -/
theorem cell1_arrivals :
    iter 146 4585618 = 1 ∧ iter 127 41270561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4585618 ↔ P 41270561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4585618 ≠ iter k 41270561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1990: u = 7 + 1990*8 = 15927, B = 9174034, arrivals 128/82. -/
theorem cell2_arrivals :
    iter 128 9174034 = 1 ∧ iter 82 82566305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9174034 ↔ P 82566305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 9174034 = iter 127 82566305 := by
  decide +kernel
/-- Cell 3 at j = 1990: u = 11 + 1990*16 = 31851, B = 18346258, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 18346258 = 1 ∧ iter 129 165116321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18346258 ↔ P 165116321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1654895. -/
theorem cell3_meet : iter 32 18346258 = iter 32 165116321 := by
  decide +kernel
/-- Cell 4 at j = 1990: u = 19 + 1990*32 = 63699, B = 36690706, arrivals 95/92. -/
theorem cell4_arrivals :
    iter 95 36690706 = 1 ∧ iter 92 330216353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36690706 ↔ P 330216353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36690706 ≠ iter k 330216353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1990: u = 3 + 1990*64 = 127363, B = 73361170, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 73361170 = 1 ∧ iter 150 660250529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73361170 ↔ P 660250529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 25850. -/
theorem cell5_meet : iter 40 73361170 = iter 40 660250529 := by
  decide +kernel
/-- Cell 6 at j = 1990: u = 99 + 1990*128 = 254819, B = 146775826, arrivals 132/151. -/
theorem cell6_arrivals :
    iter 132 146775826 = 1 ∧ iter 151 1320982433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146775826 ↔ P 1320982433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146775826 ≠ iter k 1320982433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1990: u = 35 + 1990*256 = 509475, B = 293457682, arrivals 133/152. -/
theorem cell7_arrivals :
    iter 133 293457682 = 1 ∧ iter 152 2641119137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293457682 ↔ P 2641119137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 293457682 ≠ iter k 2641119137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1990: u = 419 + 1990*512 = 1019299, B = 587116306, arrivals 229/134. -/
theorem cell8_arrivals :
    iter 229 587116306 = 1 ∧ iter 134 5284046753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587116306 ↔ P 5284046753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 587116306 ≠ iter k 5284046753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1990: u = 675 + 1990*1024 = 2038435, B = 1174138642, arrivals 135/154. -/
theorem cell9_arrivals :
    iter 135 1174138642 = 1 ∧ iter 154 10567247777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174138642 ↔ P 10567247777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1174138642 ≠ iter k 10567247777 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1990: u = 163 + 1990*2048 = 4075683, B = 2347593490, arrivals 155/239. -/
theorem cell10_arrivals :
    iter 155 2347593490 = 1 ∧ iter 239 21128341409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2347593490 ↔ P 21128341409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 238, value 2. -/
theorem cell10_meet : iter 238 2347593490 = iter 238 21128341409 := by
  decide +kernel
/-- Cell 11 at j = 1990: u = 1187 + 1990*4096 = 8152227, B = 4695682834, arrivals 156/202. -/
theorem cell11_arrivals :
    iter 156 4695682834 = 1 ∧ iter 202 42261145505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4695682834 ↔ P 42261145505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4695682834 = iter 201 42261145505 := by
  decide +kernel
/-- Cell 12 at j = 1990: u = 7331 + 1990*8192 = 16309411, B = 9394220818, arrivals 138/165. -/
theorem cell12_arrivals :
    iter 138 9394220818 = 1 ∧ iter 165 84547987361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9394220818 ↔ P 84547987361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9394220818 ≠ iter k 84547987361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1990: u = 3235 + 1990*16384 = 32607395, B = 18781859602, arrivals 139/196. -/
theorem cell13_arrivals :
    iter 139 18781859602 = 1 ∧ iter 196 169036736417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18781859602 ↔ P 169036736417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18781859602 ≠ iter k 169036736417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1990: u = 11427 + 1990*32768 = 65219747, B = 37566574354, arrivals 197/224. -/
theorem cell14_arrivals :
    iter 197 37566574354 = 1 ∧ iter 224 338099169185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37566574354 ↔ P 338099169185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37566574354 ≠ iter k 338099169185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1990: u = 27811 + 1990*131072 = 260861091, B = 150255988498, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 150255988498 = 1 ∧ iter 142 1352303896481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150255988498 ↔ P 1352303896481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 317662391. -/
theorem cell16_meet : iter 39 150255988498 = iter 39 1352303896481 := by
  decide +kernel
/-- Cell 17 at j = 1990: u = 224419 + 1990*262144 = 521890979, B = 300609203986, arrivals 143/143. -/
theorem cell17_arrivals :
    iter 143 300609203986 = 1 ∧ iter 143 2705482835873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300609203986 ↔ P 2705482835873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 103, value 7094. -/
theorem cell17_meet : iter 103 300609203986 = iter 103 2705482835873 := by
  decide +kernel
/-- Cell 18 at j = 1990: u = 93347 + 1990*524288 = 1043426467, B = 601013645074, arrivals 285/201. -/
theorem cell18_arrivals :
    iter 285 601013645074 = 1 ∧ iter 201 5409122805665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601013645074 ↔ P 5409122805665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 284, value 2. -/
theorem cell18_meet : iter 284 601013645074 = iter 284 5409122805665 := by
  decide +kernel
/-- Cell 28 at j = 1990: u = 409824419 + 1990*452984832 = 901849640099, B = 519465392697106, arrivals 263/176. -/
theorem cell28_arrivals :
    iter 263 519465392697106 = 1 ∧ iter 176 4675188534273953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519465392697106 ↔ P 4675188534273953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 519465392697106 ≠ iter k 4675188534273953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1990: [0, 1, 4, 6, 7, 8, 9, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2292562 ≠ iter k 20633057 ∧
    iter k 4585618 ≠ iter k 41270561 ∧
    iter k 36690706 ≠ iter k 330216353 ∧
    iter k 146775826 ≠ iter k 1320982433 ∧
    iter k 293457682 ≠ iter k 2641119137 ∧
    iter k 587116306 ≠ iter k 5284046753 ∧
    iter k 1174138642 ≠ iter k 10567247777 ∧
    iter k 9394220818 ≠ iter k 84547987361 ∧
    iter k 18781859602 ≠ iter k 169036736417 ∧
    iter k 37566574354 ≠ iter k 338099169185 ∧
    iter k 519465392697106 ≠ iter k 4675188534273953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1990
