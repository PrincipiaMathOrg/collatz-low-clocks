set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1488.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1488, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1488 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1488.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1488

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










/-- Cell 0 at j = 1488: u = 0 + 1488*2 = 2976, B = 1714258, arrivals 124/143. -/
theorem cell0_arrivals :
    iter 124 1714258 = 1 ∧ iter 143 15428321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1714258 ↔ P 15428321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1714258 ≠ iter k 15428321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1488: u = 1 + 1488*4 = 5953, B = 3429010, arrivals 60/144. -/
theorem cell1_arrivals :
    iter 60 3429010 = 1 ∧ iter 144 30861089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3429010 ↔ P 30861089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 3429010 = iter 143 30861089 := by
  decide +kernel
/-- Cell 2 at j = 1488: u = 7 + 1488*8 = 11911, B = 6860818, arrivals 91/110. -/
theorem cell2_arrivals :
    iter 91 6860818 = 1 ∧ iter 110 61747361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6860818 ↔ P 61747361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6860818 ≠ iter k 61747361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1488: u = 11 + 1488*16 = 23819, B = 13719826, arrivals 154/154. -/
theorem cell3_arrivals :
    iter 154 13719826 = 1 ∧ iter 154 123478433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13719826 ↔ P 123478433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 8831. -/
theorem cell3_meet : iter 74 13719826 = iter 74 123478433 := by
  decide +kernel
/-- Cell 4 at j = 1488: u = 19 + 1488*32 = 47635, B = 27437842, arrivals 120/166. -/
theorem cell4_arrivals :
    iter 120 27437842 = 1 ∧ iter 166 246940577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27437842 ↔ P 246940577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 165, value 2. -/
theorem cell4_meet : iter 165 27437842 = iter 165 246940577 := by
  decide +kernel
/-- Cell 5 at j = 1488: u = 3 + 1488*64 = 95235, B = 54855442, arrivals 91/148. -/
theorem cell5_arrivals :
    iter 91 54855442 = 1 ∧ iter 148 493698977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54855442 ↔ P 493698977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54855442 ≠ iter k 493698977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1488: u = 99 + 1488*128 = 190563, B = 109764370, arrivals 60/176. -/
theorem cell6_arrivals :
    iter 60 109764370 = 1 ∧ iter 176 987879329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109764370 ↔ P 987879329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 109764370 = iter 175 987879329 := by
  decide +kernel
/-- Cell 7 at j = 1488: u = 35 + 1488*256 = 380963, B = 219434770, arrivals 234/234. -/
theorem cell7_arrivals :
    iter 234 219434770 = 1 ∧ iter 234 1974912929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219434770 ↔ P 1974912929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21968255. -/
theorem cell7_meet : iter 16 219434770 = iter 16 1974912929 := by
  decide +kernel
/-- Cell 8 at j = 1488: u = 419 + 1488*512 = 762275, B = 439070482, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 439070482 = 1 ∧ iter 151 3951634337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439070482 ↔ P 3951634337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 32967470. -/
theorem cell8_meet : iter 18 439070482 = iter 18 3951634337 := by
  decide +kernel
/-- Cell 9 at j = 1488: u = 675 + 1488*1024 = 1524387, B = 878046994, arrivals 152/117. -/
theorem cell9_arrivals :
    iter 152 878046994 = 1 ∧ iter 117 7902422945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878046994 ↔ P 7902422945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 878046994 ≠ iter k 7902422945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1488: u = 163 + 1488*2048 = 3047587, B = 1755410194, arrivals 96/161. -/
theorem cell10_arrivals :
    iter 96 1755410194 = 1 ∧ iter 161 15798691745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1755410194 ↔ P 15798691745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1755410194 ≠ iter k 15798691745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1488: u = 1187 + 1488*4096 = 6096035, B = 3511316242, arrivals 154/162. -/
theorem cell11_arrivals :
    iter 154 3511316242 = 1 ∧ iter 162 31601846177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3511316242 ↔ P 31601846177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 3511316242 = iter 161 31601846177 := by
  decide +kernel
/-- Cell 12 at j = 1488: u = 7331 + 1488*8192 = 12197027, B = 7025487634, arrivals 163/163. -/
theorem cell12_arrivals :
    iter 163 7025487634 = 1 ∧ iter 163 63229388705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7025487634 ↔ P 63229388705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 100, value 35810. -/
theorem cell12_meet : iter 100 7025487634 = iter 100 63229388705 := by
  decide +kernel
/-- Cell 13 at j = 1488: u = 3235 + 1488*16384 = 24382627, B = 14044393234, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 14044393234 = 1 ∧ iter 183 126399539105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14044393234 ↔ P 126399539105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 4844. -/
theorem cell13_meet : iter 134 14044393234 = iter 134 126399539105 := by
  decide +kernel
/-- Cell 14 at j = 1488: u = 11427 + 1488*32768 = 48770211, B = 28091641618, arrivals 119/119. -/
theorem cell14_arrivals :
    iter 119 28091641618 = 1 ∧ iter 119 252824774561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28091641618 ↔ P 252824774561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 16703354. -/
theorem cell14_meet : iter 44 28091641618 = iter 44 252824774561 := by
  decide +kernel
/-- Cell 16 at j = 1488: u = 27811 + 1488*131072 = 195062947, B = 112356257554, arrivals 140/243. -/
theorem cell16_arrivals :
    iter 140 112356257554 = 1 ∧ iter 243 1011206317985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112356257554 ↔ P 1011206317985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 112356257554 ≠ iter k 1011206317985 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1488: u = 224419 + 1488*262144 = 390294691, B = 224809742098, arrivals 244/168. -/
theorem cell17_arrivals :
    iter 244 224809742098 = 1 ∧ iter 168 2023287678881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224809742098 ↔ P 2023287678881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 224809742098 = iter 243 2023287678881 := by
  decide +kernel
/-- Cell 18 at j = 1488: u = 93347 + 1488*524288 = 780233891, B = 449414721298, arrivals 169/169. -/
theorem cell18_arrivals :
    iter 169 449414721298 = 1 ∧ iter 169 4044732491681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449414721298 ↔ P 4044732491681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 1190342. -/
theorem cell18_meet : iter 74 449414721298 = iter 74 4044732491681 := by
  decide +kernel
/-- Cell 28 at j = 1488: u = 409824419 + 1488*452984832 = 674451254435, B = 388483922554642, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 388483922554642 = 1 ∧ iter 250 3496355302991777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388483922554642 ↔ P 3496355302991777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 146175517262. -/
theorem cell28_meet : iter 51 388483922554642 = iter 51 3496355302991777 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1488: [0, 2, 5, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1714258 ≠ iter k 15428321 ∧
    iter k 6860818 ≠ iter k 61747361 ∧
    iter k 54855442 ≠ iter k 493698977 ∧
    iter k 878046994 ≠ iter k 7902422945 ∧
    iter k 1755410194 ≠ iter k 15798691745 ∧
    iter k 112356257554 ≠ iter k 1011206317985 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1488
