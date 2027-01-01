set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3253.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3253, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3253 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3253.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3253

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










/-- Cell 0 at j = 3253: u = 0 + 3253*2 = 6506, B = 3747538, arrivals 106/76. -/
theorem cell0_arrivals :
    iter 106 3747538 = 1 ∧ iter 76 33727841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3747538 ↔ P 33727841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3747538 = iter 105 33727841 := by
  decide +kernel
/-- Cell 1 at j = 3253: u = 1 + 3253*4 = 13013, B = 7495570, arrivals 77/207. -/
theorem cell1_arrivals :
    iter 77 7495570 = 1 ∧ iter 207 67460129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7495570 ↔ P 67460129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 206, value 2. -/
theorem cell1_meet : iter 206 7495570 = iter 206 67460129 := by
  decide +kernel
/-- Cell 2 at j = 3253: u = 7 + 3253*8 = 26031, B = 14993938, arrivals 124/181. -/
theorem cell2_arrivals :
    iter 124 14993938 = 1 ∧ iter 181 134945441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14993938 ↔ P 134945441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14993938 ≠ iter k 134945441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3253: u = 11 + 3253*16 = 52059, B = 29986066, arrivals 125/117. -/
theorem cell3_arrivals :
    iter 125 29986066 = 1 ∧ iter 117 269874593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29986066 ↔ P 269874593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 29986066 = iter 124 269874593 := by
  decide +kernel
/-- Cell 4 at j = 3253: u = 19 + 3253*32 = 104115, B = 59970322, arrivals 83/210. -/
theorem cell4_arrivals :
    iter 83 59970322 = 1 ∧ iter 210 539732897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59970322 ↔ P 539732897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59970322 ≠ iter k 539732897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3253: u = 3 + 3253*64 = 208195, B = 119920402, arrivals 165/157. -/
theorem cell5_arrivals :
    iter 165 119920402 = 1 ∧ iter 157 1079283617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119920402 ↔ P 1079283617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 119920402 = iter 164 1079283617 := by
  decide +kernel
/-- Cell 6 at j = 3253: u = 99 + 3253*128 = 416483, B = 239894290, arrivals 212/128. -/
theorem cell6_arrivals :
    iter 212 239894290 = 1 ∧ iter 128 2159048609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239894290 ↔ P 2159048609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 239894290 = iter 211 2159048609 := by
  decide +kernel
/-- Cell 7 at j = 3253: u = 35 + 3253*256 = 832803, B = 479694610, arrivals 151/113. -/
theorem cell7_arrivals :
    iter 151 479694610 = 1 ∧ iter 113 4317251489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479694610 ↔ P 4317251489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 479694610 = iter 150 4317251489 := by
  decide +kernel
/-- Cell 8 at j = 3253: u = 419 + 3253*512 = 1665955, B = 959590162, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 959590162 = 1 ∧ iter 87 8636311457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959590162 ↔ P 8636311457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 136783424. -/
theorem cell8_meet : iter 25 959590162 = iter 25 8636311457 := by
  decide +kernel
/-- Cell 9 at j = 3253: u = 675 + 3253*1024 = 3331747, B = 1919086354, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1919086354 = 1 ∧ iter 115 17271777185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1919086354 ↔ P 17271777185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 60789656. -/
theorem cell9_meet : iter 24 1919086354 = iter 24 17271777185 := by
  decide +kernel
/-- Cell 10 at j = 3253: u = 163 + 3253*2048 = 6662307, B = 3837488914, arrivals 100/116. -/
theorem cell10_arrivals :
    iter 100 3837488914 = 1 ∧ iter 116 34537400225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3837488914 ↔ P 34537400225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 3837488914 = iter 115 34537400225 := by
  decide +kernel
/-- Cell 11 at j = 3253: u = 1187 + 3253*4096 = 13325475, B = 7675473682, arrivals 163/185. -/
theorem cell11_arrivals :
    iter 163 7675473682 = 1 ∧ iter 185 69079263137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7675473682 ↔ P 69079263137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 7675473682 = iter 184 69079263137 := by
  decide +kernel
/-- Cell 12 at j = 3253: u = 7331 + 3253*8192 = 26655907, B = 15353802514, arrivals 126/218. -/
theorem cell12_arrivals :
    iter 126 15353802514 = 1 ∧ iter 218 138184222625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15353802514 ↔ P 138184222625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 15353802514 = iter 217 138184222625 := by
  decide +kernel
/-- Cell 13 at j = 3253: u = 3235 + 3253*16384 = 53300387, B = 30701022994, arrivals 157/219. -/
theorem cell13_arrivals :
    iter 157 30701022994 = 1 ∧ iter 219 276309206945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30701022994 ↔ P 276309206945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 30701022994 = iter 218 276309206945 := by
  decide +kernel
/-- Cell 14 at j = 3253: u = 11427 + 3253*32768 = 106605731, B = 61404901138, arrivals 220/158. -/
theorem cell14_arrivals :
    iter 220 61404901138 = 1 ∧ iter 158 552644110241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61404901138 ↔ P 552644110241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 61404901138 = iter 219 552644110241 := by
  decide +kernel
/-- Cell 16 at j = 3253: u = 27811 + 3253*131072 = 426405027, B = 245609295634, arrivals 317/222. -/
theorem cell16_arrivals :
    iter 317 245609295634 = 1 ∧ iter 222 2210483660705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245609295634 ↔ P 2210483660705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 245609295634 ≠ iter k 2210483660705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3253: u = 224419 + 3253*262144 = 852978851, B = 491315818258, arrivals 161/223. -/
theorem cell17_arrivals :
    iter 161 491315818258 = 1 ∧ iter 223 4421842364321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491315818258 ↔ P 4421842364321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 491315818258 = iter 222 4421842364321 := by
  decide +kernel
/-- Cell 18 at j = 3253: u = 93347 + 3253*524288 = 1705602211, B = 982426873618, arrivals 124/162. -/
theorem cell18_arrivals :
    iter 124 982426873618 = 1 ∧ iter 162 8841841862561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982426873618 ↔ P 8841841862561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 982426873618 = iter 161 8841841862561 := by
  decide +kernel
/-- Cell 28 at j = 3253: u = 409824419 + 3253*452984832 = 1473969482915, B = 849006422159122, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 849006422159122 = 1 ∧ iter 183 7641057799432097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849006422159122 ↔ P 7641057799432097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 66478501289. -/
theorem cell28_meet : iter 39 849006422159122 = iter 39 7641057799432097 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3253: [2, 4, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14993938 ≠ iter k 134945441 ∧
    iter k 59970322 ≠ iter k 539732897 ∧
    iter k 245609295634 ≠ iter k 2210483660705 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3253
