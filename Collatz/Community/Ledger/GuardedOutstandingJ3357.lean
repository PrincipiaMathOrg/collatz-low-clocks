set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3357.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3357, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3357 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3357.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3357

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










/-- Cell 0 at j = 3357: u = 0 + 3357*2 = 6714, B = 3867346, arrivals 84/179. -/
theorem cell0_arrivals :
    iter 84 3867346 = 1 ∧ iter 179 34806113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3867346 ↔ P 34806113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3867346 ≠ iter k 34806113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3357: u = 1 + 3357*4 = 13429, B = 7735186, arrivals 77/88. -/
theorem cell1_arrivals :
    iter 77 7735186 = 1 ∧ iter 88 69616673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7735186 ↔ P 69616673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7735186 ≠ iter k 69616673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3357: u = 7 + 3357*8 = 26863, B = 15473170, arrivals 89/124. -/
theorem cell2_arrivals :
    iter 89 15473170 = 1 ∧ iter 124 139258529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15473170 ↔ P 139258529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15473170 ≠ iter k 139258529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3357: u = 11 + 3357*16 = 53723, B = 30944530, arrivals 79/182. -/
theorem cell3_arrivals :
    iter 79 30944530 = 1 ∧ iter 182 278500769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30944530 ↔ P 278500769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30944530 ≠ iter k 278500769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3357: u = 19 + 3357*32 = 107443, B = 61887250, arrivals 91/126. -/
theorem cell4_arrivals :
    iter 91 61887250 = 1 ∧ iter 126 556985249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61887250 ↔ P 556985249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61887250 ≠ iter k 556985249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3357: u = 3 + 3357*64 = 214851, B = 123754258, arrivals 127/157. -/
theorem cell5_arrivals :
    iter 127 123754258 = 1 ∧ iter 157 1113788321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123754258 ↔ P 1113788321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 123754258 = iter 156 1113788321 := by
  decide +kernel
/-- Cell 6 at j = 3357: u = 99 + 3357*128 = 429795, B = 247562002, arrivals 204/128. -/
theorem cell6_arrivals :
    iter 204 247562002 = 1 ∧ iter 128 2228058017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247562002 ↔ P 2228058017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 247562002 = iter 203 2228058017 := by
  decide +kernel
/-- Cell 7 at j = 3357: u = 35 + 3357*256 = 859427, B = 495030034, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 495030034 = 1 ∧ iter 148 4455270305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495030034 ↔ P 4455270305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 1240373. -/
theorem cell7_meet : iter 34 495030034 = iter 34 4455270305 := by
  decide +kernel
/-- Cell 8 at j = 3357: u = 419 + 3357*512 = 1719203, B = 990261010, arrivals 130/111. -/
theorem cell8_arrivals :
    iter 130 990261010 = 1 ∧ iter 111 8912349089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990261010 ↔ P 8912349089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 990261010 ≠ iter k 8912349089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3357: u = 675 + 3357*1024 = 3438243, B = 1980428050, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 1980428050 = 1 ∧ iter 131 17823852449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1980428050 ↔ P 17823852449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 707339. -/
theorem cell9_meet : iter 59 1980428050 = iter 59 17823852449 := by
  decide +kernel
/-- Cell 10 at j = 3357: u = 163 + 3357*2048 = 6875299, B = 3960172306, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 3960172306 = 1 ∧ iter 113 35641550753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3960172306 ↔ P 35641550753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 65, value 66302. -/
theorem cell10_meet : iter 65 3960172306 = iter 65 35641550753 := by
  decide +kernel
/-- Cell 11 at j = 3357: u = 1187 + 3357*4096 = 13751459, B = 7920840466, arrivals 190/144. -/
theorem cell11_arrivals :
    iter 190 7920840466 = 1 ∧ iter 144 71287564193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7920840466 ↔ P 71287564193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7920840466 = iter 189 71287564193 := by
  decide +kernel
/-- Cell 12 at j = 3357: u = 7331 + 3357*8192 = 27507875, B = 15844536082, arrivals 145/137. -/
theorem cell12_arrivals :
    iter 145 15844536082 = 1 ∧ iter 137 142600824737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15844536082 ↔ P 142600824737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 15844536082 = iter 144 142600824737 := by
  decide +kernel
/-- Cell 13 at j = 3357: u = 3235 + 3357*16384 = 55004323, B = 31682490130, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 31682490130 = 1 ∧ iter 162 285142411169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31682490130 ↔ P 285142411169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 59538899. -/
theorem cell13_meet : iter 36 31682490130 = iter 36 285142411169 := by
  decide +kernel
/-- Cell 14 at j = 3357: u = 11427 + 3357*32768 = 110013603, B = 63367835410, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 63367835410 = 1 ∧ iter 139 570310518689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63367835410 ↔ P 570310518689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 452143883. -/
theorem cell14_meet : iter 42 63367835410 = iter 42 570310518689 := by
  decide +kernel
/-- Cell 16 at j = 3357: u = 27811 + 3357*131072 = 440036515, B = 253461032722, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 253461032722 = 1 ∧ iter 157 2281149294497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253461032722 ↔ P 2281149294497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 37677125. -/
theorem cell16_meet : iter 46 253461032722 = iter 46 2281149294497 := by
  decide +kernel
/-- Cell 17 at j = 3357: u = 224419 + 3357*262144 = 880241827, B = 507019292434, arrivals 101/139. -/
theorem cell17_arrivals :
    iter 101 507019292434 = 1 ∧ iter 139 4563173631905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507019292434 ↔ P 4563173631905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 507019292434 = iter 138 4563173631905 := by
  decide +kernel
/-- Cell 18 at j = 3357: u = 93347 + 3357*524288 = 1760128163, B = 1013833821970, arrivals 151/308. -/
theorem cell18_arrivals :
    iter 151 1013833821970 = 1 ∧ iter 308 9124504397729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013833821970 ↔ P 9124504397729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1013833821970 ≠ iter k 9124504397729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3357: u = 409824419 + 3357*452984832 = 1521079905443, B = 876142025535250, arrivals 145/313. -/
theorem cell28_arrivals :
    iter 145 876142025535250 = 1 ∧ iter 313 7885278229817249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876142025535250 ↔ P 7885278229817249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 312, value 2. -/
theorem cell28_meet : iter 312 876142025535250 = iter 312 7885278229817249 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3357: [0, 1, 2, 3, 4, 8, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3867346 ≠ iter k 34806113 ∧
    iter k 7735186 ≠ iter k 69616673 ∧
    iter k 15473170 ≠ iter k 139258529 ∧
    iter k 30944530 ≠ iter k 278500769 ∧
    iter k 61887250 ≠ iter k 556985249 ∧
    iter k 990261010 ≠ iter k 8912349089 ∧
    iter k 1013833821970 ≠ iter k 9124504397729 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3357
