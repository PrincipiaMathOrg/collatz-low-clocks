set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1043.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1043, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1043 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1043.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1043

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










/-- Cell 0 at j = 1043: u = 0 + 1043*2 = 2086, B = 1201618, arrivals 68/144. -/
theorem cell0_arrivals :
    iter 68 1201618 = 1 ∧ iter 144 10814561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201618 ↔ P 10814561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 1201618 = iter 143 10814561 := by
  decide +kernel
/-- Cell 1 at j = 1043: u = 1 + 1043*4 = 4173, B = 2403730, arrivals 80/118. -/
theorem cell1_arrivals :
    iter 80 2403730 = 1 ∧ iter 118 21633569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2403730 ↔ P 21633569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 2403730 = iter 117 21633569 := by
  decide +kernel
/-- Cell 2 at j = 1043: u = 7 + 1043*8 = 8351, B = 4810258, arrivals 54/135. -/
theorem cell2_arrivals :
    iter 54 4810258 = 1 ∧ iter 135 43292321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4810258 ↔ P 43292321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4810258 ≠ iter k 43292321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1043: u = 11 + 1043*16 = 16699, B = 9618706, arrivals 182/155. -/
theorem cell3_arrivals :
    iter 182 9618706 = 1 ∧ iter 155 86568353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9618706 ↔ P 86568353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9618706 ≠ iter k 86568353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1043: u = 19 + 1043*32 = 33395, B = 19235602, arrivals 99/121. -/
theorem cell4_arrivals :
    iter 99 19235602 = 1 ∧ iter 121 173120417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19235602 ↔ P 173120417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 19235602 = iter 120 173120417 := by
  decide +kernel
/-- Cell 5 at j = 1043: u = 3 + 1043*64 = 66755, B = 38450962, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 38450962 = 1 ∧ iter 103 346058657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38450962 ↔ P 346058657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 1097426. -/
theorem cell5_meet : iter 40 38450962 = iter 40 346058657 := by
  decide +kernel
/-- Cell 6 at j = 1043: u = 99 + 1043*128 = 133603, B = 76955410, arrivals 253/185. -/
theorem cell6_arrivals :
    iter 253 76955410 = 1 ∧ iter 185 692598689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76955410 ↔ P 692598689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 252, value 2. -/
theorem cell6_meet : iter 252 76955410 = iter 252 692598689 := by
  decide +kernel
/-- Cell 7 at j = 1043: u = 35 + 1043*256 = 267043, B = 153816850, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 153816850 = 1 ∧ iter 151 1384351649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153816850 ↔ P 1384351649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 51971807. -/
theorem cell7_meet : iter 19 153816850 = iter 19 1384351649 := by
  decide +kernel
/-- Cell 8 at j = 1043: u = 419 + 1043*512 = 534435, B = 307834642, arrivals 125/198. -/
theorem cell8_arrivals :
    iter 125 307834642 = 1 ∧ iter 198 2770511777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307834642 ↔ P 2770511777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 307834642 ≠ iter k 2770511777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1043: u = 675 + 1043*1024 = 1068707, B = 615575314, arrivals 61/107. -/
theorem cell9_arrivals :
    iter 61 615575314 = 1 ∧ iter 107 5540177825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615575314 ↔ P 5540177825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 2. -/
theorem cell9_meet : iter 106 615575314 = iter 106 5540177825 := by
  decide +kernel
/-- Cell 10 at j = 1043: u = 163 + 1043*2048 = 2136227, B = 1230466834, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 1230466834 = 1 ∧ iter 154 11074201505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230466834 ↔ P 11074201505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 6608. -/
theorem cell10_meet : iter 92 1230466834 = iter 92 11074201505 := by
  decide +kernel
/-- Cell 11 at j = 1043: u = 1187 + 1043*4096 = 4273315, B = 2461429522, arrivals 201/128. -/
theorem cell11_arrivals :
    iter 201 2461429522 = 1 ∧ iter 128 22152865697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2461429522 ↔ P 22152865697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2461429522 ≠ iter k 22152865697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1043: u = 7331 + 1043*8192 = 8551587, B = 4925714194, arrivals 202/202. -/
theorem cell12_arrivals :
    iter 202 4925714194 = 1 ∧ iter 202 44331427745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4925714194 ↔ P 44331427745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 299. -/
theorem cell12_meet : iter 127 4925714194 = iter 127 44331427745 := by
  decide +kernel
/-- Cell 13 at j = 1043: u = 3235 + 1043*16384 = 17091747, B = 9844846354, arrivals 111/111. -/
theorem cell13_arrivals :
    iter 111 9844846354 = 1 ∧ iter 111 88603617185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9844846354 ↔ P 88603617185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 93660284. -/
theorem cell13_meet : iter 40 9844846354 = iter 40 88603617185 := by
  decide +kernel
/-- Cell 14 at j = 1043: u = 11427 + 1043*32768 = 34188451, B = 19692547858, arrivals 101/147. -/
theorem cell14_arrivals :
    iter 101 19692547858 = 1 ∧ iter 147 177232930721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19692547858 ↔ P 177232930721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 19692547858 = iter 146 177232930721 := by
  decide +kernel
/-- Cell 16 at j = 1043: u = 27811 + 1043*131072 = 136735907, B = 78759882514, arrivals 163/168. -/
theorem cell16_arrivals :
    iter 163 78759882514 = 1 ∧ iter 168 708838942625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78759882514 ↔ P 708838942625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 78759882514 ≠ iter k 708838942625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1043: u = 224419 + 1043*262144 = 273640611, B = 157616992018, arrivals 112/272. -/
theorem cell17_arrivals :
    iter 112 157616992018 = 1 ∧ iter 272 1418552928161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157616992018 ↔ P 1418552928161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 271, value 2. -/
theorem cell17_meet : iter 271 157616992018 = iter 271 1418552928161 := by
  decide +kernel
/-- Cell 18 at j = 1043: u = 93347 + 1043*524288 = 546925731, B = 315029221138, arrivals 86/181. -/
theorem cell18_arrivals :
    iter 86 315029221138 = 1 ∧ iter 181 2835262990241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315029221138 ↔ P 2835262990241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 315029221138 ≠ iter k 2835262990241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1043: u = 409824419 + 1043*452984832 = 472873004195, B = 272374850416402, arrivals 156/343. -/
theorem cell28_arrivals :
    iter 156 272374850416402 = 1 ∧ iter 343 2451373653747617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272374850416402 ↔ P 2451373653747617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 272374850416402 ≠ iter k 2451373653747617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1043: [2, 3, 8, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4810258 ≠ iter k 43292321 ∧
    iter k 9618706 ≠ iter k 86568353 ∧
    iter k 307834642 ≠ iter k 2770511777 ∧
    iter k 2461429522 ≠ iter k 22152865697 ∧
    iter k 78759882514 ≠ iter k 708838942625 ∧
    iter k 315029221138 ≠ iter k 2835262990241 ∧
    iter k 272374850416402 ≠ iter k 2451373653747617 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1043
