set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2853.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2853, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2853 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2853.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2853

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










/-- Cell 0 at j = 2853: u = 0 + 2853*2 = 5706, B = 3286738, arrivals 109/128. -/
theorem cell0_arrivals :
    iter 109 3286738 = 1 ∧ iter 128 29580641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3286738 ↔ P 29580641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3286738 ≠ iter k 29580641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2853: u = 1 + 2853*4 = 11413, B = 6573970, arrivals 80/129. -/
theorem cell1_arrivals :
    iter 80 6573970 = 1 ∧ iter 129 59165729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6573970 ↔ P 59165729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6573970 ≠ iter k 59165729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2853: u = 7 + 2853*8 = 22831, B = 13150738, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 13150738 = 1 ∧ iter 100 118356641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13150738 ↔ P 118356641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 950069. -/
theorem cell2_meet : iter 45 13150738 = iter 45 118356641 := by
  decide +kernel
/-- Cell 3 at j = 2853: u = 11 + 2853*16 = 45659, B = 26299666, arrivals 104/204. -/
theorem cell3_arrivals :
    iter 104 26299666 = 1 ∧ iter 204 236696993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26299666 ↔ P 236696993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 26299666 = iter 203 236696993 := by
  decide +kernel
/-- Cell 4 at j = 2853: u = 19 + 2853*32 = 91315, B = 52597522, arrivals 205/205. -/
theorem cell4_arrivals :
    iter 205 52597522 = 1 ∧ iter 205 473377697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52597522 ↔ P 473377697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 77, value 9254540. -/
theorem cell4_meet : iter 77 52597522 = iter 77 473377697 := by
  decide +kernel
/-- Cell 5 at j = 2853: u = 3 + 2853*64 = 182595, B = 105174802, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 105174802 = 1 ∧ iter 133 946573217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105174802 ↔ P 946573217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 29983988. -/
theorem cell5_meet : iter 24 105174802 = iter 24 946573217 := by
  decide +kernel
/-- Cell 6 at j = 2853: u = 99 + 2853*128 = 365283, B = 210403090, arrivals 234/77. -/
theorem cell6_arrivals :
    iter 234 210403090 = 1 ∧ iter 77 1893627809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210403090 ↔ P 1893627809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 210403090 ≠ iter k 1893627809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2853: u = 35 + 2853*256 = 730403, B = 420712210, arrivals 135/116. -/
theorem cell7_arrivals :
    iter 135 420712210 = 1 ∧ iter 116 3786409889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420712210 ↔ P 3786409889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 420712210 ≠ iter k 3786409889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2853: u = 419 + 2853*512 = 1461155, B = 841625362, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 841625362 = 1 ∧ iter 106 7574628257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841625362 ↔ P 7574628257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 26659622. -/
theorem cell8_meet : iter 24 841625362 = iter 24 7574628257 := by
  decide +kernel
/-- Cell 9 at j = 2853: u = 675 + 2853*1024 = 2922147, B = 1683156754, arrivals 80/126. -/
theorem cell9_arrivals :
    iter 80 1683156754 = 1 ∧ iter 126 15148410785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1683156754 ↔ P 15148410785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1683156754 = iter 125 15148410785 := by
  decide +kernel
/-- Cell 10 at j = 2853: u = 163 + 2853*2048 = 5843107, B = 3365629714, arrivals 238/360. -/
theorem cell10_arrivals :
    iter 238 3365629714 = 1 ∧ iter 360 30290667425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3365629714 ↔ P 30290667425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 359, value 2. -/
theorem cell10_meet : iter 359 3365629714 = iter 359 30290667425 := by
  decide +kernel
/-- Cell 11 at j = 2853: u = 1187 + 2853*4096 = 11687075, B = 6731755282, arrivals 177/155. -/
theorem cell11_arrivals :
    iter 177 6731755282 = 1 ∧ iter 155 60585797537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6731755282 ↔ P 60585797537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6731755282 = iter 176 60585797537 := by
  decide +kernel
/-- Cell 12 at j = 2853: u = 7331 + 2853*8192 = 23379107, B = 13466365714, arrivals 110/232. -/
theorem cell12_arrivals :
    iter 110 13466365714 = 1 ∧ iter 232 121197291425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13466365714 ↔ P 121197291425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 13466365714 = iter 231 121197291425 := by
  decide +kernel
/-- Cell 13 at j = 2853: u = 3235 + 2853*16384 = 46746787, B = 26926149394, arrivals 209/157. -/
theorem cell13_arrivals :
    iter 209 26926149394 = 1 ∧ iter 157 242335344545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26926149394 ↔ P 242335344545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 26926149394 = iter 208 242335344545 := by
  decide +kernel
/-- Cell 14 at j = 2853: u = 11427 + 2853*32768 = 93498531, B = 53855153938, arrivals 115/264. -/
theorem cell14_arrivals :
    iter 115 53855153938 = 1 ∧ iter 264 484696385441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53855153938 ↔ P 484696385441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53855153938 ≠ iter k 484696385441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2853: u = 27811 + 2853*131072 = 373976227, B = 215410306834, arrivals 144/160. -/
theorem cell16_arrivals :
    iter 144 215410306834 = 1 ∧ iter 160 1938692761505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215410306834 ↔ P 1938692761505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 159, value 2. -/
theorem cell16_meet : iter 159 215410306834 = iter 159 1938692761505 := by
  decide +kernel
/-- Cell 17 at j = 2853: u = 224419 + 2853*262144 = 748121251, B = 430917840658, arrivals 115/237. -/
theorem cell17_arrivals :
    iter 115 430917840658 = 1 ∧ iter 237 3878260565921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430917840658 ↔ P 3878260565921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 430917840658 = iter 236 3878260565921 := by
  decide +kernel
/-- Cell 18 at j = 2853: u = 93347 + 2853*524288 = 1495887011, B = 861630918418, arrivals 146/303. -/
theorem cell18_arrivals :
    iter 146 861630918418 = 1 ∧ iter 303 7754678265761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861630918418 ↔ P 7754678265761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 861630918418 ≠ iter k 7754678265761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2853: u = 409824419 + 2853*452984832 = 1292775550115, B = 744638716866322, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 744638716866322 = 1 ∧ iter 243 6701748451796897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744638716866322 ↔ P 6701748451796897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 25796. -/
theorem cell28_meet : iter 198 744638716866322 = iter 198 6701748451796897 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2853: [0, 1, 6, 7, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3286738 ≠ iter k 29580641 ∧
    iter k 6573970 ≠ iter k 59165729 ∧
    iter k 210403090 ≠ iter k 1893627809 ∧
    iter k 420712210 ≠ iter k 3786409889 ∧
    iter k 53855153938 ≠ iter k 484696385441 ∧
    iter k 861630918418 ≠ iter k 7754678265761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2853
