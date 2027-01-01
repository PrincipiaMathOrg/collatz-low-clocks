set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1292.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1292, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1292 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1292.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1292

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










/-- Cell 0 at j = 1292: u = 0 + 1292*2 = 2584, B = 1488466, arrivals 81/184. -/
theorem cell0_arrivals :
    iter 81 1488466 = 1 ∧ iter 184 13396193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1488466 ↔ P 13396193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1488466 ≠ iter k 13396193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1292: u = 1 + 1292*4 = 5169, B = 2977426, arrivals 82/109. -/
theorem cell1_arrivals :
    iter 82 2977426 = 1 ∧ iter 109 26796833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2977426 ↔ P 26796833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2977426 ≠ iter k 26796833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1292: u = 7 + 1292*8 = 10343, B = 5957650, arrivals 159/159. -/
theorem cell2_arrivals :
    iter 159 5957650 = 1 ∧ iter 159 53618849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5957650 ↔ P 53618849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 67, value 18179. -/
theorem cell2_meet : iter 67 5957650 = iter 67 53618849 := by
  decide +kernel
/-- Cell 3 at j = 1292: u = 11 + 1292*16 = 20683, B = 11913490, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 11913490 = 1 ∧ iter 111 107221409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11913490 ↔ P 107221409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 136163. -/
theorem cell3_meet : iter 54 11913490 = iter 54 107221409 := by
  decide +kernel
/-- Cell 4 at j = 1292: u = 19 + 1292*32 = 41363, B = 23825170, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 23825170 = 1 ∧ iter 85 214426529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23825170 ↔ P 214426529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 2522. -/
theorem cell4_meet : iter 56 23825170 = iter 56 214426529 := by
  decide +kernel
/-- Cell 5 at j = 1292: u = 3 + 1292*64 = 82691, B = 47630098, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 47630098 = 1 ∧ iter 86 428670881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47630098 ↔ P 428670881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 38. -/
theorem cell5_meet : iter 71 47630098 = iter 71 428670881 := by
  decide +kernel
/-- Cell 6 at j = 1292: u = 99 + 1292*128 = 165475, B = 95313682, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 95313682 = 1 ∧ iter 87 857823137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95313682 ↔ P 857823137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 5367449. -/
theorem cell6_meet : iter 20 95313682 = iter 20 857823137 := by
  decide +kernel
/-- Cell 7 at j = 1292: u = 35 + 1292*256 = 330787, B = 190533394, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 190533394 = 1 ∧ iter 88 1714800545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190533394 ↔ P 1714800545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19074854. -/
theorem cell7_meet : iter 16 190533394 = iter 16 1714800545 := by
  decide +kernel
/-- Cell 8 at j = 1292: u = 419 + 1292*512 = 661923, B = 381267730, arrivals 200/119. -/
theorem cell8_arrivals :
    iter 200 381267730 = 1 ∧ iter 119 3431409569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381267730 ↔ P 3431409569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 381267730 ≠ iter k 3431409569 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1292: u = 675 + 1292*1024 = 1323683, B = 762441490, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 762441490 = 1 ∧ iter 90 6861973409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762441490 ↔ P 6861973409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 6792572. -/
theorem cell9_meet : iter 29 762441490 = iter 29 6861973409 := by
  decide +kernel
/-- Cell 10 at j = 1292: u = 163 + 1292*2048 = 2646179, B = 1524199186, arrivals 91/137. -/
theorem cell10_arrivals :
    iter 91 1524199186 = 1 ∧ iter 137 13717792673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1524199186 ↔ P 13717792673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 1524199186 = iter 136 13717792673 := by
  decide +kernel
/-- Cell 11 at j = 1292: u = 1187 + 1292*4096 = 5293219, B = 3048894226, arrivals 92/195. -/
theorem cell11_arrivals :
    iter 92 3048894226 = 1 ∧ iter 195 27440048033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3048894226 ↔ P 27440048033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3048894226 ≠ iter k 27440048033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1292: u = 7331 + 1292*8192 = 10591395, B = 6100643602, arrivals 204/177. -/
theorem cell12_arrivals :
    iter 204 6100643602 = 1 ∧ iter 177 54905792417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6100643602 ↔ P 54905792417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6100643602 ≠ iter k 54905792417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1292: u = 3235 + 1292*16384 = 21171363, B = 12194705170, arrivals 216/124. -/
theorem cell13_arrivals :
    iter 216 12194705170 = 1 ∧ iter 124 109752346529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12194705170 ↔ P 109752346529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 12194705170 = iter 215 109752346529 := by
  decide +kernel
/-- Cell 14 at j = 1292: u = 11427 + 1292*32768 = 42347683, B = 24392265490, arrivals 244/141. -/
theorem cell14_arrivals :
    iter 244 24392265490 = 1 ∧ iter 141 219530389409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24392265490 ↔ P 219530389409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24392265490 ≠ iter k 219530389409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1292: u = 27811 + 1292*131072 = 169372835, B = 97558753042, arrivals 146/322. -/
theorem cell16_arrivals :
    iter 146 97558753042 = 1 ∧ iter 322 878028777377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97558753042 ↔ P 878028777377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 321, value 2. -/
theorem cell16_meet : iter 321 97558753042 = iter 321 878028777377 := by
  decide +kernel
/-- Cell 17 at j = 1292: u = 224419 + 1292*262144 = 338914467, B = 195214733074, arrivals 201/128. -/
theorem cell17_arrivals :
    iter 201 195214733074 = 1 ∧ iter 128 1756932597665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195214733074 ↔ P 1756932597665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 195214733074 ≠ iter k 1756932597665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1292: u = 93347 + 1292*524288 = 677473443, B = 390224703250, arrivals 148/183. -/
theorem cell18_arrivals :
    iter 148 390224703250 = 1 ∧ iter 183 3512022329249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390224703250 ↔ P 3512022329249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 390224703250 ≠ iter k 3512022329249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1292: u = 409824419 + 1292*452984832 = 585666227363, B = 337343746961170, arrivals 253/356. -/
theorem cell28_arrivals :
    iter 253 337343746961170 = 1 ∧ iter 356 3036093722650529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337343746961170 ↔ P 3036093722650529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 337343746961170 ≠ iter k 3036093722650529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1292: [0, 1, 8, 11, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1488466 ≠ iter k 13396193 ∧
    iter k 2977426 ≠ iter k 26796833 ∧
    iter k 381267730 ≠ iter k 3431409569 ∧
    iter k 3048894226 ≠ iter k 27440048033 ∧
    iter k 6100643602 ≠ iter k 54905792417 ∧
    iter k 24392265490 ≠ iter k 219530389409 ∧
    iter k 195214733074 ≠ iter k 1756932597665 ∧
    iter k 390224703250 ≠ iter k 3512022329249 ∧
    iter k 337343746961170 ≠ iter k 3036093722650529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1292
