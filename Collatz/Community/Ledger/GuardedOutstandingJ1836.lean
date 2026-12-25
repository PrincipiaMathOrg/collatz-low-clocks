set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1836.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1836, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1836 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1836.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1836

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










/-- Cell 0 at j = 1836: u = 0 + 1836*2 = 3672, B = 2115154, arrivals 72/110. -/
theorem cell0_arrivals :
    iter 72 2115154 = 1 ∧ iter 110 19036385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2115154 ↔ P 19036385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2115154 = iter 109 19036385 := by
  decide +kernel
/-- Cell 1 at j = 1836: u = 1 + 1836*4 = 7345, B = 4230802, arrivals 119/111. -/
theorem cell1_arrivals :
    iter 119 4230802 = 1 ∧ iter 111 38077217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4230802 ↔ P 38077217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4230802 = iter 118 38077217 := by
  decide +kernel
/-- Cell 2 at j = 1836: u = 7 + 1836*8 = 14695, B = 8464402, arrivals 74/120. -/
theorem cell2_arrivals :
    iter 74 8464402 = 1 ∧ iter 120 76179617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8464402 ↔ P 76179617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 8464402 = iter 119 76179617 := by
  decide +kernel
/-- Cell 3 at j = 1836: u = 11 + 1836*16 = 29387, B = 16926994, arrivals 121/159. -/
theorem cell3_arrivals :
    iter 121 16926994 = 1 ∧ iter 159 152342945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16926994 ↔ P 152342945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 16926994 = iter 158 152342945 := by
  decide +kernel
/-- Cell 4 at j = 1836: u = 19 + 1836*32 = 58771, B = 33852178, arrivals 114/236. -/
theorem cell4_arrivals :
    iter 114 33852178 = 1 ∧ iter 236 304669601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33852178 ↔ P 304669601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 235, value 2. -/
theorem cell4_meet : iter 235 33852178 = iter 235 304669601 := by
  decide +kernel
/-- Cell 5 at j = 1836: u = 3 + 1836*64 = 117507, B = 67684114, arrivals 96/142. -/
theorem cell5_arrivals :
    iter 96 67684114 = 1 ∧ iter 142 609157025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67684114 ↔ P 609157025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 67684114 = iter 141 609157025 := by
  decide +kernel
/-- Cell 6 at j = 1836: u = 99 + 1836*128 = 235107, B = 135421714, arrivals 78/78. -/
theorem cell6_arrivals :
    iter 78 135421714 = 1 ∧ iter 78 1218795425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135421714 ↔ P 1218795425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 11439110. -/
theorem cell6_meet : iter 21 135421714 = iter 21 1218795425 := by
  decide +kernel
/-- Cell 7 at j = 1836: u = 35 + 1836*256 = 470051, B = 270749458, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 270749458 = 1 ∧ iter 117 2436745121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270749458 ↔ P 2436745121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27105518. -/
theorem cell7_meet : iter 16 270749458 = iter 16 2436745121 := by
  decide +kernel
/-- Cell 8 at j = 1836: u = 419 + 1836*512 = 940451, B = 541699858, arrivals 164/80. -/
theorem cell8_arrivals :
    iter 164 541699858 = 1 ∧ iter 80 4875298721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541699858 ↔ P 4875298721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 163, value 2. -/
theorem cell8_meet : iter 163 541699858 = iter 163 4875298721 := by
  decide +kernel
/-- Cell 9 at j = 1836: u = 675 + 1836*1024 = 1880739, B = 1083305746, arrivals 127/184. -/
theorem cell9_arrivals :
    iter 127 1083305746 = 1 ∧ iter 184 9749751713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083305746 ↔ P 9749751713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1083305746 ≠ iter k 9749751713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1836: u = 163 + 1836*2048 = 3760291, B = 2165927698, arrivals 128/101. -/
theorem cell10_arrivals :
    iter 128 2165927698 = 1 ∧ iter 101 19493349281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2165927698 ↔ P 19493349281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2165927698 ≠ iter k 19493349281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1836: u = 1187 + 1836*4096 = 7521443, B = 4332351250, arrivals 148/205. -/
theorem cell11_arrivals :
    iter 148 4332351250 = 1 ∧ iter 205 38991161249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4332351250 ↔ P 38991161249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4332351250 ≠ iter k 38991161249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1836: u = 7331 + 1836*8192 = 15047843, B = 8667557650, arrivals 187/168. -/
theorem cell12_arrivals :
    iter 187 8667557650 = 1 ∧ iter 168 78008018849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8667557650 ↔ P 78008018849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8667557650 ≠ iter k 78008018849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1836: u = 3235 + 1836*16384 = 30084259, B = 17328533266, arrivals 150/123. -/
theorem cell13_arrivals :
    iter 150 17328533266 = 1 ∧ iter 123 155956799393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17328533266 ↔ P 155956799393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17328533266 ≠ iter k 155956799393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1836: u = 11427 + 1836*32768 = 60173475, B = 34659921682, arrivals 132/208. -/
theorem cell14_arrivals :
    iter 132 34659921682 = 1 ∧ iter 208 311939295137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34659921682 ↔ P 311939295137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 34659921682 = iter 207 311939295137 := by
  decide +kernel
/-- Cell 16 at j = 1836: u = 27811 + 1836*131072 = 240676003, B = 138629377810, arrivals 199/126. -/
theorem cell16_arrivals :
    iter 199 138629377810 = 1 ∧ iter 126 1247664400289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138629377810 ↔ P 1247664400289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 138629377810 ≠ iter k 1247664400289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1836: u = 224419 + 1836*262144 = 481520803, B = 277355982610, arrivals 173/203. -/
theorem cell17_arrivals :
    iter 173 277355982610 = 1 ∧ iter 203 2496203843489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277355982610 ↔ P 2496203843489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 277355982610 = iter 202 2496203843489 := by
  decide +kernel
/-- Cell 18 at j = 1836: u = 93347 + 1836*524288 = 962686115, B = 554507202322, arrivals 136/201. -/
theorem cell18_arrivals :
    iter 136 554507202322 = 1 ∧ iter 201 4990564820897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554507202322 ↔ P 4990564820897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 554507202322 ≠ iter k 4990564820897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1836: u = 409824419 + 1836*452984832 = 832089975971, B = 479283826159378, arrivals 179/290. -/
theorem cell28_arrivals :
    iter 179 479283826159378 = 1 ∧ iter 290 4313554435434401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479283826159378 ↔ P 4313554435434401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 479283826159378 ≠ iter k 4313554435434401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1836: [9, 10, 11, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1083305746 ≠ iter k 9749751713 ∧
    iter k 2165927698 ≠ iter k 19493349281 ∧
    iter k 4332351250 ≠ iter k 38991161249 ∧
    iter k 8667557650 ≠ iter k 78008018849 ∧
    iter k 17328533266 ≠ iter k 155956799393 ∧
    iter k 138629377810 ≠ iter k 1247664400289 ∧
    iter k 554507202322 ≠ iter k 4990564820897 ∧
    iter k 479283826159378 ≠ iter k 4313554435434401 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1836
