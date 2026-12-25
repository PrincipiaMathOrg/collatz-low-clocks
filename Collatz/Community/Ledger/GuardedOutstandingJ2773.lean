set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2773.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2773, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2773 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2773.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2773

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










/-- Cell 0 at j = 2773: u = 0 + 2773*2 = 5546, B = 3194578, arrivals 71/128. -/
theorem cell0_arrivals :
    iter 71 3194578 = 1 ∧ iter 128 28751201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3194578 ↔ P 28751201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3194578 ≠ iter k 28751201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2773: u = 1 + 2773*4 = 11093, B = 6389650, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 6389650 = 1 ∧ iter 83 57506849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6389650 ↔ P 57506849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 19235. -/
theorem cell1_meet : iter 48 6389650 = iter 48 57506849 := by
  decide +kernel
/-- Cell 2 at j = 2773: u = 7 + 2773*8 = 22191, B = 12782098, arrivals 92/157. -/
theorem cell2_arrivals :
    iter 92 12782098 = 1 ∧ iter 157 115038881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12782098 ↔ P 115038881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12782098 ≠ iter k 115038881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2773: u = 11 + 2773*16 = 44379, B = 25562386, arrivals 150/69. -/
theorem cell3_arrivals :
    iter 150 25562386 = 1 ∧ iter 69 230061473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25562386 ↔ P 230061473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25562386 ≠ iter k 230061473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2773: u = 19 + 2773*32 = 88755, B = 51122962, arrivals 75/159. -/
theorem cell4_arrivals :
    iter 75 51122962 = 1 ∧ iter 159 460106657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51122962 ↔ P 460106657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 51122962 = iter 158 460106657 := by
  decide +kernel
/-- Cell 5 at j = 2773: u = 3 + 2773*64 = 177475, B = 102225682, arrivals 171/198. -/
theorem cell5_arrivals :
    iter 171 102225682 = 1 ∧ iter 198 920031137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102225682 ↔ P 920031137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102225682 ≠ iter k 920031137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2773: u = 99 + 2773*128 = 355043, B = 204504850, arrivals 180/88. -/
theorem cell6_arrivals :
    iter 180 204504850 = 1 ∧ iter 88 1840543649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204504850 ↔ P 1840543649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 204504850 = iter 179 1840543649 := by
  decide +kernel
/-- Cell 7 at j = 2773: u = 35 + 2773*256 = 709923, B = 408915730, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 408915730 = 1 ∧ iter 162 3680241569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408915730 ↔ P 3680241569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 52, value 2077157. -/
theorem cell7_meet : iter 52 408915730 = iter 52 3680241569 := by
  decide +kernel
/-- Cell 8 at j = 2773: u = 419 + 2773*512 = 1420195, B = 818032402, arrivals 109/201. -/
theorem cell8_arrivals :
    iter 109 818032402 = 1 ∧ iter 201 7362291617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818032402 ↔ P 7362291617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 200, value 2. -/
theorem cell8_meet : iter 200 818032402 = iter 200 7362291617 := by
  decide +kernel
/-- Cell 9 at j = 2773: u = 675 + 2773*1024 = 2840227, B = 1635970834, arrivals 110/110. -/
theorem cell9_arrivals :
    iter 110 1635970834 = 1 ∧ iter 110 14723737505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1635970834 ↔ P 14723737505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 34547726. -/
theorem cell9_meet : iter 23 1635970834 = iter 23 14723737505 := by
  decide +kernel
/-- Cell 10 at j = 2773: u = 163 + 2773*2048 = 5679267, B = 3271257874, arrivals 160/203. -/
theorem cell10_arrivals :
    iter 160 3271257874 = 1 ∧ iter 203 29441320865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3271257874 ↔ P 29441320865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3271257874 ≠ iter k 29441320865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2773: u = 1187 + 2773*4096 = 11359395, B = 6543011602, arrivals 204/158. -/
theorem cell11_arrivals :
    iter 204 6543011602 = 1 ∧ iter 158 58887104417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6543011602 ↔ P 58887104417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6543011602 = iter 203 58887104417 := by
  decide +kernel
/-- Cell 12 at j = 2773: u = 7331 + 2773*8192 = 22723747, B = 13088878354, arrivals 178/232. -/
theorem cell12_arrivals :
    iter 178 13088878354 = 1 ∧ iter 232 117799905185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13088878354 ↔ P 117799905185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 13088878354 = iter 231 117799905185 := by
  decide +kernel
/-- Cell 13 at j = 2773: u = 3235 + 2773*16384 = 45436067, B = 26171174674, arrivals 163/168. -/
theorem cell13_arrivals :
    iter 163 26171174674 = 1 ∧ iter 168 235540572065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26171174674 ↔ P 235540572065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26171174674 ≠ iter k 235540572065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2773: u = 11427 + 2773*32768 = 90877091, B = 52345204498, arrivals 150/96. -/
theorem cell14_arrivals :
    iter 150 52345204498 = 1 ∧ iter 96 471106840481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52345204498 ↔ P 471106840481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 52345204498 = iter 149 471106840481 := by
  decide +kernel
/-- Cell 16 at j = 2773: u = 27811 + 2773*131072 = 363490467, B = 209370509074, arrivals 106/209. -/
theorem cell16_arrivals :
    iter 106 209370509074 = 1 ∧ iter 209 1884334581665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209370509074 ↔ P 1884334581665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 209370509074 ≠ iter k 1884334581665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2773: u = 224419 + 2773*262144 = 727149731, B = 418838245138, arrivals 167/199. -/
theorem cell17_arrivals :
    iter 167 418838245138 = 1 ∧ iter 199 3769544206241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418838245138 ↔ P 3769544206241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 418838245138 = iter 198 3769544206241 := by
  decide +kernel
/-- Cell 18 at j = 2773: u = 93347 + 2773*524288 = 1453943971, B = 837471727378, arrivals 184/230. -/
theorem cell18_arrivals :
    iter 184 837471727378 = 1 ∧ iter 230 7537245546401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837471727378 ↔ P 7537245546401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 837471727378 = iter 229 7537245546401 := by
  decide +kernel
/-- Cell 28 at j = 2773: u = 409824419 + 2773*452984832 = 1256536763555, B = 723765175807762, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 723765175807762 = 1 ∧ iter 216 6513886582269857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723765175807762 ↔ P 6513886582269857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 17931349739. -/
theorem cell28_meet : iter 47 723765175807762 = iter 47 6513886582269857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2773: [0, 2, 3, 5, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3194578 ≠ iter k 28751201 ∧
    iter k 12782098 ≠ iter k 115038881 ∧
    iter k 25562386 ≠ iter k 230061473 ∧
    iter k 102225682 ≠ iter k 920031137 ∧
    iter k 3271257874 ≠ iter k 29441320865 ∧
    iter k 26171174674 ≠ iter k 235540572065 ∧
    iter k 209370509074 ≠ iter k 1884334581665 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2773
