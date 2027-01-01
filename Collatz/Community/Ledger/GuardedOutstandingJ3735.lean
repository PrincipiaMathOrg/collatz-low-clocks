set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3735.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3735, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3735 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3735.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3735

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










/-- Cell 0 at j = 3735: u = 0 + 3735*2 = 7470, B = 4302802, arrivals 157/111. -/
theorem cell0_arrivals :
    iter 157 4302802 = 1 ∧ iter 111 38725217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4302802 ↔ P 38725217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4302802 = iter 156 38725217 := by
  decide +kernel
/-- Cell 1 at j = 3735: u = 1 + 3735*4 = 14941, B = 8606098, arrivals 55/120. -/
theorem cell1_arrivals :
    iter 55 8606098 = 1 ∧ iter 120 77454881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8606098 ↔ P 77454881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8606098 ≠ iter k 77454881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3735: u = 7 + 3735*8 = 29887, B = 17214994, arrivals 113/94. -/
theorem cell2_arrivals :
    iter 113 17214994 = 1 ∧ iter 94 154934945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17214994 ↔ P 154934945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17214994 ≠ iter k 154934945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3735: u = 11 + 3735*16 = 59771, B = 34428178, arrivals 160/252. -/
theorem cell3_arrivals :
    iter 160 34428178 = 1 ∧ iter 252 309853601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34428178 ↔ P 309853601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 251, value 2. -/
theorem cell3_meet : iter 251 34428178 = iter 251 309853601 := by
  decide +kernel
/-- Cell 4 at j = 3735: u = 19 + 3735*32 = 119539, B = 68854546, arrivals 134/226. -/
theorem cell4_arrivals :
    iter 134 68854546 = 1 ∧ iter 226 619690913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68854546 ↔ P 619690913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 225, value 2. -/
theorem cell4_meet : iter 225 68854546 = iter 225 619690913 := by
  decide +kernel
/-- Cell 5 at j = 3735: u = 3 + 3735*64 = 239043, B = 137688850, arrivals 200/124. -/
theorem cell5_arrivals :
    iter 200 137688850 = 1 ∧ iter 124 1239199649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137688850 ↔ P 1239199649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 137688850 = iter 199 1239199649 := by
  decide +kernel
/-- Cell 6 at j = 3735: u = 99 + 3735*128 = 478179, B = 275431186, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 275431186 = 1 ∧ iter 125 2478880673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275431186 ↔ P 2478880673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 740. -/
theorem cell6_meet : iter 93 275431186 = iter 93 2478880673 := by
  decide +kernel
/-- Cell 7 at j = 3735: u = 35 + 3735*256 = 956195, B = 550768402, arrivals 126/99. -/
theorem cell7_arrivals :
    iter 126 550768402 = 1 ∧ iter 99 4956915617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550768402 ↔ P 4956915617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 550768402 ≠ iter k 4956915617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3735: u = 419 + 3735*512 = 1912739, B = 1101737746, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1101737746 = 1 ∧ iter 111 9915639713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101737746 ↔ P 9915639713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 17449517. -/
theorem cell8_meet : iter 25 1101737746 = iter 25 9915639713 := by
  decide +kernel
/-- Cell 9 at j = 3735: u = 675 + 3735*1024 = 3825315, B = 2203381522, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2203381522 = 1 ∧ iter 139 19830433697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2203381522 ↔ P 19830433697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 77726. -/
theorem cell9_meet : iter 56 2203381522 = iter 56 19830433697 := by
  decide +kernel
/-- Cell 10 at j = 3735: u = 163 + 3735*2048 = 7649443, B = 4406079250, arrivals 102/205. -/
theorem cell10_arrivals :
    iter 102 4406079250 = 1 ∧ iter 205 39654713249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4406079250 ↔ P 39654713249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4406079250 ≠ iter k 39654713249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3735: u = 1187 + 3735*4096 = 15299747, B = 8812654354, arrivals 149/103. -/
theorem cell11_arrivals :
    iter 149 8812654354 = 1 ∧ iter 103 79313889185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8812654354 ↔ P 79313889185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 8812654354 = iter 148 79313889185 := by
  decide +kernel
/-- Cell 12 at j = 3735: u = 7331 + 3735*8192 = 30604451, B = 17628163858, arrivals 169/131. -/
theorem cell12_arrivals :
    iter 169 17628163858 = 1 ∧ iter 131 158653474721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17628163858 ↔ P 158653474721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 17628163858 = iter 168 158653474721 := by
  decide +kernel
/-- Cell 13 at j = 3735: u = 3235 + 3735*16384 = 61197475, B = 35249745682, arrivals 216/216. -/
theorem cell13_arrivals :
    iter 216 35249745682 = 1 ∧ iter 216 317247711137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35249745682 ↔ P 317247711137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 50359787. -/
theorem cell13_meet : iter 57 35249745682 = iter 57 317247711137 := by
  decide +kernel
/-- Cell 14 at j = 3735: u = 11427 + 3735*32768 = 122399907, B = 70502346514, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 70502346514 = 1 ∧ iter 152 634521118625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70502346514 ↔ P 634521118625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 2531. -/
theorem cell14_meet : iter 123 70502346514 = iter 123 634521118625 := by
  decide +kernel
/-- Cell 16 at j = 3735: u = 27811 + 3735*131072 = 489581731, B = 281999077138, arrivals 108/192. -/
theorem cell16_arrivals :
    iter 108 281999077138 = 1 ∧ iter 192 2537991694241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281999077138 ↔ P 2537991694241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 281999077138 = iter 191 2537991694241 := by
  decide +kernel
/-- Cell 17 at j = 3735: u = 224419 + 3735*262144 = 979332259, B = 564095381266, arrivals 136/136. -/
theorem cell17_arrivals :
    iter 136 564095381266 = 1 ∧ iter 136 5076858431393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564095381266 ↔ P 5076858431393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 5240819. -/
theorem cell17_meet : iter 50 564095381266 = iter 50 5076858431393 := by
  decide +kernel
/-- Cell 18 at j = 3735: u = 93347 + 3735*524288 = 1958309027, B = 1127985999634, arrivals 213/175. -/
theorem cell18_arrivals :
    iter 213 1127985999634 = 1 ∧ iter 175 10151873996705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127985999634 ↔ P 10151873996705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1127985999634 = iter 212 10151873996705 := by
  decide +kernel
/-- Cell 28 at j = 3735: u = 409824419 + 3735*452984832 = 1692308171939, B = 974769507036946, arrivals 310/310. -/
theorem cell28_arrivals :
    iter 310 974769507036946 = 1 ∧ iter 310 8772925563332513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974769507036946 ↔ P 8772925563332513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 13584378071. -/
theorem cell28_meet : iter 51 974769507036946 = iter 51 8772925563332513 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3735: [1, 2, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8606098 ≠ iter k 77454881 ∧
    iter k 17214994 ≠ iter k 154934945 ∧
    iter k 550768402 ≠ iter k 4956915617 ∧
    iter k 4406079250 ≠ iter k 39654713249 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3735
