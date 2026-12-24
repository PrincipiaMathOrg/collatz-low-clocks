set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 636.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 636, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 636 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 636.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ636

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










/-- Cell 0 at j = 636: u = 0 + 636*2 = 1272, B = 732754, arrivals 137/80. -/
theorem cell0_arrivals :
    iter 137 732754 = 1 ∧ iter 80 6594785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732754 ↔ P 6594785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 732754 ≠ iter k 6594785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 636: u = 1 + 636*4 = 2545, B = 1466002, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 1466002 = 1 ∧ iter 127 13194017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1466002 ↔ P 13194017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 29387. -/
theorem cell1_meet : iter 31 1466002 = iter 31 13194017 := by
  decide +kernel
/-- Cell 2 at j = 636: u = 7 + 636*8 = 5095, B = 2934802, arrivals 101/112. -/
theorem cell2_arrivals :
    iter 101 2934802 = 1 ∧ iter 112 26413217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2934802 ↔ P 26413217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2934802 ≠ iter k 26413217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 636: u = 11 + 636*16 = 10187, B = 5867794, arrivals 86/205. -/
theorem cell3_arrivals :
    iter 86 5867794 = 1 ∧ iter 205 52810145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5867794 ↔ P 52810145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5867794 ≠ iter k 52810145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 636: u = 19 + 636*32 = 20371, B = 11733778, arrivals 160/133. -/
theorem cell4_arrivals :
    iter 160 11733778 = 1 ∧ iter 133 105604001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11733778 ↔ P 105604001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11733778 ≠ iter k 105604001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 636: u = 3 + 636*64 = 40707, B = 23447314, arrivals 85/104. -/
theorem cell5_arrivals :
    iter 85 23447314 = 1 ∧ iter 104 211025825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23447314 ↔ P 211025825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23447314 ≠ iter k 211025825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 636: u = 99 + 636*128 = 81507, B = 46948114, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 46948114 = 1 ∧ iter 105 422533025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46948114 ↔ P 422533025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 64, value 4718. -/
theorem cell6_meet : iter 64 46948114 = iter 64 422533025 := by
  decide +kernel
/-- Cell 7 at j = 636: u = 35 + 636*256 = 162851, B = 93802258, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 93802258 = 1 ∧ iter 144 844220321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93802258 ↔ P 844220321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9390818. -/
theorem cell7_meet : iter 16 93802258 = iter 16 844220321 := by
  decide +kernel
/-- Cell 8 at j = 636: u = 419 + 636*512 = 326051, B = 187805458, arrivals 91/126. -/
theorem cell8_arrivals :
    iter 91 187805458 = 1 ∧ iter 126 1690249121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187805458 ↔ P 1690249121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 187805458 ≠ iter k 1690249121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 636: u = 675 + 636*1024 = 651939, B = 375516946, arrivals 108/192. -/
theorem cell9_arrivals :
    iter 108 375516946 = 1 ∧ iter 192 3379652513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375516946 ↔ P 3379652513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 375516946 = iter 191 3379652513 := by
  decide +kernel
/-- Cell 10 at j = 636: u = 163 + 636*2048 = 1302691, B = 750350098, arrivals 90/128. -/
theorem cell10_arrivals :
    iter 90 750350098 = 1 ∧ iter 128 6753150881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750350098 ↔ P 6753150881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 750350098 = iter 127 6753150881 := by
  decide +kernel
/-- Cell 11 at j = 636: u = 1187 + 636*4096 = 2606243, B = 1501196050, arrivals 156/140. -/
theorem cell11_arrivals :
    iter 156 1501196050 = 1 ∧ iter 140 13510764449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1501196050 ↔ P 13510764449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1501196050 = iter 155 13510764449 := by
  decide +kernel
/-- Cell 12 at j = 636: u = 7331 + 636*8192 = 5217443, B = 3005247250, arrivals 149/206. -/
theorem cell12_arrivals :
    iter 149 3005247250 = 1 ∧ iter 206 27047225249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3005247250 ↔ P 27047225249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3005247250 ≠ iter k 27047225249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 636: u = 3235 + 636*16384 = 10423459, B = 6003912466, arrivals 196/215. -/
theorem cell13_arrivals :
    iter 196 6003912466 = 1 ∧ iter 215 54035212193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6003912466 ↔ P 54035212193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6003912466 ≠ iter k 54035212193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 636: u = 11427 + 636*32768 = 20851875, B = 12010680082, arrivals 113/151. -/
theorem cell14_arrivals :
    iter 113 12010680082 = 1 ∧ iter 151 108096120737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12010680082 ↔ P 108096120737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 12010680082 = iter 150 108096120737 := by
  decide +kernel
/-- Cell 16 at j = 636: u = 27811 + 636*131072 = 83389603, B = 48032411410, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 48032411410 = 1 ∧ iter 153 432291702689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48032411410 ↔ P 432291702689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 240704723. -/
theorem cell16_meet : iter 33 48032411410 = iter 33 432291702689 := by
  decide +kernel
/-- Cell 17 at j = 636: u = 224419 + 636*262144 = 166948003, B = 96162049810, arrivals 100/162. -/
theorem cell17_arrivals :
    iter 100 96162049810 = 1 ∧ iter 162 865458448289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96162049810 ↔ P 865458448289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 96162049810 = iter 161 865458448289 := by
  decide +kernel
/-- Cell 18 at j = 636: u = 93347 + 636*524288 = 333540515, B = 192119336722, arrivals 155/239. -/
theorem cell18_arrivals :
    iter 155 192119336722 = 1 ∧ iter 239 1729074030497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192119336722 ↔ P 1729074030497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 192119336722 = iter 238 1729074030497 := by
  decide +kernel
/-- Cell 28 at j = 636: u = 409824419 + 636*452984832 = 288508177571, B = 166180710280978, arrivals 217/225. -/
theorem cell28_arrivals :
    iter 217 166180710280978 = 1 ∧ iter 225 1495626392528801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166180710280978 ↔ P 1495626392528801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 166180710280978 = iter 224 1495626392528801 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 636: [0, 2, 3, 4, 5, 8, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 732754 ≠ iter k 6594785 ∧
    iter k 2934802 ≠ iter k 26413217 ∧
    iter k 5867794 ≠ iter k 52810145 ∧
    iter k 11733778 ≠ iter k 105604001 ∧
    iter k 23447314 ≠ iter k 211025825 ∧
    iter k 187805458 ≠ iter k 1690249121 ∧
    iter k 3005247250 ≠ iter k 27047225249 ∧
    iter k 6003912466 ≠ iter k 54035212193 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ636
