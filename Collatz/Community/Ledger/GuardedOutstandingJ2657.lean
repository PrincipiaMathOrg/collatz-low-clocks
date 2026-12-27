set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2657.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2657, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2657 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2657.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2657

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










/-- Cell 0 at j = 2657: u = 0 + 2657*2 = 5314, B = 3060946, arrivals 71/155. -/
theorem cell0_arrivals :
    iter 71 3060946 = 1 ∧ iter 155 27548513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3060946 ↔ P 27548513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3060946 = iter 154 27548513 := by
  decide +kernel
/-- Cell 1 at j = 2657: u = 1 + 2657*4 = 10629, B = 6122386, arrivals 121/194. -/
theorem cell1_arrivals :
    iter 121 6122386 = 1 ∧ iter 194 55101473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6122386 ↔ P 55101473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6122386 ≠ iter k 55101473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2657: u = 7 + 2657*8 = 21263, B = 12247570, arrivals 111/214. -/
theorem cell2_arrivals :
    iter 111 12247570 = 1 ∧ iter 214 110228129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12247570 ↔ P 110228129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12247570 ≠ iter k 110228129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2657: u = 11 + 2657*16 = 42523, B = 24493330, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 24493330 = 1 ∧ iter 112 220439969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24493330 ↔ P 220439969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 85, value 209. -/
theorem cell3_meet : iter 85 24493330 = iter 85 220439969 := by
  decide +kernel
/-- Cell 4 at j = 2657: u = 19 + 2657*32 = 85043, B = 48984850, arrivals 211/132. -/
theorem cell4_arrivals :
    iter 211 48984850 = 1 ∧ iter 132 440863649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48984850 ↔ P 440863649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48984850 ≠ iter k 440863649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2657: u = 3 + 2657*64 = 170051, B = 97949458, arrivals 160/152. -/
theorem cell5_arrivals :
    iter 160 97949458 = 1 ∧ iter 152 881545121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97949458 ↔ P 881545121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 97949458 = iter 159 881545121 := by
  decide +kernel
/-- Cell 6 at j = 2657: u = 99 + 2657*128 = 340195, B = 195952402, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 195952402 = 1 ∧ iter 164 1763571617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195952402 ↔ P 1763571617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 4418894. -/
theorem cell6_meet : iter 34 195952402 = iter 34 1763571617 := by
  decide +kernel
/-- Cell 7 at j = 2657: u = 35 + 2657*256 = 680227, B = 391810834, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 391810834 = 1 ∧ iter 154 3526297505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391810834 ↔ P 3526297505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 58837988. -/
theorem cell7_meet : iter 17 391810834 = iter 17 3526297505 := by
  decide +kernel
/-- Cell 8 at j = 2657: u = 419 + 2657*512 = 1360803, B = 783822610, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 783822610 = 1 ∧ iter 101 7054403489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783822610 ↔ P 7054403489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 746543. -/
theorem cell8_meet : iter 56 783822610 = iter 56 7054403489 := by
  decide +kernel
/-- Cell 9 at j = 2657: u = 675 + 2657*1024 = 2721443, B = 1567551250, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1567551250 = 1 ∧ iter 118 14107961249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1567551250 ↔ P 14107961249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 99308612. -/
theorem cell9_meet : iter 23 1567551250 = iter 23 14107961249 := by
  decide +kernel
/-- Cell 10 at j = 2657: u = 163 + 2657*2048 = 5441699, B = 3134418706, arrivals 138/195. -/
theorem cell10_arrivals :
    iter 138 3134418706 = 1 ∧ iter 195 28209768353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3134418706 ↔ P 28209768353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3134418706 ≠ iter k 28209768353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2657: u = 1187 + 2657*4096 = 10884259, B = 6269333266, arrivals 196/150. -/
theorem cell11_arrivals :
    iter 196 6269333266 = 1 ∧ iter 150 56423999393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6269333266 ↔ P 56423999393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 6269333266 = iter 195 56423999393 := by
  decide +kernel
/-- Cell 12 at j = 2657: u = 7331 + 2657*8192 = 21773475, B = 12541521682, arrivals 121/224. -/
theorem cell12_arrivals :
    iter 121 12541521682 = 1 ∧ iter 224 112873695137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12541521682 ↔ P 112873695137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12541521682 ≠ iter k 112873695137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2657: u = 3235 + 2657*16384 = 43535523, B = 25076461330, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 25076461330 = 1 ∧ iter 171 225688151969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25076461330 ↔ P 225688151969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 143302628. -/
theorem cell13_meet : iter 55 25076461330 = iter 55 225688151969 := by
  decide +kernel
/-- Cell 14 at j = 2657: u = 11427 + 2657*32768 = 87076003, B = 50155777810, arrivals 161/169. -/
theorem cell14_arrivals :
    iter 161 50155777810 = 1 ∧ iter 169 451402000289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50155777810 ↔ P 451402000289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 50155777810 = iter 168 451402000289 := by
  decide +kernel
/-- Cell 16 at j = 2657: u = 27811 + 2657*131072 = 348286115, B = 200612802322, arrivals 182/223. -/
theorem cell16_arrivals :
    iter 182 200612802322 = 1 ∧ iter 223 1805515220897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200612802322 ↔ P 1805515220897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200612802322 ≠ iter k 1805515220897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2657: u = 224419 + 2657*262144 = 696741027, B = 401322831634, arrivals 126/99. -/
theorem cell17_arrivals :
    iter 126 401322831634 = 1 ∧ iter 99 3611905484705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401322831634 ↔ P 3611905484705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 401322831634 ≠ iter k 3611905484705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2657: u = 93347 + 2657*524288 = 1393126563, B = 802440900370, arrivals 108/203. -/
theorem cell18_arrivals :
    iter 108 802440900370 = 1 ∧ iter 203 7221968103329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802440900370 ↔ P 7221968103329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 802440900370 ≠ iter k 7221968103329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2657: u = 409824419 + 2657*452984832 = 1203990523043, B = 693498541272850, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 693498541272850 = 1 ∧ iter 235 6241486871455649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693498541272850 ↔ P 6241486871455649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 51023153. -/
theorem cell28_meet : iter 76 693498541272850 = iter 76 6241486871455649 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2657: [1, 2, 4, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6122386 ≠ iter k 55101473 ∧
    iter k 12247570 ≠ iter k 110228129 ∧
    iter k 48984850 ≠ iter k 440863649 ∧
    iter k 3134418706 ≠ iter k 28209768353 ∧
    iter k 12541521682 ≠ iter k 112873695137 ∧
    iter k 200612802322 ≠ iter k 1805515220897 ∧
    iter k 401322831634 ≠ iter k 3611905484705 ∧
    iter k 802440900370 ≠ iter k 7221968103329 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2657
