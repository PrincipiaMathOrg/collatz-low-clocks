set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1585.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1585, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1585 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1585.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1585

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










/-- Cell 0 at j = 1585: u = 0 + 1585*2 = 3170, B = 1826002, arrivals 170/143. -/
theorem cell0_arrivals :
    iter 170 1826002 = 1 ∧ iter 143 16434017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1826002 ↔ P 16434017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1826002 ≠ iter k 16434017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1585: u = 1 + 1585*4 = 6341, B = 3652498, arrivals 133/152. -/
theorem cell1_arrivals :
    iter 133 3652498 = 1 ∧ iter 152 32872481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3652498 ↔ P 32872481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3652498 ≠ iter k 32872481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1585: u = 7 + 1585*8 = 12687, B = 7307794, arrivals 134/126. -/
theorem cell2_arrivals :
    iter 134 7307794 = 1 ∧ iter 126 65770145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7307794 ↔ P 65770145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7307794 = iter 133 65770145 := by
  decide +kernel
/-- Cell 3 at j = 1585: u = 11 + 1585*16 = 25371, B = 14613778, arrivals 154/135. -/
theorem cell3_arrivals :
    iter 154 14613778 = 1 ∧ iter 135 131524001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14613778 ↔ P 131524001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14613778 ≠ iter k 131524001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1585: u = 19 + 1585*32 = 50739, B = 29225746, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 29225746 = 1 ∧ iter 136 263031713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29225746 ↔ P 263031713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 260372. -/
theorem cell4_meet : iter 29 29225746 = iter 29 263031713 := by
  decide +kernel
/-- Cell 5 at j = 1585: u = 3 + 1585*64 = 101443, B = 58431250, arrivals 118/132. -/
theorem cell5_arrivals :
    iter 118 58431250 = 1 ∧ iter 132 525881249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58431250 ↔ P 525881249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 58431250 = iter 131 525881249 := by
  decide +kernel
/-- Cell 6 at j = 1585: u = 99 + 1585*128 = 202979, B = 116915986, arrivals 149/165. -/
theorem cell6_arrivals :
    iter 149 116915986 = 1 ∧ iter 165 1052243873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116915986 ↔ P 1052243873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 116915986 = iter 164 1052243873 := by
  decide +kernel
/-- Cell 7 at j = 1585: u = 35 + 1585*256 = 405795, B = 233738002, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 233738002 = 1 ∧ iter 120 2103642017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233738002 ↔ P 2103642017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 35100290. -/
theorem cell7_meet : iter 17 233738002 = iter 17 2103642017 := by
  decide +kernel
/-- Cell 8 at j = 1585: u = 419 + 1585*512 = 811939, B = 467676946, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 467676946 = 1 ∧ iter 86 4209092513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467676946 ↔ P 4209092513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 39504800. -/
theorem cell8_meet : iter 21 467676946 = iter 21 4209092513 := by
  decide +kernel
/-- Cell 9 at j = 1585: u = 675 + 1585*1024 = 1623715, B = 935259922, arrivals 160/160. -/
theorem cell9_arrivals :
    iter 160 935259922 = 1 ∧ iter 160 8417339297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935259922 ↔ P 8417339297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 39500831. -/
theorem cell9_meet : iter 22 935259922 = iter 22 8417339297 := by
  decide +kernel
/-- Cell 10 at j = 1585: u = 163 + 1585*2048 = 3246243, B = 1869836050, arrivals 153/161. -/
theorem cell10_arrivals :
    iter 153 1869836050 = 1 ∧ iter 161 16828524449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1869836050 ↔ P 16828524449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 1869836050 = iter 160 16828524449 := by
  decide +kernel
/-- Cell 11 at j = 1585: u = 1187 + 1585*4096 = 6493347, B = 3740167954, arrivals 246/124. -/
theorem cell11_arrivals :
    iter 246 3740167954 = 1 ∧ iter 124 33661511585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3740167954 ↔ P 33661511585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 245, value 2. -/
theorem cell11_meet : iter 245 3740167954 = iter 245 33661511585 := by
  decide +kernel
/-- Cell 12 at j = 1585: u = 7331 + 1585*8192 = 12991651, B = 7483191058, arrivals 106/106. -/
theorem cell12_arrivals :
    iter 106 7483191058 = 1 ∧ iter 106 67348719521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7483191058 ↔ P 67348719521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 74. -/
theorem cell12_meet : iter 90 7483191058 = iter 90 67348719521 := by
  decide +kernel
/-- Cell 13 at j = 1585: u = 3235 + 1585*16384 = 25971875, B = 14959800082, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 14959800082 = 1 ∧ iter 126 134638200737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14959800082 ↔ P 134638200737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 9498854. -/
theorem cell13_meet : iter 55 14959800082 = iter 55 134638200737 := by
  decide +kernel
/-- Cell 14 at j = 1585: u = 11427 + 1585*32768 = 51948707, B = 29922455314, arrivals 141/238. -/
theorem cell14_arrivals :
    iter 141 29922455314 = 1 ∧ iter 238 269302097825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29922455314 ↔ P 269302097825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29922455314 ≠ iter k 269302097825 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1585: u = 27811 + 1585*131072 = 207776931, B = 119679512338, arrivals 159/251. -/
theorem cell16_arrivals :
    iter 159 119679512338 = 1 ∧ iter 251 1077115611041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119679512338 ↔ P 1077115611041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 250, value 2. -/
theorem cell16_meet : iter 250 119679512338 = iter 250 1077115611041 := by
  decide +kernel
/-- Cell 17 at j = 1585: u = 224419 + 1585*262144 = 415722659, B = 239456251666, arrivals 111/176. -/
theorem cell17_arrivals :
    iter 111 239456251666 = 1 ∧ iter 176 2155106264993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239456251666 ↔ P 2155106264993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 239456251666 ≠ iter k 2155106264993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1585: u = 93347 + 1585*524288 = 831089827, B = 478707740434, arrivals 96/234. -/
theorem cell18_arrivals :
    iter 96 478707740434 = 1 ∧ iter 234 4308369663905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478707740434 ↔ P 4308369663905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 233, value 2. -/
theorem cell18_meet : iter 233 478707740434 = iter 233 4308369663905 := by
  decide +kernel
/-- Cell 28 at j = 1585: u = 409824419 + 1585*452984832 = 718390783139, B = 413793091088146, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 413793091088146 = 1 ∧ iter 182 3724137819793313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413793091088146 ↔ P 3724137819793313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 97201895609. -/
theorem cell28_meet : iter 39 413793091088146 = iter 39 3724137819793313 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1585: [0, 1, 3, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1826002 ≠ iter k 16434017 ∧
    iter k 3652498 ≠ iter k 32872481 ∧
    iter k 14613778 ≠ iter k 131524001 ∧
    iter k 29922455314 ≠ iter k 269302097825 ∧
    iter k 239456251666 ≠ iter k 2155106264993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1585
