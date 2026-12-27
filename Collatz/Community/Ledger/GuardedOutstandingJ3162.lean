set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3162.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3162, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3162 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3162.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3162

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










/-- Cell 0 at j = 3162: u = 0 + 3162*2 = 6324, B = 3642706, arrivals 163/128. -/
theorem cell0_arrivals :
    iter 163 3642706 = 1 ∧ iter 128 32784353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3642706 ↔ P 32784353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3642706 ≠ iter k 32784353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3162: u = 1 + 3162*4 = 12649, B = 7285906, arrivals 145/107. -/
theorem cell1_arrivals :
    iter 145 7285906 = 1 ∧ iter 107 65573153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7285906 ↔ P 65573153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7285906 = iter 144 65573153 := by
  decide +kernel
/-- Cell 2 at j = 3162: u = 7 + 3162*8 = 25303, B = 14574610, arrivals 62/154. -/
theorem cell2_arrivals :
    iter 62 14574610 = 1 ∧ iter 154 131171489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14574610 ↔ P 131171489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14574610 = iter 153 131171489 := by
  decide +kernel
/-- Cell 3 at j = 3162: u = 11 + 3162*16 = 50603, B = 29147410, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 29147410 = 1 ∧ iter 155 262326689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29147410 ↔ P 262326689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 1752797. -/
theorem cell3_meet : iter 31 29147410 = iter 31 262326689 := by
  decide +kernel
/-- Cell 4 at j = 3162: u = 19 + 3162*32 = 101203, B = 58293010, arrivals 118/156. -/
theorem cell4_arrivals :
    iter 118 58293010 = 1 ∧ iter 156 524637089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58293010 ↔ P 524637089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 58293010 = iter 155 524637089 := by
  decide +kernel
/-- Cell 5 at j = 3162: u = 3 + 3162*64 = 202371, B = 116565778, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 116565778 = 1 ∧ iter 138 1049092001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116565778 ↔ P 1049092001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 778862. -/
theorem cell5_meet : iter 31 116565778 = iter 31 1049092001 := by
  decide +kernel
/-- Cell 6 at j = 3162: u = 99 + 3162*128 = 404835, B = 233185042, arrivals 223/177. -/
theorem cell6_arrivals :
    iter 223 233185042 = 1 ∧ iter 177 2098665377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233185042 ↔ P 2098665377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 222, value 2. -/
theorem cell6_meet : iter 222 233185042 = iter 222 2098665377 := by
  decide +kernel
/-- Cell 7 at j = 3162: u = 35 + 3162*256 = 809507, B = 466276114, arrivals 135/178. -/
theorem cell7_arrivals :
    iter 135 466276114 = 1 ∧ iter 178 4196485025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466276114 ↔ P 4196485025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 466276114 ≠ iter k 4196485025 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3162: u = 419 + 3162*512 = 1619363, B = 932753170, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 932753170 = 1 ∧ iter 152 8394778529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932753170 ↔ P 8394778529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 531831926. -/
theorem cell8_meet : iter 23 932753170 = iter 23 8394778529 := by
  decide +kernel
/-- Cell 9 at j = 3162: u = 675 + 3162*1024 = 3238563, B = 1865412370, arrivals 199/137. -/
theorem cell9_arrivals :
    iter 199 1865412370 = 1 ∧ iter 137 16788711329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1865412370 ↔ P 16788711329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1865412370 = iter 198 16788711329 := by
  decide +kernel
/-- Cell 10 at j = 3162: u = 163 + 3162*2048 = 6475939, B = 3730140946, arrivals 138/170. -/
theorem cell10_arrivals :
    iter 138 3730140946 = 1 ∧ iter 170 33571268513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3730140946 ↔ P 33571268513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3730140946 = iter 169 33571268513 := by
  decide +kernel
/-- Cell 11 at j = 3162: u = 1187 + 3162*4096 = 12952739, B = 7460777746, arrivals 209/182. -/
theorem cell11_arrivals :
    iter 209 7460777746 = 1 ∧ iter 182 67146999713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7460777746 ↔ P 67146999713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7460777746 ≠ iter k 67146999713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3162: u = 7331 + 3162*8192 = 25910435, B = 14924410642, arrivals 156/210. -/
theorem cell12_arrivals :
    iter 156 14924410642 = 1 ∧ iter 210 134319695777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14924410642 ↔ P 134319695777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 14924410642 = iter 209 134319695777 := by
  decide +kernel
/-- Cell 13 at j = 3162: u = 3235 + 3162*16384 = 51809443, B = 29842239250, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 29842239250 = 1 ∧ iter 157 268580153249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29842239250 ↔ P 268580153249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 9474293. -/
theorem cell13_meet : iter 56 29842239250 = iter 56 268580153249 := by
  decide +kernel
/-- Cell 14 at j = 3162: u = 11427 + 3162*32768 = 103623843, B = 59687333650, arrivals 128/185. -/
theorem cell14_arrivals :
    iter 128 59687333650 = 1 ∧ iter 185 537186002849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59687333650 ↔ P 537186002849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59687333650 ≠ iter k 537186002849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3162: u = 27811 + 3162*131072 = 414477475, B = 238739025682, arrivals 141/144. -/
theorem cell16_arrivals :
    iter 141 238739025682 = 1 ∧ iter 144 2148651231137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238739025682 ↔ P 2148651231137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 238739025682 ≠ iter k 2148651231137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3162: u = 224419 + 3162*262144 = 829123747, B = 477575278354, arrivals 161/169. -/
theorem cell17_arrivals :
    iter 161 477575278354 = 1 ∧ iter 169 4298177505185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477575278354 ↔ P 4298177505185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 477575278354 = iter 168 4298177505185 := by
  decide +kernel
/-- Cell 18 at j = 3162: u = 93347 + 3162*524288 = 1657892003, B = 954945793810, arrivals 189/178. -/
theorem cell18_arrivals :
    iter 189 954945793810 = 1 ∧ iter 178 8594512144289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954945793810 ↔ P 8594512144289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 954945793810 ≠ iter k 8594512144289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3162: u = 409824419 + 3162*452984832 = 1432747863203, B = 825262769205010, arrivals 167/221. -/
theorem cell28_arrivals :
    iter 167 825262769205010 = 1 ∧ iter 221 7427364922845089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825262769205010 ↔ P 7427364922845089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 825262769205010 = iter 220 7427364922845089 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3162: [0, 7, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3642706 ≠ iter k 32784353 ∧
    iter k 466276114 ≠ iter k 4196485025 ∧
    iter k 7460777746 ≠ iter k 67146999713 ∧
    iter k 59687333650 ≠ iter k 537186002849 ∧
    iter k 238739025682 ≠ iter k 2148651231137 ∧
    iter k 954945793810 ≠ iter k 8594512144289 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3162
