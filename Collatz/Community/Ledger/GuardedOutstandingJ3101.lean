set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3101.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3101, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3101 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3101.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3101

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










/-- Cell 0 at j = 3101: u = 0 + 3101*2 = 6202, B = 3572434, arrivals 125/98. -/
theorem cell0_arrivals :
    iter 125 3572434 = 1 ∧ iter 98 32151905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3572434 ↔ P 32151905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3572434 ≠ iter k 32151905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3101: u = 1 + 3101*4 = 12405, B = 7145362, arrivals 126/99. -/
theorem cell1_arrivals :
    iter 126 7145362 = 1 ∧ iter 99 64308257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7145362 ↔ P 64308257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7145362 ≠ iter k 64308257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3101: u = 7 + 3101*8 = 24815, B = 14293522, arrivals 192/165. -/
theorem cell2_arrivals :
    iter 192 14293522 = 1 ∧ iter 165 128641697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14293522 ↔ P 128641697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14293522 ≠ iter k 128641697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3101: u = 11 + 3101*16 = 49627, B = 28585234, arrivals 109/128. -/
theorem cell3_arrivals :
    iter 109 28585234 = 1 ∧ iter 128 257267105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28585234 ↔ P 257267105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28585234 ≠ iter k 257267105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3101: u = 19 + 3101*32 = 99251, B = 57168658, arrivals 102/175. -/
theorem cell4_arrivals :
    iter 102 57168658 = 1 ∧ iter 175 514517921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57168658 ↔ P 514517921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57168658 ≠ iter k 514517921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3101: u = 3 + 3101*64 = 198467, B = 114317074, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 114317074 = 1 ∧ iter 176 1028853665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114317074 ↔ P 1028853665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 5580947. -/
theorem cell5_meet : iter 63 114317074 = iter 63 1028853665 := by
  decide +kernel
/-- Cell 6 at j = 3101: u = 99 + 3101*128 = 397027, B = 228687634, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 228687634 = 1 ∧ iter 131 2058188705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228687634 ↔ P 2058188705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 407936. -/
theorem cell6_meet : iter 44 228687634 = iter 44 2058188705 := by
  decide +kernel
/-- Cell 7 at j = 3101: u = 35 + 3101*256 = 793891, B = 457281298, arrivals 140/105. -/
theorem cell7_arrivals :
    iter 140 457281298 = 1 ∧ iter 105 4115531681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457281298 ↔ P 4115531681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 457281298 ≠ iter k 4115531681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3101: u = 419 + 3101*512 = 1588131, B = 914763538, arrivals 217/106. -/
theorem cell8_arrivals :
    iter 217 914763538 = 1 ∧ iter 106 8232871841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914763538 ↔ P 8232871841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 914763538 ≠ iter k 8232871841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3101: u = 675 + 3101*1024 = 3176099, B = 1829433106, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1829433106 = 1 ∧ iter 115 16464897953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1829433106 ↔ P 16464897953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 5506913. -/
theorem cell9_meet : iter 48 1829433106 = iter 48 16464897953 := by
  decide +kernel
/-- Cell 10 at j = 3101: u = 163 + 3101*2048 = 6351011, B = 3658182418, arrivals 143/219. -/
theorem cell10_arrivals :
    iter 143 3658182418 = 1 ∧ iter 219 32923641761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3658182418 ↔ P 32923641761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3658182418 = iter 218 32923641761 := by
  decide +kernel
/-- Cell 11 at j = 3101: u = 1187 + 3101*4096 = 12702883, B = 7316860690, arrivals 201/144. -/
theorem cell11_arrivals :
    iter 201 7316860690 = 1 ∧ iter 144 65851746209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7316860690 ↔ P 65851746209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7316860690 ≠ iter k 65851746209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3101: u = 7331 + 3101*8192 = 25410723, B = 14636576530, arrivals 202/164. -/
theorem cell12_arrivals :
    iter 202 14636576530 = 1 ∧ iter 164 131729188769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14636576530 ↔ P 131729188769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14636576530 = iter 201 131729188769 := by
  decide +kernel
/-- Cell 13 at j = 3101: u = 3235 + 3101*16384 = 50810019, B = 29266571026, arrivals 127/111. -/
theorem cell13_arrivals :
    iter 127 29266571026 = 1 ∧ iter 111 263399139233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29266571026 ↔ P 263399139233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 29266571026 = iter 126 263399139233 := by
  decide +kernel
/-- Cell 14 at j = 3101: u = 11427 + 3101*32768 = 101624995, B = 58535997202, arrivals 177/166. -/
theorem cell14_arrivals :
    iter 177 58535997202 = 1 ∧ iter 166 526823974817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58535997202 ↔ P 526823974817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58535997202 ≠ iter k 526823974817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3101: u = 27811 + 3101*131072 = 406482083, B = 234133679890, arrivals 149/168. -/
theorem cell16_arrivals :
    iter 149 234133679890 = 1 ∧ iter 168 2107203119009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234133679890 ↔ P 2107203119009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 234133679890 ≠ iter k 2107203119009 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3101: u = 224419 + 3101*262144 = 813132963, B = 468364586770, arrivals 131/169. -/
theorem cell17_arrivals :
    iter 131 468364586770 = 1 ∧ iter 169 4215281280929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468364586770 ↔ P 4215281280929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 468364586770 = iter 168 4215281280929 := by
  decide +kernel
/-- Cell 18 at j = 3101: u = 93347 + 3101*524288 = 1625910435, B = 936524410642, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 936524410642 = 1 ∧ iter 170 8428719695777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936524410642 ↔ P 8428719695777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 132, value 47843. -/
theorem cell18_meet : iter 132 936524410642 = iter 132 8428719695777 := by
  decide +kernel
/-- Cell 28 at j = 3101: u = 409824419 + 3101*452984832 = 1405115788451, B = 809346694147858, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 809346694147858 = 1 ∧ iter 175 7284120247330721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809346694147858 ↔ P 7284120247330721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 3810976814. -/
theorem cell28_meet : iter 70 809346694147858 = iter 70 7284120247330721 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3101: [0, 1, 2, 3, 4, 7, 8, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3572434 ≠ iter k 32151905 ∧
    iter k 7145362 ≠ iter k 64308257 ∧
    iter k 14293522 ≠ iter k 128641697 ∧
    iter k 28585234 ≠ iter k 257267105 ∧
    iter k 57168658 ≠ iter k 514517921 ∧
    iter k 457281298 ≠ iter k 4115531681 ∧
    iter k 914763538 ≠ iter k 8232871841 ∧
    iter k 7316860690 ≠ iter k 65851746209 ∧
    iter k 58535997202 ≠ iter k 526823974817 ∧
    iter k 234133679890 ≠ iter k 2107203119009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3101
