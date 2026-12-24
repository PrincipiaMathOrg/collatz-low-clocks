set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2040.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2040, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2040 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2040.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2040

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










/-- Cell 0 at j = 2040: u = 0 + 2040*2 = 4080, B = 2350162, arrivals 88/88. -/
theorem cell0_arrivals :
    iter 88 2350162 = 1 ∧ iter 88 21151457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2350162 ↔ P 21151457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 141329. -/
theorem cell0_meet : iter 31 2350162 = iter 31 21151457 := by
  decide +kernel
/-- Cell 1 at j = 2040: u = 1 + 2040*4 = 8161, B = 4700818, arrivals 127/135. -/
theorem cell1_arrivals :
    iter 127 4700818 = 1 ∧ iter 135 42307361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4700818 ↔ P 42307361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4700818 = iter 134 42307361 := by
  decide +kernel
/-- Cell 2 at j = 2040: u = 7 + 2040*8 = 16327, B = 9404434, arrivals 212/193. -/
theorem cell2_arrivals :
    iter 212 9404434 = 1 ∧ iter 193 84639905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9404434 ↔ P 84639905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9404434 ≠ iter k 84639905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2040: u = 11 + 2040*16 = 32651, B = 18807058, arrivals 118/194. -/
theorem cell3_arrivals :
    iter 118 18807058 = 1 ∧ iter 194 169263521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18807058 ↔ P 169263521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 18807058 = iter 193 169263521 := by
  decide +kernel
/-- Cell 4 at j = 2040: u = 19 + 2040*32 = 65299, B = 37612306, arrivals 195/195. -/
theorem cell4_arrivals :
    iter 195 37612306 = 1 ∧ iter 195 338510753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37612306 ↔ P 338510753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 2382842. -/
theorem cell4_meet : iter 23 37612306 = iter 23 338510753 := by
  decide +kernel
/-- Cell 5 at j = 2040: u = 3 + 2040*64 = 130563, B = 75204370, arrivals 150/93. -/
theorem cell5_arrivals :
    iter 150 75204370 = 1 ∧ iter 93 676839329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75204370 ↔ P 676839329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75204370 ≠ iter k 676839329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2040: u = 99 + 2040*128 = 261219, B = 150462226, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 150462226 = 1 ∧ iter 124 1354160033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150462226 ↔ P 1354160033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 100649. -/
theorem cell6_meet : iter 47 150462226 = iter 47 1354160033 := by
  decide +kernel
/-- Cell 7 at j = 2040: u = 35 + 2040*256 = 522275, B = 300830482, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 300830482 = 1 ∧ iter 179 2707474337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300830482 ↔ P 2707474337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30117017. -/
theorem cell7_meet : iter 16 300830482 = iter 16 2707474337 := by
  decide +kernel
/-- Cell 8 at j = 2040: u = 419 + 2040*512 = 1044899, B = 601861906, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 601861906 = 1 ∧ iter 96 5416757153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601861906 ↔ P 5416757153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 45190613. -/
theorem cell8_meet : iter 18 601861906 = iter 18 5416757153 := by
  decide +kernel
/-- Cell 9 at j = 2040: u = 675 + 2040*1024 = 2089635, B = 1203629842, arrivals 97/154. -/
theorem cell9_arrivals :
    iter 97 1203629842 = 1 ∧ iter 154 10832668577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203629842 ↔ P 10832668577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1203629842 ≠ iter k 10832668577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2040: u = 163 + 2040*2048 = 4178083, B = 2406575890, arrivals 155/144. -/
theorem cell10_arrivals :
    iter 155 2406575890 = 1 ∧ iter 144 21659183009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2406575890 ↔ P 21659183009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2406575890 ≠ iter k 21659183009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2040: u = 1187 + 2040*4096 = 8357027, B = 4813647634, arrivals 148/183. -/
theorem cell11_arrivals :
    iter 148 4813647634 = 1 ∧ iter 183 43322828705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4813647634 ↔ P 43322828705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4813647634 ≠ iter k 43322828705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2040: u = 7331 + 2040*8192 = 16719011, B = 9630150418, arrivals 184/130. -/
theorem cell12_arrivals :
    iter 184 9630150418 = 1 ∧ iter 130 86671353761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9630150418 ↔ P 86671353761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9630150418 = iter 183 86671353761 := by
  decide +kernel
/-- Cell 13 at j = 2040: u = 3235 + 2040*16384 = 33426595, B = 19253718802, arrivals 101/185. -/
theorem cell13_arrivals :
    iter 101 19253718802 = 1 ∧ iter 185 173283469217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19253718802 ↔ P 173283469217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 19253718802 = iter 184 173283469217 := by
  decide +kernel
/-- Cell 14 at j = 2040: u = 11427 + 2040*32768 = 66858147, B = 38510292754, arrivals 205/148. -/
theorem cell14_arrivals :
    iter 205 38510292754 = 1 ∧ iter 148 346592634785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38510292754 ↔ P 346592634785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38510292754 ≠ iter k 346592634785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2040: u = 27811 + 2040*131072 = 267414691, B = 154030862098, arrivals 188/161. -/
theorem cell16_arrivals :
    iter 188 154030862098 = 1 ∧ iter 161 1386277758881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154030862098 ↔ P 1386277758881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 154030862098 ≠ iter k 1386277758881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2040: u = 224419 + 2040*262144 = 534998179, B = 308158951186, arrivals 181/181. -/
theorem cell17_arrivals :
    iter 181 308158951186 = 1 ∧ iter 181 2773430560673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308158951186 ↔ P 2773430560673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 10870454. -/
theorem cell17_meet : iter 56 308158951186 = iter 56 2773430560673 := by
  decide +kernel
/-- Cell 18 at j = 2040: u = 93347 + 2040*524288 = 1069640867, B = 616113139474, arrivals 163/152. -/
theorem cell18_arrivals :
    iter 163 616113139474 = 1 ∧ iter 152 5545018255265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616113139474 ↔ P 5545018255265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 616113139474 ≠ iter k 5545018255265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2040: u = 409824419 + 2040*452984832 = 924498881699, B = 532511355858706, arrivals 195/157. -/
theorem cell28_arrivals :
    iter 195 532511355858706 = 1 ∧ iter 157 4792602202728353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532511355858706 ↔ P 4792602202728353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 532511355858706 = iter 194 4792602202728353 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2040: [2, 5, 9, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9404434 ≠ iter k 84639905 ∧
    iter k 75204370 ≠ iter k 676839329 ∧
    iter k 1203629842 ≠ iter k 10832668577 ∧
    iter k 2406575890 ≠ iter k 21659183009 ∧
    iter k 4813647634 ≠ iter k 43322828705 ∧
    iter k 38510292754 ≠ iter k 346592634785 ∧
    iter k 154030862098 ≠ iter k 1386277758881 ∧
    iter k 616113139474 ≠ iter k 5545018255265 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2040
