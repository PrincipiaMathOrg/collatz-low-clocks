set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3958.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3958, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3958 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3958.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3958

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










/-- Cell 0 at j = 3958: u = 0 + 3958*2 = 7916, B = 4559698, arrivals 146/141. -/
theorem cell0_arrivals :
    iter 146 4559698 = 1 ∧ iter 141 41037281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4559698 ↔ P 41037281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4559698 ≠ iter k 41037281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3958: u = 1 + 3958*4 = 15833, B = 9119890, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9119890 = 1 ∧ iter 147 82079009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9119890 ↔ P 82079009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 1540721. -/
theorem cell1_meet : iter 20 9119890 = iter 20 82079009 := by
  decide +kernel
/-- Cell 2 at j = 3958: u = 7 + 3958*8 = 31671, B = 18242578, arrivals 94/129. -/
theorem cell2_arrivals :
    iter 94 18242578 = 1 ∧ iter 129 164183201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18242578 ↔ P 164183201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18242578 ≠ iter k 164183201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3958: u = 11 + 3958*16 = 63339, B = 36483346, arrivals 95/130. -/
theorem cell3_arrivals :
    iter 95 36483346 = 1 ∧ iter 130 328350113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36483346 ↔ P 328350113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36483346 ≠ iter k 328350113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3958: u = 19 + 3958*32 = 126675, B = 72964882, arrivals 112/131. -/
theorem cell4_arrivals :
    iter 112 72964882 = 1 ∧ iter 131 656683937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72964882 ↔ P 656683937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72964882 ≠ iter k 656683937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3958: u = 3 + 3958*64 = 253315, B = 145909522, arrivals 94/151. -/
theorem cell5_arrivals :
    iter 94 145909522 = 1 ∧ iter 151 1313185697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145909522 ↔ P 1313185697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145909522 ≠ iter k 1313185697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3958: u = 99 + 3958*128 = 506723, B = 291872530, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 291872530 = 1 ∧ iter 133 2626852769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291872530 ↔ P 2626852769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 173549. -/
theorem cell6_meet : iter 44 291872530 = iter 44 2626852769 := by
  decide +kernel
/-- Cell 7 at j = 3958: u = 35 + 3958*256 = 1013283, B = 583651090, arrivals 153/172. -/
theorem cell7_arrivals :
    iter 153 583651090 = 1 ∧ iter 172 5252859809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583651090 ↔ P 5252859809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 583651090 ≠ iter k 5252859809 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3958: u = 419 + 3958*512 = 2026915, B = 1167503122, arrivals 97/149. -/
theorem cell8_arrivals :
    iter 97 1167503122 = 1 ∧ iter 149 10507528097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167503122 ↔ P 10507528097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 1167503122 = iter 148 10507528097 := by
  decide +kernel
/-- Cell 9 at j = 3958: u = 675 + 3958*1024 = 4053667, B = 2334912274, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2334912274 = 1 ∧ iter 136 21014210465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2334912274 ↔ P 21014210465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 3335789. -/
theorem cell9_meet : iter 57 2334912274 = iter 57 21014210465 := by
  decide +kernel
/-- Cell 10 at j = 3958: u = 163 + 3958*2048 = 8106147, B = 4669140754, arrivals 67/183. -/
theorem cell10_arrivals :
    iter 67 4669140754 = 1 ∧ iter 183 42022266785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4669140754 ↔ P 42022266785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4669140754 = iter 182 42022266785 := by
  decide +kernel
/-- Cell 11 at j = 3958: u = 1187 + 3958*4096 = 16213155, B = 9338777362, arrivals 138/241. -/
theorem cell11_arrivals :
    iter 138 9338777362 = 1 ∧ iter 241 84048996257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9338777362 ↔ P 84048996257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9338777362 ≠ iter k 84048996257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3958: u = 7331 + 3958*8192 = 32431267, B = 18680409874, arrivals 158/139. -/
theorem cell12_arrivals :
    iter 158 18680409874 = 1 ∧ iter 139 168123688865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18680409874 ↔ P 168123688865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18680409874 ≠ iter k 168123688865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3958: u = 3235 + 3958*16384 = 64851107, B = 37354237714, arrivals 140/154. -/
theorem cell13_arrivals :
    iter 140 37354237714 = 1 ∧ iter 154 336188139425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37354237714 ↔ P 336188139425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 37354237714 = iter 153 336188139425 := by
  decide +kernel
/-- Cell 14 at j = 3958: u = 11427 + 3958*32768 = 129707171, B = 74711330578, arrivals 171/217. -/
theorem cell14_arrivals :
    iter 171 74711330578 = 1 ∧ iter 217 672401975201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74711330578 ↔ P 672401975201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 74711330578 = iter 216 672401975201 := by
  decide +kernel
/-- Cell 16 at j = 3958: u = 27811 + 3958*131072 = 518810787, B = 298835013394, arrivals 189/181. -/
theorem cell16_arrivals :
    iter 189 298835013394 = 1 ∧ iter 181 2689515120545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298835013394 ↔ P 2689515120545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 298835013394 = iter 188 2689515120545 := by
  decide +kernel
/-- Cell 17 at j = 3958: u = 224419 + 3958*262144 = 1037790371, B = 597767253778, arrivals 163/144. -/
theorem cell17_arrivals :
    iter 163 597767253778 = 1 ∧ iter 144 5379905284001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597767253778 ↔ P 5379905284001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 597767253778 ≠ iter k 5379905284001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3958: u = 93347 + 3958*524288 = 2075225251, B = 1195329744658, arrivals 159/126. -/
theorem cell18_arrivals :
    iter 159 1195329744658 = 1 ∧ iter 126 10757967701921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195329744658 ↔ P 10757967701921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1195329744658 ≠ iter k 10757967701921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3958: u = 409824419 + 3958*452984832 = 1793323789475, B = 1032954502737682, arrivals 272/280. -/
theorem cell28_arrivals :
    iter 272 1032954502737682 = 1 ∧ iter 280 9296590524639137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032954502737682 ↔ P 9296590524639137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 1032954502737682 = iter 279 9296590524639137 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3958: [0, 2, 3, 4, 5, 7, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4559698 ≠ iter k 41037281 ∧
    iter k 18242578 ≠ iter k 164183201 ∧
    iter k 36483346 ≠ iter k 328350113 ∧
    iter k 72964882 ≠ iter k 656683937 ∧
    iter k 145909522 ≠ iter k 1313185697 ∧
    iter k 583651090 ≠ iter k 5252859809 ∧
    iter k 9338777362 ≠ iter k 84048996257 ∧
    iter k 18680409874 ≠ iter k 168123688865 ∧
    iter k 597767253778 ≠ iter k 5379905284001 ∧
    iter k 1195329744658 ≠ iter k 10757967701921 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3958
