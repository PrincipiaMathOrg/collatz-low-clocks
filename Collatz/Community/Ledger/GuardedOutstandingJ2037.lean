set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2037.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2037, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2037 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2037.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2037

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










/-- Cell 0 at j = 2037: u = 0 + 2037*2 = 4074, B = 2346706, arrivals 69/88. -/
theorem cell0_arrivals :
    iter 69 2346706 = 1 ∧ iter 88 21120353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2346706 ↔ P 21120353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2346706 ≠ iter k 21120353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2037: u = 1 + 2037*4 = 8149, B = 4693906, arrivals 70/146. -/
theorem cell1_arrivals :
    iter 70 4693906 = 1 ∧ iter 146 42245153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4693906 ↔ P 42245153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4693906 = iter 145 42245153 := by
  decide +kernel
/-- Cell 2 at j = 2037: u = 7 + 2037*8 = 16303, B = 9390610, arrivals 128/136. -/
theorem cell2_arrivals :
    iter 128 9390610 = 1 ∧ iter 136 84515489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9390610 ↔ P 84515489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 9390610 = iter 135 84515489 := by
  decide +kernel
/-- Cell 3 at j = 2037: u = 11 + 2037*16 = 32603, B = 18779410, arrivals 194/156. -/
theorem cell3_arrivals :
    iter 194 18779410 = 1 ∧ iter 156 169014689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18779410 ↔ P 169014689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 18779410 = iter 193 169014689 := by
  decide +kernel
/-- Cell 4 at j = 2037: u = 19 + 2037*32 = 65203, B = 37557010, arrivals 157/233. -/
theorem cell4_arrivals :
    iter 157 37557010 = 1 ∧ iter 233 338013089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37557010 ↔ P 338013089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 232, value 2. -/
theorem cell4_meet : iter 232 37557010 = iter 232 338013089 := by
  decide +kernel
/-- Cell 5 at j = 2037: u = 3 + 2037*64 = 130371, B = 75093778, arrivals 139/196. -/
theorem cell5_arrivals :
    iter 139 75093778 = 1 ∧ iter 196 675844001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75093778 ↔ P 675844001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75093778 ≠ iter k 675844001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2037: u = 99 + 2037*128 = 260835, B = 150241042, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 150241042 = 1 ∧ iter 159 1352169377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150241042 ↔ P 1352169377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 4517417. -/
theorem cell6_meet : iter 32 150241042 = iter 32 1352169377 := by
  decide +kernel
/-- Cell 7 at j = 2037: u = 35 + 2037*256 = 521507, B = 300388114, arrivals 179/122. -/
theorem cell7_arrivals :
    iter 179 300388114 = 1 ∧ iter 122 2703493025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300388114 ↔ P 2703493025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 300388114 ≠ iter k 2703493025 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2037: u = 419 + 2037*512 = 1043363, B = 600977170, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 600977170 = 1 ∧ iter 77 5408794529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600977170 ↔ P 5408794529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 38073530. -/
theorem cell8_meet : iter 23 600977170 = iter 23 5408794529 := by
  decide +kernel
/-- Cell 9 at j = 2037: u = 675 + 2037*1024 = 2086563, B = 1201860370, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1201860370 = 1 ∧ iter 135 10816743329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201860370 ↔ P 10816743329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 57105830. -/
theorem cell9_meet : iter 25 1201860370 = iter 25 10816743329 := by
  decide +kernel
/-- Cell 10 at j = 2037: u = 163 + 2037*2048 = 4171939, B = 2403036946, arrivals 174/231. -/
theorem cell10_arrivals :
    iter 174 2403036946 = 1 ∧ iter 231 21627332513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2403036946 ↔ P 21627332513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2403036946 ≠ iter k 21627332513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2037: u = 1187 + 2037*4096 = 8344739, B = 4806569746, arrivals 194/99. -/
theorem cell11_arrivals :
    iter 194 4806569746 = 1 ∧ iter 99 43259127713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4806569746 ↔ P 43259127713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4806569746 ≠ iter k 43259127713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2037: u = 7331 + 2037*8192 = 16694435, B = 9615994642, arrivals 138/138. -/
theorem cell12_arrivals :
    iter 138 9615994642 = 1 ∧ iter 138 86543951777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9615994642 ↔ P 86543951777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 29045. -/
theorem cell12_meet : iter 96 9615994642 = iter 96 86543951777 := by
  decide +kernel
/-- Cell 13 at j = 2037: u = 3235 + 2037*16384 = 33377443, B = 19225407250, arrivals 147/128. -/
theorem cell13_arrivals :
    iter 147 19225407250 = 1 ∧ iter 128 173028665249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19225407250 ↔ P 173028665249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19225407250 ≠ iter k 173028665249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2037: u = 11427 + 2037*32768 = 66759843, B = 38453669650, arrivals 159/178. -/
theorem cell14_arrivals :
    iter 159 38453669650 = 1 ∧ iter 178 346083026849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38453669650 ↔ P 346083026849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38453669650 ≠ iter k 346083026849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2037: u = 27811 + 2037*131072 = 267021475, B = 153804369682, arrivals 142/199. -/
theorem cell16_arrivals :
    iter 142 153804369682 = 1 ∧ iter 199 1384239327137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153804369682 ↔ P 1384239327137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 153804369682 ≠ iter k 1384239327137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2037: u = 224419 + 2037*262144 = 534211747, B = 307705966354, arrivals 124/151. -/
theorem cell17_arrivals :
    iter 124 307705966354 = 1 ∧ iter 151 2769353697185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307705966354 ↔ P 2769353697185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 307705966354 ≠ iter k 2769353697185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2037: u = 93347 + 2037*524288 = 1068068003, B = 615207169810, arrivals 120/190. -/
theorem cell18_arrivals :
    iter 120 615207169810 = 1 ∧ iter 190 5536864528289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615207169810 ↔ P 5536864528289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 615207169810 = iter 189 5536864528289 := by
  decide +kernel
/-- Cell 28 at j = 2037: u = 409824419 + 2037*452984832 = 923139927203, B = 531728598069010, arrivals 222/233. -/
theorem cell28_arrivals :
    iter 222 531728598069010 = 1 ∧ iter 233 4785557382621089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531728598069010 ↔ P 4785557382621089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 531728598069010 ≠ iter k 4785557382621089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2037: [0, 5, 7, 10, 11, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2346706 ≠ iter k 21120353 ∧
    iter k 75093778 ≠ iter k 675844001 ∧
    iter k 300388114 ≠ iter k 2703493025 ∧
    iter k 2403036946 ≠ iter k 21627332513 ∧
    iter k 4806569746 ≠ iter k 43259127713 ∧
    iter k 19225407250 ≠ iter k 173028665249 ∧
    iter k 38453669650 ≠ iter k 346083026849 ∧
    iter k 153804369682 ≠ iter k 1384239327137 ∧
    iter k 307705966354 ≠ iter k 2769353697185 ∧
    iter k 531728598069010 ≠ iter k 4785557382621089 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2037
