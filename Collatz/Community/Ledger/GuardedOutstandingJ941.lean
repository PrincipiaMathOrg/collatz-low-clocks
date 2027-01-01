set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 941.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 941, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 941 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 941.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ941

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










/-- Cell 0 at j = 941: u = 0 + 941*2 = 1882, B = 1084114, arrivals 79/144. -/
theorem cell0_arrivals :
    iter 79 1084114 = 1 ∧ iter 144 9757025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084114 ↔ P 9757025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1084114 ≠ iter k 9757025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 941: u = 1 + 941*4 = 3765, B = 2168722, arrivals 110/99. -/
theorem cell1_arrivals :
    iter 110 2168722 = 1 ∧ iter 99 19518497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2168722 ↔ P 19518497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2168722 ≠ iter k 19518497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 941: u = 7 + 941*8 = 7535, B = 4340242, arrivals 176/165. -/
theorem cell2_arrivals :
    iter 176 4340242 = 1 ∧ iter 165 39062177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4340242 ↔ P 39062177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4340242 ≠ iter k 39062177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 941: u = 11 + 941*16 = 15067, B = 8678674, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 8678674 = 1 ∧ iter 147 78108065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8678674 ↔ P 78108065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 1043795. -/
theorem cell3_meet : iter 30 8678674 = iter 30 78108065 := by
  decide +kernel
/-- Cell 4 at j = 941: u = 19 + 941*32 = 30131, B = 17355538, arrivals 83/102. -/
theorem cell4_arrivals :
    iter 83 17355538 = 1 ∧ iter 102 156199841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17355538 ↔ P 156199841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17355538 ≠ iter k 156199841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 941: u = 3 + 941*64 = 60227, B = 34690834, arrivals 225/187. -/
theorem cell5_arrivals :
    iter 225 34690834 = 1 ∧ iter 187 312217505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34690834 ↔ P 312217505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 224, value 2. -/
theorem cell5_meet : iter 224 34690834 = iter 224 312217505 := by
  decide +kernel
/-- Cell 6 at j = 941: u = 99 + 941*128 = 120547, B = 69435154, arrivals 123/180. -/
theorem cell6_arrivals :
    iter 123 69435154 = 1 ∧ iter 180 624916385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69435154 ↔ P 624916385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 69435154 ≠ iter k 624916385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 941: u = 35 + 941*256 = 240931, B = 138776338, arrivals 143/105. -/
theorem cell7_arrivals :
    iter 143 138776338 = 1 ∧ iter 105 1248987041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138776338 ↔ P 1248987041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 138776338 = iter 142 1248987041 := by
  decide +kernel
/-- Cell 8 at j = 941: u = 419 + 941*512 = 482211, B = 277753618, arrivals 144/152. -/
theorem cell8_arrivals :
    iter 144 277753618 = 1 ∧ iter 152 2499782561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277753618 ↔ P 2499782561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 277753618 = iter 151 2499782561 := by
  decide +kernel
/-- Cell 9 at j = 941: u = 675 + 941*1024 = 964259, B = 555413266, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 555413266 = 1 ∧ iter 156 4998719393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555413266 ↔ P 4998719393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 1174223. -/
theorem cell9_meet : iter 39 555413266 = iter 39 4998719393 := by
  decide +kernel
/-- Cell 10 at j = 941: u = 163 + 941*2048 = 1927331, B = 1110142738, arrivals 184/211. -/
theorem cell10_arrivals :
    iter 184 1110142738 = 1 ∧ iter 211 9991284641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110142738 ↔ P 9991284641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1110142738 ≠ iter k 9991284641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 941: u = 1187 + 941*4096 = 3855523, B = 2220781330, arrivals 109/128. -/
theorem cell11_arrivals :
    iter 109 2220781330 = 1 ∧ iter 128 19987031969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2220781330 ↔ P 19987031969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2220781330 ≠ iter k 19987031969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 941: u = 7331 + 941*8192 = 7716003, B = 4444417810, arrivals 186/156. -/
theorem cell12_arrivals :
    iter 186 4444417810 = 1 ∧ iter 156 39999760289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4444417810 ↔ P 39999760289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 4444417810 = iter 185 39999760289 := by
  decide +kernel
/-- Cell 13 at j = 941: u = 3235 + 941*16384 = 15420579, B = 8882253586, arrivals 130/195. -/
theorem cell13_arrivals :
    iter 130 8882253586 = 1 ∧ iter 195 79940282273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8882253586 ↔ P 79940282273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8882253586 ≠ iter k 79940282273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 941: u = 11427 + 941*32768 = 30846115, B = 17767362322, arrivals 242/169. -/
theorem cell14_arrivals :
    iter 242 17767362322 = 1 ∧ iter 169 159906260897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17767362322 ↔ P 159906260897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17767362322 ≠ iter k 159906260897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 941: u = 27811 + 941*131072 = 123366563, B = 71059140370, arrivals 244/114. -/
theorem cell16_arrivals :
    iter 244 71059140370 = 1 ∧ iter 114 639532263329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71059140370 ↔ P 639532263329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 71059140370 = iter 243 639532263329 := by
  decide +kernel
/-- Cell 17 at j = 941: u = 224419 + 941*262144 = 246901923, B = 142215507730, arrivals 134/153. -/
theorem cell17_arrivals :
    iter 134 142215507730 = 1 ∧ iter 153 1279939569569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142215507730 ↔ P 1279939569569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 142215507730 ≠ iter k 1279939569569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 941: u = 93347 + 941*524288 = 493448355, B = 284226252562, arrivals 116/276. -/
theorem cell18_arrivals :
    iter 116 284226252562 = 1 ∧ iter 276 2558036273057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284226252562 ↔ P 2558036273057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 275, value 2. -/
theorem cell18_meet : iter 275 284226252562 = iter 275 2558036273057 := by
  decide +kernel
/-- Cell 28 at j = 941: u = 409824419 + 941*452984832 = 426668551331, B = 245761085566738, arrivals 186/243. -/
theorem cell28_arrivals :
    iter 186 245761085566738 = 1 ∧ iter 243 2211849770100641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245761085566738 ↔ P 2211849770100641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 245761085566738 ≠ iter k 2211849770100641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 941: [0, 1, 2, 4, 6, 10, 11, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1084114 ≠ iter k 9757025 ∧
    iter k 2168722 ≠ iter k 19518497 ∧
    iter k 4340242 ≠ iter k 39062177 ∧
    iter k 17355538 ≠ iter k 156199841 ∧
    iter k 69435154 ≠ iter k 624916385 ∧
    iter k 1110142738 ≠ iter k 9991284641 ∧
    iter k 2220781330 ≠ iter k 19987031969 ∧
    iter k 8882253586 ≠ iter k 79940282273 ∧
    iter k 17767362322 ≠ iter k 159906260897 ∧
    iter k 142215507730 ≠ iter k 1279939569569 ∧
    iter k 245761085566738 ≠ iter k 2211849770100641 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ941
