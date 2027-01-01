set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2876.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2876, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2876 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2876.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2876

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










/-- Cell 0 at j = 2876: u = 0 + 2876*2 = 5752, B = 3313234, arrivals 125/163. -/
theorem cell0_arrivals :
    iter 125 3313234 = 1 ∧ iter 163 29819105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3313234 ↔ P 29819105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3313234 = iter 162 29819105 := by
  decide +kernel
/-- Cell 1 at j = 2876: u = 1 + 2876*4 = 11505, B = 6626962, arrivals 53/137. -/
theorem cell1_arrivals :
    iter 53 6626962 = 1 ∧ iter 137 59642657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6626962 ↔ P 59642657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6626962 = iter 136 59642657 := by
  decide +kernel
/-- Cell 2 at j = 2876: u = 7 + 2876*8 = 23015, B = 13256722, arrivals 157/100. -/
theorem cell2_arrivals :
    iter 157 13256722 = 1 ∧ iter 100 119310497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13256722 ↔ P 119310497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13256722 ≠ iter k 119310497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2876: u = 11 + 2876*16 = 46027, B = 26511634, arrivals 296/185. -/
theorem cell3_arrivals :
    iter 296 26511634 = 1 ∧ iter 185 238604705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26511634 ↔ P 238604705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26511634 ≠ iter k 238604705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2876: u = 19 + 2876*32 = 92051, B = 53021458, arrivals 205/159. -/
theorem cell4_arrivals :
    iter 205 53021458 = 1 ∧ iter 159 477193121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53021458 ↔ P 477193121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 53021458 = iter 204 477193121 := by
  decide +kernel
/-- Cell 5 at j = 2876: u = 3 + 2876*64 = 184067, B = 106022674, arrivals 160/130. -/
theorem cell5_arrivals :
    iter 160 106022674 = 1 ∧ iter 130 954204065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106022674 ↔ P 954204065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 106022674 = iter 159 954204065 := by
  decide +kernel
/-- Cell 6 at j = 2876: u = 99 + 2876*128 = 368227, B = 212098834, arrivals 199/253. -/
theorem cell6_arrivals :
    iter 199 212098834 = 1 ∧ iter 253 1908889505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212098834 ↔ P 1908889505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 252, value 2. -/
theorem cell6_meet : iter 252 212098834 = iter 252 1908889505 := by
  decide +kernel
/-- Cell 7 at j = 2876: u = 35 + 2876*256 = 736291, B = 424103698, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 424103698 = 1 ∧ iter 132 3816933281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424103698 ↔ P 3816933281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42458258. -/
theorem cell7_meet : iter 16 424103698 = iter 16 3816933281 := by
  decide +kernel
/-- Cell 8 at j = 2876: u = 419 + 2876*512 = 1472931, B = 848408338, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 848408338 = 1 ∧ iter 106 7635675041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848408338 ↔ P 7635675041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 8958161. -/
theorem cell8_meet : iter 24 848408338 = iter 24 7635675041 := by
  decide +kernel
/-- Cell 9 at j = 2876: u = 675 + 2876*1024 = 2945699, B = 1696722706, arrivals 126/137. -/
theorem cell9_arrivals :
    iter 126 1696722706 = 1 ∧ iter 137 15270504353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1696722706 ↔ P 15270504353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1696722706 ≠ iter k 15270504353 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2876: u = 163 + 2876*2048 = 5890211, B = 3392761618, arrivals 62/135. -/
theorem cell10_arrivals :
    iter 62 3392761618 = 1 ∧ iter 135 30534854561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3392761618 ↔ P 30534854561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3392761618 ≠ iter k 30534854561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2876: u = 1187 + 2876*4096 = 11781283, B = 6786019090, arrivals 193/193. -/
theorem cell11_arrivals :
    iter 193 6786019090 = 1 ∧ iter 193 61074171809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6786019090 ↔ P 61074171809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 53739083. -/
theorem cell11_meet : iter 26 6786019090 = iter 26 61074171809 := by
  decide +kernel
/-- Cell 12 at j = 2876: u = 7331 + 2876*8192 = 23567523, B = 13574893330, arrivals 167/175. -/
theorem cell12_arrivals :
    iter 167 13574893330 = 1 ∧ iter 175 122174039969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13574893330 ↔ P 122174039969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13574893330 = iter 174 122174039969 := by
  decide +kernel
/-- Cell 13 at j = 2876: u = 3235 + 2876*16384 = 47123619, B = 27143204626, arrivals 138/190. -/
theorem cell13_arrivals :
    iter 138 27143204626 = 1 ∧ iter 190 244288841633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27143204626 ↔ P 244288841633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 27143204626 = iter 189 244288841633 := by
  decide +kernel
/-- Cell 14 at j = 2876: u = 11427 + 2876*32768 = 94252195, B = 54289264402, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 54289264402 = 1 ∧ iter 158 488603379617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54289264402 ↔ P 488603379617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 362746235. -/
theorem cell14_meet : iter 31 54289264402 = iter 31 488603379617 := by
  decide +kernel
/-- Cell 16 at j = 2876: u = 27811 + 2876*131072 = 376990883, B = 217146748690, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 217146748690 = 1 ∧ iter 209 1954320738209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217146748690 ↔ P 1954320738209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 2941422599. -/
theorem cell16_meet : iter 49 217146748690 = iter 49 1954320738209 := by
  decide +kernel
/-- Cell 17 at j = 2876: u = 224419 + 2876*262144 = 754150563, B = 434390724370, arrivals 134/264. -/
theorem cell17_arrivals :
    iter 134 434390724370 = 1 ∧ iter 264 3909516519329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434390724370 ↔ P 3909516519329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 434390724370 = iter 263 3909516519329 := by
  decide +kernel
/-- Cell 18 at j = 2876: u = 93347 + 2876*524288 = 1507945635, B = 868576685842, arrivals 146/211. -/
theorem cell18_arrivals :
    iter 146 868576685842 = 1 ∧ iter 211 7817190172577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868576685842 ↔ P 7817190172577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 868576685842 ≠ iter k 7817190172577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2876: u = 409824419 + 2876*452984832 = 1303194201251, B = 750639859920658, arrivals 186/216. -/
theorem cell28_arrivals :
    iter 186 750639859920658 = 1 ∧ iter 216 6755758739285921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750639859920658 ↔ P 6755758739285921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 750639859920658 = iter 215 6755758739285921 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2876: [2, 3, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13256722 ≠ iter k 119310497 ∧
    iter k 26511634 ≠ iter k 238604705 ∧
    iter k 1696722706 ≠ iter k 15270504353 ∧
    iter k 3392761618 ≠ iter k 30534854561 ∧
    iter k 868576685842 ≠ iter k 7817190172577 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2876
