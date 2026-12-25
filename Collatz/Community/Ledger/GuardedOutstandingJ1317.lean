set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1317.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1317, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1317 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1317.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1317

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










/-- Cell 0 at j = 1317: u = 0 + 1317*2 = 2634, B = 1517266, arrivals 119/165. -/
theorem cell0_arrivals :
    iter 119 1517266 = 1 ∧ iter 165 13655393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1517266 ↔ P 13655393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 1517266 = iter 164 13655393 := by
  decide +kernel
/-- Cell 1 at j = 1317: u = 1 + 1317*4 = 5269, B = 3035026, arrivals 120/63. -/
theorem cell1_arrivals :
    iter 120 3035026 = 1 ∧ iter 63 27315233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3035026 ↔ P 27315233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3035026 ≠ iter k 27315233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1317: u = 7 + 1317*8 = 10543, B = 6072850, arrivals 91/94. -/
theorem cell2_arrivals :
    iter 91 6072850 = 1 ∧ iter 94 54655649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6072850 ↔ P 54655649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6072850 ≠ iter k 54655649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1317: u = 11 + 1317*16 = 21083, B = 12143890, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 12143890 = 1 ∧ iter 92 109295009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12143890 ↔ P 109295009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 769349. -/
theorem cell3_meet : iter 23 12143890 = iter 23 109295009 := by
  decide +kernel
/-- Cell 4 at j = 1317: u = 19 + 1317*32 = 42163, B = 24285970, arrivals 150/161. -/
theorem cell4_arrivals :
    iter 150 24285970 = 1 ∧ iter 161 218573729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24285970 ↔ P 218573729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24285970 ≠ iter k 218573729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1317: u = 3 + 1317*64 = 84291, B = 48551698, arrivals 78/78. -/
theorem cell5_arrivals :
    iter 78 48551698 = 1 ∧ iter 78 436965281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48551698 ↔ P 436965281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 9227645. -/
theorem cell5_meet : iter 23 48551698 = iter 23 436965281 := by
  decide +kernel
/-- Cell 6 at j = 1317: u = 99 + 1317*128 = 168675, B = 97156882, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 97156882 = 1 ∧ iter 133 874411937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97156882 ↔ P 874411937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 18465455. -/
theorem cell6_meet : iter 23 97156882 = iter 23 874411937 := by
  decide +kernel
/-- Cell 7 at j = 1317: u = 35 + 1317*256 = 337187, B = 194219794, arrivals 96/107. -/
theorem cell7_arrivals :
    iter 96 194219794 = 1 ∧ iter 107 1747978145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194219794 ↔ P 1747978145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 194219794 ≠ iter k 1747978145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1317: u = 419 + 1317*512 = 674723, B = 388640530, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 388640530 = 1 ∧ iter 138 3497764769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388640530 ↔ P 3497764769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 12310715. -/
theorem cell8_meet : iter 24 388640530 = iter 24 3497764769 := by
  decide +kernel
/-- Cell 9 at j = 1317: u = 675 + 1317*1024 = 1349283, B = 777187090, arrivals 174/201. -/
theorem cell9_arrivals :
    iter 174 777187090 = 1 ∧ iter 201 6994683809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777187090 ↔ P 6994683809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 777187090 ≠ iter k 6994683809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1317: u = 163 + 1317*2048 = 2697379, B = 1553690386, arrivals 175/110. -/
theorem cell10_arrivals :
    iter 175 1553690386 = 1 ∧ iter 110 13983213473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1553690386 ↔ P 13983213473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1553690386 ≠ iter k 13983213473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1317: u = 1187 + 1317*4096 = 5395619, B = 3107876626, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 3107876626 = 1 ∧ iter 157 27970889633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3107876626 ↔ P 27970889633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 20. -/
theorem cell11_meet : iter 151 3107876626 = iter 151 27970889633 := by
  decide +kernel
/-- Cell 12 at j = 1317: u = 7331 + 1317*8192 = 10796195, B = 6218608402, arrivals 120/177. -/
theorem cell12_arrivals :
    iter 120 6218608402 = 1 ∧ iter 177 55967475617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6218608402 ↔ P 55967475617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6218608402 ≠ iter k 55967475617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1317: u = 3235 + 1317*16384 = 21580963, B = 12430634770, arrivals 86/243. -/
theorem cell13_arrivals :
    iter 86 12430634770 = 1 ∧ iter 243 111875712929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12430634770 ↔ P 111875712929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12430634770 ≠ iter k 111875712929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1317: u = 11427 + 1317*32768 = 43166883, B = 24864124690, arrivals 87/141. -/
theorem cell14_arrivals :
    iter 87 24864124690 = 1 ∧ iter 141 223777122209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24864124690 ↔ P 223777122209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 2. -/
theorem cell14_meet : iter 140 24864124690 = iter 140 223777122209 := by
  decide +kernel
/-- Cell 16 at j = 1317: u = 27811 + 1317*131072 = 172649635, B = 99446189842, arrivals 89/173. -/
theorem cell16_arrivals :
    iter 89 99446189842 = 1 ∧ iter 173 895015708577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99446189842 ↔ P 895015708577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 99446189842 = iter 172 895015708577 := by
  decide +kernel
/-- Cell 17 at j = 1317: u = 224419 + 1317*262144 = 345468067, B = 198989606674, arrivals 174/147. -/
theorem cell17_arrivals :
    iter 174 198989606674 = 1 ∧ iter 147 1790906460065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198989606674 ↔ P 1790906460065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 198989606674 ≠ iter k 1790906460065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1317: u = 93347 + 1317*524288 = 690580643, B = 397774450450, arrivals 175/267. -/
theorem cell18_arrivals :
    iter 175 397774450450 = 1 ∧ iter 267 3579970054049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397774450450 ↔ P 3579970054049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 397774450450 = iter 266 3579970054049 := by
  decide +kernel
/-- Cell 28 at j = 1317: u = 409824419 + 1317*452984832 = 596990848163, B = 343866728541970, arrivals 196/264. -/
theorem cell28_arrivals :
    iter 196 343866728541970 = 1 ∧ iter 264 3094800556877729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343866728541970 ↔ P 3094800556877729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 343866728541970 = iter 263 3094800556877729 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1317: [1, 2, 4, 7, 9, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3035026 ≠ iter k 27315233 ∧
    iter k 6072850 ≠ iter k 54655649 ∧
    iter k 24285970 ≠ iter k 218573729 ∧
    iter k 194219794 ≠ iter k 1747978145 ∧
    iter k 777187090 ≠ iter k 6994683809 ∧
    iter k 1553690386 ≠ iter k 13983213473 ∧
    iter k 6218608402 ≠ iter k 55967475617 ∧
    iter k 12430634770 ≠ iter k 111875712929 ∧
    iter k 198989606674 ≠ iter k 1790906460065 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1317
