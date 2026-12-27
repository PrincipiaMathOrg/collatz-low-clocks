set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3279.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3279, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3279 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3279.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3279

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










/-- Cell 0 at j = 3279: u = 0 + 3279*2 = 6558, B = 3777490, arrivals 41/160. -/
theorem cell0_arrivals :
    iter 41 3777490 = 1 ∧ iter 160 33997409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3777490 ↔ P 33997409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3777490 ≠ iter k 33997409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3279: u = 1 + 3279*4 = 13117, B = 7555474, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7555474 = 1 ∧ iter 104 67999265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7555474 ↔ P 67999265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 344. -/
theorem cell1_meet : iter 81 7555474 = iter 81 67999265 := by
  decide +kernel
/-- Cell 2 at j = 3279: u = 7 + 3279*8 = 26239, B = 15113746, arrivals 105/105. -/
theorem cell2_arrivals :
    iter 105 15113746 = 1 ∧ iter 105 136023713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15113746 ↔ P 136023713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 344. -/
theorem cell2_meet : iter 82 15113746 = iter 82 136023713 := by
  decide +kernel
/-- Cell 3 at j = 3279: u = 11 + 3279*16 = 52475, B = 30225682, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 30225682 = 1 ∧ iter 174 272031137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30225682 ↔ P 272031137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 485252. -/
theorem cell3_meet : iter 44 30225682 = iter 44 272031137 := by
  decide +kernel
/-- Cell 4 at j = 3279: u = 19 + 3279*32 = 104947, B = 60449554, arrivals 107/145. -/
theorem cell4_arrivals :
    iter 107 60449554 = 1 ∧ iter 145 544045985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60449554 ↔ P 544045985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 60449554 = iter 144 544045985 := by
  decide +kernel
/-- Cell 5 at j = 3279: u = 3 + 3279*64 = 209859, B = 120878866, arrivals 230/230. -/
theorem cell5_arrivals :
    iter 230 120878866 = 1 ∧ iter 230 1087909793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120878866 ↔ P 1087909793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 3881243. -/
theorem cell5_meet : iter 43 120878866 = iter 43 1087909793 := by
  decide +kernel
/-- Cell 6 at j = 3279: u = 99 + 3279*128 = 419811, B = 241811218, arrivals 139/109. -/
theorem cell6_arrivals :
    iter 139 241811218 = 1 ∧ iter 109 2176300961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241811218 ↔ P 2176300961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 241811218 = iter 138 2176300961 := by
  decide +kernel
/-- Cell 7 at j = 3279: u = 35 + 3279*256 = 839459, B = 483528466, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 483528466 = 1 ∧ iter 167 4351756193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483528466 ↔ P 4351756193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 108916751. -/
theorem cell7_meet : iter 18 483528466 = iter 18 4351756193 := by
  decide +kernel
/-- Cell 8 at j = 3279: u = 419 + 3279*512 = 1679267, B = 967257874, arrivals 84/141. -/
theorem cell8_arrivals :
    iter 84 967257874 = 1 ∧ iter 141 8705320865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967257874 ↔ P 8705320865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 967257874 ≠ iter k 8705320865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3279: u = 675 + 3279*1024 = 3358371, B = 1934421778, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 1934421778 = 1 ∧ iter 169 17409796001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1934421778 ↔ P 17409796001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 3635237. -/
theorem cell9_meet : iter 36 1934421778 = iter 36 17409796001 := by
  decide +kernel
/-- Cell 10 at j = 3279: u = 163 + 3279*2048 = 6715555, B = 3868159762, arrivals 113/151. -/
theorem cell10_arrivals :
    iter 113 3868159762 = 1 ∧ iter 151 34813437857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3868159762 ↔ P 34813437857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3868159762 = iter 150 34813437857 := by
  decide +kernel
/-- Cell 11 at j = 3279: u = 1187 + 3279*4096 = 13431971, B = 7736815378, arrivals 171/144. -/
theorem cell11_arrivals :
    iter 171 7736815378 = 1 ∧ iter 144 69631338401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7736815378 ↔ P 69631338401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7736815378 ≠ iter k 69631338401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3279: u = 7331 + 3279*8192 = 26868899, B = 15476485906, arrivals 145/145. -/
theorem cell12_arrivals :
    iter 145 15476485906 = 1 ∧ iter 145 139288373153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15476485906 ↔ P 139288373153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 23293457. -/
theorem cell12_meet : iter 49 15476485906 = iter 49 139288373153 := by
  decide +kernel
/-- Cell 13 at j = 3279: u = 3235 + 3279*16384 = 53726371, B = 30946389778, arrivals 192/192. -/
theorem cell13_arrivals :
    iter 192 30946389778 = 1 ∧ iter 192 278517508001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30946389778 ↔ P 278517508001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 175061. -/
theorem cell13_meet : iter 84 30946389778 = iter 84 278517508001 := by
  decide +kernel
/-- Cell 14 at j = 3279: u = 11427 + 3279*32768 = 107457699, B = 61895634706, arrivals 174/193. -/
theorem cell14_arrivals :
    iter 174 61895634706 = 1 ∧ iter 193 557060712353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61895634706 ↔ P 557060712353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61895634706 ≠ iter k 557060712353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3279: u = 27811 + 3279*131072 = 429812899, B = 247572229906, arrivals 195/233. -/
theorem cell16_arrivals :
    iter 195 247572229906 = 1 ∧ iter 233 2228150069153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247572229906 ↔ P 2228150069153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 247572229906 = iter 232 2228150069153 := by
  decide +kernel
/-- Cell 17 at j = 3279: u = 224419 + 3279*262144 = 859794595, B = 495241686802, arrivals 120/253. -/
theorem cell17_arrivals :
    iter 120 495241686802 = 1 ∧ iter 253 4457175181217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495241686802 ↔ P 4457175181217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 495241686802 ≠ iter k 4457175181217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3279: u = 93347 + 3279*524288 = 1719233699, B = 990278610706, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 990278610706 = 1 ∧ iter 178 8912507496353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990278610706 ↔ P 8912507496353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 20. -/
theorem cell18_meet : iter 172 990278610706 = iter 172 8912507496353 := by
  decide +kernel
/-- Cell 28 at j = 3279: u = 409824419 + 3279*452984832 = 1485747088547, B = 855790323003154, arrivals 183/156. -/
theorem cell28_arrivals :
    iter 183 855790323003154 = 1 ∧ iter 156 7702112907028385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855790323003154 ↔ P 7702112907028385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 855790323003154 ≠ iter k 7702112907028385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3279: [0, 8, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3777490 ≠ iter k 33997409 ∧
    iter k 967257874 ≠ iter k 8705320865 ∧
    iter k 7736815378 ≠ iter k 69631338401 ∧
    iter k 61895634706 ≠ iter k 557060712353 ∧
    iter k 495241686802 ≠ iter k 4457175181217 ∧
    iter k 855790323003154 ≠ iter k 7702112907028385 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3279
