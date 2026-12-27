set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1840.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1840, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1840 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1840.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1840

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










/-- Cell 0 at j = 1840: u = 0 + 1840*2 = 3680, B = 2119762, arrivals 99/221. -/
theorem cell0_arrivals :
    iter 99 2119762 = 1 ∧ iter 221 19077857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2119762 ↔ P 19077857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 220, value 2. -/
theorem cell0_meet : iter 220 2119762 = iter 220 19077857 := by
  decide +kernel
/-- Cell 1 at j = 1840: u = 1 + 1840*4 = 7361, B = 4240018, arrivals 176/176. -/
theorem cell1_arrivals :
    iter 176 4240018 = 1 ∧ iter 176 38160161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4240018 ↔ P 38160161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 134309. -/
theorem cell1_meet : iter 24 4240018 = iter 24 38160161 := by
  decide +kernel
/-- Cell 2 at j = 1840: u = 7 + 1840*8 = 14727, B = 8482834, arrivals 131/177. -/
theorem cell2_arrivals :
    iter 131 8482834 = 1 ∧ iter 177 76345505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8482834 ↔ P 76345505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 176, value 2. -/
theorem cell2_meet : iter 176 8482834 = iter 176 76345505 := by
  decide +kernel
/-- Cell 3 at j = 1840: u = 11 + 1840*16 = 29451, B = 16963858, arrivals 75/124. -/
theorem cell3_arrivals :
    iter 75 16963858 = 1 ∧ iter 124 152674721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16963858 ↔ P 152674721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16963858 ≠ iter k 152674721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1840: u = 19 + 1840*32 = 58899, B = 33925906, arrivals 76/76. -/
theorem cell4_arrivals :
    iter 76 33925906 = 1 ∧ iter 76 305333153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33925906 ↔ P 305333153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 85007. -/
theorem cell4_meet : iter 34 33925906 = iter 34 305333153 := by
  decide +kernel
/-- Cell 5 at j = 1840: u = 3 + 1840*64 = 117763, B = 67831570, arrivals 104/107. -/
theorem cell5_arrivals :
    iter 104 67831570 = 1 ∧ iter 107 610484129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67831570 ↔ P 610484129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67831570 ≠ iter k 610484129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1840: u = 99 + 1840*128 = 235619, B = 135716626, arrivals 78/181. -/
theorem cell6_arrivals :
    iter 78 135716626 = 1 ∧ iter 181 1221449633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135716626 ↔ P 1221449633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 135716626 ≠ iter k 1221449633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1840: u = 35 + 1840*256 = 471075, B = 271339282, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 271339282 = 1 ∧ iter 106 2442053537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271339282 ↔ P 2442053537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27164567. -/
theorem cell7_meet : iter 16 271339282 = iter 16 2442053537 := by
  decide +kernel
/-- Cell 8 at j = 1840: u = 419 + 1840*512 = 942499, B = 542879506, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 542879506 = 1 ∧ iter 156 4885915553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542879506 ↔ P 4885915553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 40761938. -/
theorem cell8_meet : iter 18 542879506 = iter 18 4885915553 := by
  decide +kernel
/-- Cell 9 at j = 1840: u = 675 + 1840*1024 = 1884835, B = 1085665042, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 1085665042 = 1 ∧ iter 192 9770985377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085665042 ↔ P 9770985377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 153191. -/
theorem cell9_meet : iter 54 1085665042 = iter 54 9770985377 := by
  decide +kernel
/-- Cell 10 at j = 1840: u = 163 + 1840*2048 = 3768483, B = 2170646290, arrivals 128/185. -/
theorem cell10_arrivals :
    iter 128 2170646290 = 1 ∧ iter 185 19535816609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2170646290 ↔ P 19535816609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2170646290 ≠ iter k 19535816609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1840: u = 1187 + 1840*4096 = 7537827, B = 4341788434, arrivals 110/186. -/
theorem cell11_arrivals :
    iter 110 4341788434 = 1 ∧ iter 186 39076095905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4341788434 ↔ P 39076095905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4341788434 = iter 185 39076095905 := by
  decide +kernel
/-- Cell 12 at j = 1840: u = 7331 + 1840*8192 = 15080611, B = 8686432018, arrivals 160/233. -/
theorem cell12_arrivals :
    iter 160 8686432018 = 1 ∧ iter 233 78177888161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8686432018 ↔ P 78177888161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8686432018 ≠ iter k 78177888161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1840: u = 3235 + 1840*16384 = 30149795, B = 17366282002, arrivals 169/188. -/
theorem cell13_arrivals :
    iter 169 17366282002 = 1 ∧ iter 188 156296538017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17366282002 ↔ P 156296538017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17366282002 ≠ iter k 156296538017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1840: u = 11427 + 1840*32768 = 60304547, B = 34735419154, arrivals 189/227. -/
theorem cell14_arrivals :
    iter 189 34735419154 = 1 ∧ iter 227 312618772385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34735419154 ↔ P 312618772385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 34735419154 = iter 226 312618772385 := by
  decide +kernel
/-- Cell 16 at j = 1840: u = 27811 + 1840*131072 = 241200291, B = 138931367698, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 138931367698 = 1 ∧ iter 172 1250382309281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138931367698 ↔ P 1250382309281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 4151. -/
theorem cell16_meet : iter 109 138931367698 = iter 109 1250382309281 := by
  decide +kernel
/-- Cell 17 at j = 1840: u = 224419 + 1840*262144 = 482569379, B = 277959962386, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 277959962386 = 1 ∧ iter 173 2501639661473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277959962386 ↔ P 2501639661473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 15494591. -/
theorem cell17_meet : iter 49 277959962386 = iter 49 2501639661473 := by
  decide +kernel
/-- Cell 18 at j = 1840: u = 93347 + 1840*524288 = 964783267, B = 555715161874, arrivals 174/212. -/
theorem cell18_arrivals :
    iter 174 555715161874 = 1 ∧ iter 212 5001436456865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555715161874 ↔ P 5001436456865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 555715161874 = iter 211 5001436456865 := by
  decide +kernel
/-- Cell 28 at j = 1840: u = 409824419 + 1840*452984832 = 833901915299, B = 480327503212306, arrivals 263/263. -/
theorem cell28_arrivals :
    iter 263 480327503212306 = 1 ∧ iter 263 4322947528910753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480327503212306 ↔ P 4322947528910753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 71400952163. -/
theorem cell28_meet : iter 46 480327503212306 = iter 46 4322947528910753 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1840: [3, 5, 6, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16963858 ≠ iter k 152674721 ∧
    iter k 67831570 ≠ iter k 610484129 ∧
    iter k 135716626 ≠ iter k 1221449633 ∧
    iter k 2170646290 ≠ iter k 19535816609 ∧
    iter k 8686432018 ≠ iter k 78177888161 ∧
    iter k 17366282002 ≠ iter k 156296538017 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1840
