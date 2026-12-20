set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 875.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 875, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 875 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 875.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ875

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










/-- Cell 0 at j = 875: u = 0 + 875*2 = 1750, B = 1008082, arrivals 63/90. -/
theorem cell0_arrivals :
    iter 63 1008082 = 1 ∧ iter 90 9072737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008082 ↔ P 9072737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1008082 ≠ iter k 9072737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 875: u = 1 + 875*4 = 3501, B = 2016658, arrivals 83/121. -/
theorem cell1_arrivals :
    iter 83 2016658 = 1 ∧ iter 121 18149921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2016658 ↔ P 18149921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 2016658 = iter 120 18149921 := by
  decide +kernel
/-- Cell 2 at j = 875: u = 7 + 875*8 = 7007, B = 4036114, arrivals 149/149. -/
theorem cell2_arrivals :
    iter 149 4036114 = 1 ∧ iter 149 36325025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4036114 ↔ P 36325025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 121358. -/
theorem cell2_meet : iter 32 4036114 = iter 32 36325025 := by
  decide +kernel
/-- Cell 3 at j = 875: u = 11 + 875*16 = 14011, B = 8070418, arrivals 93/169. -/
theorem cell3_arrivals :
    iter 93 8070418 = 1 ∧ iter 169 72633761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8070418 ↔ P 72633761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 8070418 = iter 168 72633761 := by
  decide +kernel
/-- Cell 4 at j = 875: u = 19 + 875*32 = 28019, B = 16139026, arrivals 94/208. -/
theorem cell4_arrivals :
    iter 94 16139026 = 1 ∧ iter 208 145251233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16139026 ↔ P 145251233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 16139026 = iter 207 145251233 := by
  decide +kernel
/-- Cell 5 at j = 875: u = 3 + 875*64 = 56003, B = 32257810, arrivals 209/171. -/
theorem cell5_arrivals :
    iter 209 32257810 = 1 ∧ iter 171 290320289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32257810 ↔ P 290320289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 32257810 = iter 208 290320289 := by
  decide +kernel
/-- Cell 6 at j = 875: u = 99 + 875*128 = 112099, B = 64569106, arrivals 172/96. -/
theorem cell6_arrivals :
    iter 172 64569106 = 1 ∧ iter 96 581121953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64569106 ↔ P 581121953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 64569106 = iter 171 581121953 := by
  decide +kernel
/-- Cell 7 at j = 875: u = 35 + 875*256 = 224035, B = 129044242, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 129044242 = 1 ∧ iter 181 1161398177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129044242 ↔ P 1161398177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 65402417. -/
theorem cell7_meet : iter 20 129044242 = iter 20 1161398177 := by
  decide +kernel
/-- Cell 8 at j = 875: u = 419 + 875*512 = 448419, B = 258289426, arrivals 212/101. -/
theorem cell8_arrivals :
    iter 212 258289426 = 1 ∧ iter 101 2324604833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258289426 ↔ P 2324604833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 258289426 ≠ iter k 2324604833 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 875: u = 675 + 875*1024 = 896675, B = 516484882, arrivals 99/91. -/
theorem cell9_arrivals :
    iter 99 516484882 = 1 ∧ iter 91 4648363937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516484882 ↔ P 4648363937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 98, value 2. -/
theorem cell9_meet : iter 98 516484882 = iter 98 4648363937 := by
  decide +kernel
/-- Cell 10 at j = 875: u = 163 + 875*2048 = 1792163, B = 1032285970, arrivals 176/100. -/
theorem cell10_arrivals :
    iter 176 1032285970 = 1 ∧ iter 100 9290573729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032285970 ↔ P 9290573729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 1032285970 = iter 175 9290573729 := by
  decide +kernel
/-- Cell 11 at j = 875: u = 1187 + 875*4096 = 3585187, B = 2065067794, arrivals 131/177. -/
theorem cell11_arrivals :
    iter 131 2065067794 = 1 ∧ iter 177 18585610145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2065067794 ↔ P 18585610145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 2065067794 = iter 176 18585610145 := by
  decide +kernel
/-- Cell 12 at j = 875: u = 7331 + 875*8192 = 7175331, B = 4132990738, arrivals 75/154. -/
theorem cell12_arrivals :
    iter 75 4132990738 = 1 ∧ iter 154 37196916641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4132990738 ↔ P 37196916641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4132990738 ≠ iter k 37196916641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 875: u = 3235 + 875*16384 = 14339235, B = 8259399442, arrivals 95/179. -/
theorem cell13_arrivals :
    iter 95 8259399442 = 1 ∧ iter 179 74334594977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8259399442 ↔ P 74334594977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 8259399442 = iter 178 74334594977 := by
  decide +kernel
/-- Cell 14 at j = 875: u = 11427 + 875*32768 = 28683427, B = 16521654034, arrivals 123/283. -/
theorem cell14_arrivals :
    iter 123 16521654034 = 1 ∧ iter 283 148694886305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16521654034 ↔ P 148694886305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 282, value 2. -/
theorem cell14_meet : iter 282 16521654034 = iter 282 148694886305 := by
  decide +kernel
/-- Cell 16 at j = 875: u = 27811 + 875*131072 = 114715811, B = 66076307218, arrivals 158/136. -/
theorem cell16_arrivals :
    iter 158 66076307218 = 1 ∧ iter 136 594686764961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66076307218 ↔ P 594686764961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 157, value 2. -/
theorem cell16_meet : iter 157 66076307218 = iter 157 594686764961 := by
  decide +kernel
/-- Cell 17 at j = 875: u = 224419 + 875*262144 = 229600419, B = 132249841426, arrivals 191/175. -/
theorem cell17_arrivals :
    iter 191 132249841426 = 1 ∧ iter 175 1190248572833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132249841426 ↔ P 1190248572833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 132249841426 = iter 190 1190248572833 := by
  decide +kernel
/-- Cell 18 at j = 875: u = 93347 + 875*524288 = 458845347, B = 264294919954, arrivals 160/222. -/
theorem cell18_arrivals :
    iter 160 264294919954 = 1 ∧ iter 222 2378654279585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264294919954 ↔ P 2378654279585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 264294919954 = iter 221 2378654279585 := by
  decide +kernel
/-- Cell 28 at j = 875: u = 409824419 + 875*452984832 = 396771552419, B = 228540414193426, arrivals 143/143. -/
theorem cell28_arrivals :
    iter 143 228540414193426 = 1 ∧ iter 143 2056863727740833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228540414193426 ↔ P 2056863727740833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 1700551037. -/
theorem cell28_meet : iter 63 228540414193426 = iter 63 2056863727740833 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 875: [0, 8, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1008082 ≠ iter k 9072737 ∧
    iter k 258289426 ≠ iter k 2324604833 ∧
    iter k 4132990738 ≠ iter k 37196916641 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ875
