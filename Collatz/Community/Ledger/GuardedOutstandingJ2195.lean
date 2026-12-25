set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2195.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2195, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2195 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2195.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2195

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










/-- Cell 0 at j = 2195: u = 0 + 2195*2 = 4390, B = 2528722, arrivals 115/115. -/
theorem cell0_arrivals :
    iter 115 2528722 = 1 ∧ iter 115 22758497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2528722 ↔ P 22758497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 160202. -/
theorem cell0_meet : iter 23 2528722 = iter 23 22758497 := by
  decide +kernel
/-- Cell 1 at j = 2195: u = 1 + 2195*4 = 8781, B = 5057938, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 5057938 = 1 ∧ iter 105 45521441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5057938 ↔ P 45521441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 1622207. -/
theorem cell1_meet : iter 27 5057938 = iter 27 45521441 := by
  decide +kernel
/-- Cell 2 at j = 2195: u = 7 + 2195*8 = 17567, B = 10118674, arrivals 74/79. -/
theorem cell2_arrivals :
    iter 74 10118674 = 1 ∧ iter 79 91068065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10118674 ↔ P 91068065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10118674 ≠ iter k 91068065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2195: u = 11 + 2195*16 = 35131, B = 20235538, arrivals 137/145. -/
theorem cell3_arrivals :
    iter 137 20235538 = 1 ∧ iter 145 182119841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20235538 ↔ P 182119841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 20235538 = iter 144 182119841 := by
  decide +kernel
/-- Cell 4 at j = 2195: u = 19 + 2195*32 = 70259, B = 40469266, arrivals 146/111. -/
theorem cell4_arrivals :
    iter 146 40469266 = 1 ∧ iter 111 364223393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40469266 ↔ P 364223393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40469266 ≠ iter k 364223393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2195: u = 3 + 2195*64 = 140483, B = 80918290, arrivals 112/212. -/
theorem cell5_arrivals :
    iter 112 80918290 = 1 ∧ iter 212 728264609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80918290 ↔ P 728264609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 80918290 = iter 211 728264609 := by
  decide +kernel
/-- Cell 6 at j = 2195: u = 99 + 2195*128 = 281059, B = 161890066, arrivals 140/78. -/
theorem cell6_arrivals :
    iter 140 161890066 = 1 ∧ iter 78 1457010593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161890066 ↔ P 1457010593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 161890066 = iter 139 1457010593 := by
  decide +kernel
/-- Cell 7 at j = 2195: u = 35 + 2195*256 = 561955, B = 323686162, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 323686162 = 1 ∧ iter 179 2913175457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323686162 ↔ P 2913175457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 109367435. -/
theorem cell7_meet : iter 19 323686162 = iter 19 2913175457 := by
  decide +kernel
/-- Cell 8 at j = 2195: u = 419 + 2195*512 = 1124259, B = 647573266, arrivals 150/164. -/
theorem cell8_arrivals :
    iter 150 647573266 = 1 ∧ iter 164 5828159393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647573266 ↔ P 5828159393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 163, value 2. -/
theorem cell8_meet : iter 163 647573266 = iter 163 5828159393 := by
  decide +kernel
/-- Cell 9 at j = 2195: u = 675 + 2195*1024 = 2248355, B = 1295052562, arrivals 97/165. -/
theorem cell9_arrivals :
    iter 97 1295052562 = 1 ∧ iter 165 11655473057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1295052562 ↔ P 11655473057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 164, value 2. -/
theorem cell9_meet : iter 164 1295052562 = iter 164 11655473057 := by
  decide +kernel
/-- Cell 10 at j = 2195: u = 163 + 2195*2048 = 4495523, B = 2589421330, arrivals 82/152. -/
theorem cell10_arrivals :
    iter 82 2589421330 = 1 ∧ iter 152 23304791969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2589421330 ↔ P 23304791969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2589421330 = iter 151 23304791969 := by
  decide +kernel
/-- Cell 11 at j = 2195: u = 1187 + 2195*4096 = 8991907, B = 5179338514, arrivals 126/183. -/
theorem cell11_arrivals :
    iter 126 5179338514 = 1 ∧ iter 183 46614046625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5179338514 ↔ P 46614046625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5179338514 ≠ iter k 46614046625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2195: u = 7331 + 2195*8192 = 17988771, B = 10361532178, arrivals 219/154. -/
theorem cell12_arrivals :
    iter 219 10361532178 = 1 ∧ iter 154 93253789601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10361532178 ↔ P 93253789601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10361532178 ≠ iter k 93253789601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2195: u = 3235 + 2195*16384 = 35966115, B = 20716482322, arrivals 85/193. -/
theorem cell13_arrivals :
    iter 85 20716482322 = 1 ∧ iter 193 186448340897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20716482322 ↔ P 186448340897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 20716482322 = iter 192 186448340897 := by
  decide +kernel
/-- Cell 14 at j = 2195: u = 11427 + 2195*32768 = 71937187, B = 41435819794, arrivals 156/259. -/
theorem cell14_arrivals :
    iter 156 41435819794 = 1 ∧ iter 259 372922378145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41435819794 ↔ P 372922378145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41435819794 ≠ iter k 372922378145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2195: u = 27811 + 2195*131072 = 287730851, B = 165732970258, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 165732970258 = 1 ∧ iter 139 1491596732321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165732970258 ↔ P 1491596732321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 41573756. -/
theorem cell16_meet : iter 50 165732970258 = iter 50 1491596732321 := by
  decide +kernel
/-- Cell 17 at j = 2195: u = 224419 + 2195*262144 = 575630499, B = 331563167506, arrivals 159/173. -/
theorem cell17_arrivals :
    iter 159 331563167506 = 1 ∧ iter 173 2984068507553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331563167506 ↔ P 2984068507553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 331563167506 = iter 172 2984068507553 := by
  decide +kernel
/-- Cell 18 at j = 2195: u = 93347 + 2195*524288 = 1150905507, B = 662921572114, arrivals 133/190. -/
theorem cell18_arrivals :
    iter 133 662921572114 = 1 ∧ iter 190 5966294149025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662921572114 ↔ P 5966294149025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 662921572114 ≠ iter k 5966294149025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2195: u = 409824419 + 2195*452984832 = 994711530659, B = 572953841659666, arrivals 306/203. -/
theorem cell28_arrivals :
    iter 306 572953841659666 = 1 ∧ iter 203 5156584574936993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572953841659666 ↔ P 5156584574936993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 572953841659666 ≠ iter k 5156584574936993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2195: [2, 4, 11, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10118674 ≠ iter k 91068065 ∧
    iter k 40469266 ≠ iter k 364223393 ∧
    iter k 5179338514 ≠ iter k 46614046625 ∧
    iter k 10361532178 ≠ iter k 93253789601 ∧
    iter k 41435819794 ≠ iter k 372922378145 ∧
    iter k 662921572114 ≠ iter k 5966294149025 ∧
    iter k 572953841659666 ≠ iter k 5156584574936993 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2195
