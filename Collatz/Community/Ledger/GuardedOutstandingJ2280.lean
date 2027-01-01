set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2280.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2280, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2280 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2280.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2280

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










/-- Cell 0 at j = 2280: u = 0 + 2280*2 = 4560, B = 2626642, arrivals 131/161. -/
theorem cell0_arrivals :
    iter 131 2626642 = 1 ∧ iter 161 23639777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2626642 ↔ P 23639777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2626642 = iter 160 23639777 := by
  decide +kernel
/-- Cell 1 at j = 2280: u = 1 + 2280*4 = 9121, B = 5253778, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 5253778 = 1 ∧ iter 100 47284001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5253778 ↔ P 47284001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 374447. -/
theorem cell1_meet : iter 26 5253778 = iter 26 47284001 := by
  decide +kernel
/-- Cell 2 at j = 2280: u = 7 + 2280*8 = 18247, B = 10510354, arrivals 144/144. -/
theorem cell2_arrivals :
    iter 144 10510354 = 1 ∧ iter 144 94593185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10510354 ↔ P 94593185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 62, value 470. -/
theorem cell2_meet : iter 62 10510354 = iter 62 94593185 := by
  decide +kernel
/-- Cell 3 at j = 2280: u = 11 + 2280*16 = 36491, B = 21018898, arrivals 145/126. -/
theorem cell3_arrivals :
    iter 145 21018898 = 1 ∧ iter 126 189170081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21018898 ↔ P 189170081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21018898 ≠ iter k 189170081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2280: u = 19 + 2280*32 = 72979, B = 42035986, arrivals 81/81. -/
theorem cell4_arrivals :
    iter 81 42035986 = 1 ∧ iter 81 378323873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42035986 ↔ P 378323873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 674858. -/
theorem cell4_meet : iter 44 42035986 = iter 44 378323873 := by
  decide +kernel
/-- Cell 5 at j = 2280: u = 3 + 2280*64 = 145923, B = 84051730, arrivals 90/155. -/
theorem cell5_arrivals :
    iter 90 84051730 = 1 ∧ iter 155 756465569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84051730 ↔ P 756465569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84051730 ≠ iter k 756465569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2280: u = 99 + 2280*128 = 291939, B = 168156946, arrivals 105/140. -/
theorem cell6_arrivals :
    iter 105 168156946 = 1 ∧ iter 140 1513412513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168156946 ↔ P 1513412513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 168156946 ≠ iter k 1513412513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2280: u = 35 + 2280*256 = 583715, B = 336219922, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 336219922 = 1 ∧ iter 92 3025979297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336219922 ↔ P 3025979297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33659957. -/
theorem cell7_meet : iter 16 336219922 = iter 16 3025979297 := by
  decide +kernel
/-- Cell 8 at j = 2280: u = 419 + 2280*512 = 1167779, B = 672640786, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 672640786 = 1 ∧ iter 107 6053767073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672640786 ↔ P 6053767073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 50505023. -/
theorem cell8_meet : iter 18 672640786 = iter 18 6053767073 := by
  decide +kernel
/-- Cell 9 at j = 2280: u = 675 + 2280*1024 = 2335395, B = 1345187602, arrivals 86/86. -/
theorem cell9_arrivals :
    iter 86 1345187602 = 1 ∧ iter 86 12106688417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1345187602 ↔ P 12106688417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 42610637. -/
theorem cell9_meet : iter 24 1345187602 = iter 24 12106688417 := by
  decide +kernel
/-- Cell 10 at j = 2280: u = 163 + 2280*2048 = 4669603, B = 2689691410, arrivals 141/209. -/
theorem cell10_arrivals :
    iter 141 2689691410 = 1 ∧ iter 209 24207222689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2689691410 ↔ P 24207222689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2689691410 = iter 208 24207222689 := by
  decide +kernel
/-- Cell 11 at j = 2280: u = 1187 + 2280*4096 = 9340067, B = 5379878674, arrivals 191/110. -/
theorem cell11_arrivals :
    iter 191 5379878674 = 1 ∧ iter 110 48418908065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5379878674 ↔ P 48418908065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5379878674 ≠ iter k 48418908065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2280: u = 7331 + 2280*8192 = 18685091, B = 10762612498, arrivals 111/181. -/
theorem cell12_arrivals :
    iter 111 10762612498 = 1 ∧ iter 181 96863512481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10762612498 ↔ P 96863512481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 10762612498 = iter 180 96863512481 := by
  decide +kernel
/-- Cell 13 at j = 2280: u = 3235 + 2280*16384 = 37358755, B = 21518642962, arrivals 112/144. -/
theorem cell13_arrivals :
    iter 112 21518642962 = 1 ∧ iter 144 193667786657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21518642962 ↔ P 193667786657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 21518642962 = iter 143 193667786657 := by
  decide +kernel
/-- Cell 14 at j = 2280: u = 11427 + 2280*32768 = 74722467, B = 43040141074, arrivals 164/183. -/
theorem cell14_arrivals :
    iter 164 43040141074 = 1 ∧ iter 183 387361269665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43040141074 ↔ P 387361269665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43040141074 ≠ iter k 387361269665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2280: u = 27811 + 2280*131072 = 298871971, B = 172150255378, arrivals 177/315. -/
theorem cell16_arrivals :
    iter 177 172150255378 = 1 ∧ iter 315 1549352298401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172150255378 ↔ P 1549352298401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 314, value 2. -/
theorem cell16_meet : iter 314 172150255378 = iter 314 1549352298401 := by
  decide +kernel
/-- Cell 17 at j = 2280: u = 224419 + 2280*262144 = 597912739, B = 344397737746, arrivals 116/116. -/
theorem cell17_arrivals :
    iter 116 344397737746 = 1 ∧ iter 116 3099579639713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344397737746 ↔ P 3099579639713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 115188563. -/
theorem cell17_meet : iter 48 344397737746 = iter 48 3099579639713 := by
  decide +kernel
/-- Cell 18 at j = 2280: u = 93347 + 2280*524288 = 1195469987, B = 688590712594, arrivals 179/149. -/
theorem cell18_arrivals :
    iter 179 688590712594 = 1 ∧ iter 149 6197316413345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688590712594 ↔ P 6197316413345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 178, value 2. -/
theorem cell18_meet : iter 178 688590712594 = iter 178 6197316413345 := by
  decide +kernel
/-- Cell 28 at j = 2280: u = 409824419 + 2280*452984832 = 1033215241379, B = 595131979034386, arrivals 173/173. -/
theorem cell28_arrivals :
    iter 173 595131979034386 = 1 ∧ iter 173 5356187811309473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595131979034386 ↔ P 5356187811309473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 629096545721. -/
theorem cell28_meet : iter 40 595131979034386 = iter 40 5356187811309473 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2280: [3, 5, 6, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21018898 ≠ iter k 189170081 ∧
    iter k 84051730 ≠ iter k 756465569 ∧
    iter k 168156946 ≠ iter k 1513412513 ∧
    iter k 5379878674 ≠ iter k 48418908065 ∧
    iter k 43040141074 ≠ iter k 387361269665 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2280
