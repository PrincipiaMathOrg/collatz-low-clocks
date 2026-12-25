set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2625.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2625, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2625 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2625.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2625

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










/-- Cell 0 at j = 2625: u = 0 + 2625*2 = 5250, B = 3024082, arrivals 147/231. -/
theorem cell0_arrivals :
    iter 147 3024082 = 1 ∧ iter 231 27216737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3024082 ↔ P 27216737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 230, value 2. -/
theorem cell0_meet : iter 230 3024082 = iter 230 27216737 := by
  decide +kernel
/-- Cell 1 at j = 2625: u = 1 + 2625*4 = 10501, B = 6048658, arrivals 129/64. -/
theorem cell1_arrivals :
    iter 129 6048658 = 1 ∧ iter 64 54437921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6048658 ↔ P 54437921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6048658 ≠ iter k 54437921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2625: u = 7 + 2625*8 = 21007, B = 12100114, arrivals 149/168. -/
theorem cell2_arrivals :
    iter 149 12100114 = 1 ∧ iter 168 108901025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12100114 ↔ P 108901025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12100114 ≠ iter k 108901025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2625: u = 11 + 2625*16 = 42011, B = 24198418, arrivals 215/123. -/
theorem cell3_arrivals :
    iter 215 24198418 = 1 ∧ iter 123 217785761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24198418 ↔ P 217785761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 214, value 2. -/
theorem cell3_meet : iter 214 24198418 = iter 214 217785761 := by
  decide +kernel
/-- Cell 4 at j = 2625: u = 19 + 2625*32 = 84019, B = 48395026, arrivals 151/105. -/
theorem cell4_arrivals :
    iter 151 48395026 = 1 ∧ iter 105 435555233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48395026 ↔ P 435555233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48395026 = iter 150 435555233 := by
  decide +kernel
/-- Cell 5 at j = 2625: u = 3 + 2625*64 = 168003, B = 96769810, arrivals 182/95. -/
theorem cell5_arrivals :
    iter 182 96769810 = 1 ∧ iter 95 870928289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96769810 ↔ P 870928289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96769810 ≠ iter k 870928289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2625: u = 99 + 2625*128 = 336099, B = 193593106, arrivals 126/153. -/
theorem cell6_arrivals :
    iter 126 193593106 = 1 ∧ iter 153 1742337953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193593106 ↔ P 1742337953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 193593106 ≠ iter k 1742337953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2625: u = 35 + 2625*256 = 672035, B = 387092242, arrivals 211/211. -/
theorem cell7_arrivals :
    iter 211 387092242 = 1 ∧ iter 211 3483830177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387092242 ↔ P 3483830177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 58129400. -/
theorem cell7_meet : iter 17 387092242 = iter 17 3483830177 := by
  decide +kernel
/-- Cell 8 at j = 2625: u = 419 + 2625*512 = 1344419, B = 774385426, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 774385426 = 1 ∧ iter 166 6969468833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774385426 ↔ P 6969468833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 147178235. -/
theorem cell8_meet : iter 23 774385426 = iter 23 6969468833 := by
  decide +kernel
/-- Cell 9 at j = 2625: u = 675 + 2625*1024 = 2688675, B = 1548676882, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1548676882 = 1 ∧ iter 102 13938091937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1548676882 ↔ P 13938091937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 331130936. -/
theorem cell9_meet : iter 26 1548676882 = iter 26 13938091937 := by
  decide +kernel
/-- Cell 10 at j = 2625: u = 163 + 2625*2048 = 5376163, B = 3096669970, arrivals 176/168. -/
theorem cell10_arrivals :
    iter 176 3096669970 = 1 ∧ iter 168 27870029729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3096669970 ↔ P 27870029729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3096669970 = iter 175 27870029729 := by
  decide +kernel
/-- Cell 11 at j = 2625: u = 1187 + 2625*4096 = 10753187, B = 6193835794, arrivals 185/215. -/
theorem cell11_arrivals :
    iter 185 6193835794 = 1 ∧ iter 215 55744522145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6193835794 ↔ P 55744522145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 6193835794 = iter 214 55744522145 := by
  decide +kernel
/-- Cell 12 at j = 2625: u = 7331 + 2625*8192 = 21511331, B = 12390526738, arrivals 159/224. -/
theorem cell12_arrivals :
    iter 159 12390526738 = 1 ∧ iter 224 111514740641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12390526738 ↔ P 111514740641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12390526738 ≠ iter k 111514740641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2625: u = 3235 + 2625*16384 = 43011235, B = 24774471442, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 24774471442 = 1 ∧ iter 171 222970242977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24774471442 ↔ P 222970242977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 33144653. -/
theorem cell13_meet : iter 46 24774471442 = iter 46 222970242977 := by
  decide +kernel
/-- Cell 14 at j = 2625: u = 11427 + 2625*32768 = 86027427, B = 49551798034, arrivals 218/191. -/
theorem cell14_arrivals :
    iter 218 49551798034 = 1 ∧ iter 191 445966182305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49551798034 ↔ P 445966182305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49551798034 ≠ iter k 445966182305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2625: u = 27811 + 2625*131072 = 344091811, B = 198196883218, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 198196883218 = 1 ∧ iter 182 1783771948961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198196883218 ↔ P 1783771948961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 10388. -/
theorem cell16_meet : iter 86 198196883218 = iter 86 1783771948961 := by
  decide +kernel
/-- Cell 17 at j = 2625: u = 224419 + 2625*262144 = 688352419, B = 396490993426, arrivals 221/221. -/
theorem cell17_arrivals :
    iter 221 396490993426 = 1 ∧ iter 221 3568418940833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396490993426 ↔ P 3568418940833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 111, value 79928. -/
theorem cell17_meet : iter 111 396490993426 = iter 111 3568418940833 := by
  decide +kernel
/-- Cell 18 at j = 2625: u = 93347 + 2625*524288 = 1376349347, B = 792777223954, arrivals 230/328. -/
theorem cell18_arrivals :
    iter 230 792777223954 = 1 ∧ iter 328 7134995015585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792777223954 ↔ P 7134995015585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 327, value 2. -/
theorem cell18_meet : iter 327 792777223954 = iter 327 7134995015585 := by
  decide +kernel
/-- Cell 28 at j = 2625: u = 409824419 + 2625*452984832 = 1189495008419, B = 685149124849426, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 685149124849426 = 1 ∧ iter 235 6166342123644833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685149124849426 ↔ P 6166342123644833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 60354252353. -/
theorem cell28_meet : iter 42 685149124849426 = iter 42 6166342123644833 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2625: [1, 2, 5, 6, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6048658 ≠ iter k 54437921 ∧
    iter k 12100114 ≠ iter k 108901025 ∧
    iter k 96769810 ≠ iter k 870928289 ∧
    iter k 193593106 ≠ iter k 1742337953 ∧
    iter k 12390526738 ≠ iter k 111514740641 ∧
    iter k 49551798034 ≠ iter k 445966182305 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2625
