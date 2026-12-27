set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 897.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 897, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 897 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 897.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ897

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










/-- Cell 0 at j = 897: u = 0 + 897*2 = 1794, B = 1033426, arrivals 109/136. -/
theorem cell0_arrivals :
    iter 109 1033426 = 1 ∧ iter 136 9300833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033426 ↔ P 9300833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1033426 ≠ iter k 9300833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 897: u = 1 + 897*4 = 3589, B = 2067346, arrivals 56/75. -/
theorem cell1_arrivals :
    iter 56 2067346 = 1 ∧ iter 75 18606113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2067346 ↔ P 18606113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2067346 ≠ iter k 18606113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 897: u = 7 + 897*8 = 7183, B = 4137490, arrivals 130/111. -/
theorem cell2_arrivals :
    iter 130 4137490 = 1 ∧ iter 111 37237409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4137490 ↔ P 37237409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4137490 ≠ iter k 37237409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 897: u = 11 + 897*16 = 14363, B = 8273170, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 8273170 = 1 ∧ iter 139 74458529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8273170 ↔ P 74458529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 1048256. -/
theorem cell3_meet : iter 22 8273170 = iter 22 74458529 := by
  decide +kernel
/-- Cell 4 at j = 897: u = 19 + 897*32 = 28723, B = 16544530, arrivals 78/78. -/
theorem cell4_arrivals :
    iter 78 16544530 = 1 ∧ iter 78 148900769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16544530 ↔ P 148900769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 279821. -/
theorem cell4_meet : iter 36 16544530 = iter 36 148900769 := by
  decide +kernel
/-- Cell 5 at j = 897: u = 3 + 897*64 = 57411, B = 33068818, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 33068818 = 1 ∧ iter 114 297619361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33068818 ↔ P 297619361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 49772. -/
theorem cell5_meet : iter 49 33068818 = iter 49 297619361 := by
  decide +kernel
/-- Cell 6 at j = 897: u = 99 + 897*128 = 114915, B = 66191122, arrivals 134/142. -/
theorem cell6_arrivals :
    iter 134 66191122 = 1 ∧ iter 142 595720097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66191122 ↔ P 595720097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 66191122 = iter 141 595720097 := by
  decide +kernel
/-- Cell 7 at j = 897: u = 35 + 897*256 = 229667, B = 132288274, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 132288274 = 1 ∧ iter 81 1190594465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132288274 ↔ P 1190594465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 19865648. -/
theorem cell7_meet : iter 17 132288274 = iter 17 1190594465 := by
  decide +kernel
/-- Cell 8 at j = 897: u = 419 + 897*512 = 459683, B = 264777490, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 264777490 = 1 ∧ iter 144 2382997409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264777490 ↔ P 2382997409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 113227004. -/
theorem cell8_meet : iter 25 264777490 = iter 25 2382997409 := by
  decide +kernel
/-- Cell 9 at j = 897: u = 675 + 897*1024 = 919203, B = 529461010, arrivals 72/164. -/
theorem cell9_arrivals :
    iter 72 529461010 = 1 ∧ iter 164 4765149089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529461010 ↔ P 4765149089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 529461010 = iter 163 4765149089 := by
  decide +kernel
/-- Cell 10 at j = 897: u = 163 + 897*2048 = 1837219, B = 1058238226, arrivals 146/149. -/
theorem cell10_arrivals :
    iter 146 1058238226 = 1 ∧ iter 149 9524144033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058238226 ↔ P 9524144033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1058238226 ≠ iter k 9524144033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 897: u = 1187 + 897*4096 = 3675299, B = 2116972306, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 2116972306 = 1 ∧ iter 185 19052750753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2116972306 ↔ P 19052750753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 4306265. -/
theorem cell11_meet : iter 66 2116972306 = iter 66 19052750753 := by
  decide +kernel
/-- Cell 12 at j = 897: u = 7331 + 897*8192 = 7355555, B = 4236799762, arrivals 121/151. -/
theorem cell12_arrivals :
    iter 121 4236799762 = 1 ∧ iter 151 38131197857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4236799762 ↔ P 38131197857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 4236799762 = iter 150 38131197857 := by
  decide +kernel
/-- Cell 13 at j = 897: u = 3235 + 897*16384 = 14699683, B = 8467017490, arrivals 149/206. -/
theorem cell13_arrivals :
    iter 149 8467017490 = 1 ∧ iter 206 76203157409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8467017490 ↔ P 76203157409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8467017490 ≠ iter k 76203157409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 897: u = 11427 + 897*32768 = 29404323, B = 16936890130, arrivals 88/123. -/
theorem cell14_arrivals :
    iter 88 16936890130 = 1 ∧ iter 123 152432011169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16936890130 ↔ P 152432011169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16936890130 ≠ iter k 152432011169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 897: u = 27811 + 897*131072 = 117599395, B = 67737251602, arrivals 228/209. -/
theorem cell16_arrivals :
    iter 228 67737251602 = 1 ∧ iter 209 609635264417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67737251602 ↔ P 609635264417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 67737251602 ≠ iter k 609635264417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 897: u = 224419 + 897*262144 = 235367587, B = 135571730194, arrivals 156/153. -/
theorem cell17_arrivals :
    iter 156 135571730194 = 1 ∧ iter 153 1220145571745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135571730194 ↔ P 1220145571745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 135571730194 ≠ iter k 1220145571745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 897: u = 93347 + 897*524288 = 470379683, B = 270938697490, arrivals 154/230. -/
theorem cell18_arrivals :
    iter 154 270938697490 = 1 ∧ iter 230 2438448277409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270938697490 ↔ P 2438448277409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 270938697490 = iter 229 2438448277409 := by
  decide +kernel
/-- Cell 28 at j = 897: u = 409824419 + 897*452984832 = 406737218723, B = 234280637984530, arrivals 162/189. -/
theorem cell28_arrivals :
    iter 162 234280637984530 = 1 ∧ iter 189 2108525741860769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234280637984530 ↔ P 2108525741860769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 234280637984530 ≠ iter k 2108525741860769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 897: [0, 1, 2, 10, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1033426 ≠ iter k 9300833 ∧
    iter k 2067346 ≠ iter k 18606113 ∧
    iter k 4137490 ≠ iter k 37237409 ∧
    iter k 1058238226 ≠ iter k 9524144033 ∧
    iter k 8467017490 ≠ iter k 76203157409 ∧
    iter k 16936890130 ≠ iter k 152432011169 ∧
    iter k 67737251602 ≠ iter k 609635264417 ∧
    iter k 135571730194 ≠ iter k 1220145571745 ∧
    iter k 234280637984530 ≠ iter k 2108525741860769 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ897
