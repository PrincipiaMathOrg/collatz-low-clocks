set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 891.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 891, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 891 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 891.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ891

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










/-- Cell 0 at j = 891: u = 0 + 891*2 = 1782, B = 1026514, arrivals 39/74. -/
theorem cell0_arrivals :
    iter 39 1026514 = 1 ∧ iter 74 9238625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026514 ↔ P 9238625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1026514 ≠ iter k 9238625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 891: u = 1 + 891*4 = 3565, B = 2053522, arrivals 102/110. -/
theorem cell1_arrivals :
    iter 102 2053522 = 1 ∧ iter 110 18481697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2053522 ↔ P 18481697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 2053522 = iter 109 18481697 := by
  decide +kernel
/-- Cell 2 at j = 891: u = 7 + 891*8 = 7135, B = 4109842, arrivals 130/141. -/
theorem cell2_arrivals :
    iter 130 4109842 = 1 ∧ iter 141 36988577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4109842 ↔ P 36988577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4109842 ≠ iter k 36988577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 891: u = 11 + 891*16 = 14267, B = 8217874, arrivals 93/126. -/
theorem cell3_arrivals :
    iter 93 8217874 = 1 ∧ iter 126 73960865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8217874 ↔ P 73960865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8217874 ≠ iter k 73960865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 891: u = 19 + 891*32 = 28531, B = 16433938, arrivals 113/94. -/
theorem cell4_arrivals :
    iter 113 16433938 = 1 ∧ iter 94 147905441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16433938 ↔ P 147905441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16433938 ≠ iter k 147905441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 891: u = 3 + 891*64 = 57027, B = 32847634, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 32847634 = 1 ∧ iter 152 295628705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32847634 ↔ P 295628705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 438959. -/
theorem cell5_meet : iter 30 32847634 = iter 30 295628705 := by
  decide +kernel
/-- Cell 6 at j = 891: u = 99 + 891*128 = 114147, B = 65748754, arrivals 180/237. -/
theorem cell6_arrivals :
    iter 180 65748754 = 1 ∧ iter 237 591738785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65748754 ↔ P 591738785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 65748754 ≠ iter k 591738785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 891: u = 35 + 891*256 = 228131, B = 131403538, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 131403538 = 1 ∧ iter 116 1182631841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131403538 ↔ P 1182631841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 99897239. -/
theorem cell7_meet : iter 21 131403538 = iter 21 1182631841 := by
  decide +kernel
/-- Cell 8 at j = 891: u = 419 + 891*512 = 456611, B = 263008018, arrivals 82/155. -/
theorem cell8_arrivals :
    iter 82 263008018 = 1 ∧ iter 155 2367072161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263008018 ↔ P 2367072161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 263008018 ≠ iter k 2367072161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 891: u = 675 + 891*1024 = 913059, B = 525922066, arrivals 118/324. -/
theorem cell9_arrivals :
    iter 118 525922066 = 1 ∧ iter 324 4733298593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525922066 ↔ P 4733298593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 323, value 2. -/
theorem cell9_meet : iter 323 525922066 = iter 323 4733298593 := by
  decide +kernel
/-- Cell 10 at j = 891: u = 163 + 891*2048 = 1824931, B = 1051160338, arrivals 119/233. -/
theorem cell10_arrivals :
    iter 119 1051160338 = 1 ∧ iter 233 9460443041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051160338 ↔ P 9460443041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 232, value 2. -/
theorem cell10_meet : iter 232 1051160338 = iter 232 9460443041 := by
  decide +kernel
/-- Cell 11 at j = 891: u = 1187 + 891*4096 = 3650723, B = 2102816530, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 2102816530 = 1 ∧ iter 134 18925348769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2102816530 ↔ P 18925348769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 183125. -/
theorem cell11_meet : iter 107 2102816530 = iter 107 18925348769 := by
  decide +kernel
/-- Cell 12 at j = 891: u = 7331 + 891*8192 = 7306403, B = 4208488210, arrivals 167/121. -/
theorem cell12_arrivals :
    iter 167 4208488210 = 1 ∧ iter 121 37876393889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4208488210 ↔ P 37876393889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 4208488210 = iter 166 37876393889 := by
  decide +kernel
/-- Cell 13 at j = 891: u = 3235 + 891*16384 = 14601379, B = 8410394386, arrivals 122/328. -/
theorem cell13_arrivals :
    iter 122 8410394386 = 1 ∧ iter 328 75693549473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8410394386 ↔ P 75693549473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 327, value 2. -/
theorem cell13_meet : iter 327 8410394386 = iter 327 75693549473 := by
  decide +kernel
/-- Cell 14 at j = 891: u = 11427 + 891*32768 = 29207715, B = 16823643922, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 16823643922 = 1 ∧ iter 153 151412795297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16823643922 ↔ P 151412795297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 180060776. -/
theorem cell14_meet : iter 43 16823643922 = iter 43 151412795297 := by
  decide +kernel
/-- Cell 16 at j = 891: u = 27811 + 891*131072 = 116812963, B = 67284266770, arrivals 106/106. -/
theorem cell16_arrivals :
    iter 106 67284266770 = 1 ∧ iter 106 605558400929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67284266770 ↔ P 605558400929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 133207508. -/
theorem cell16_meet : iter 28 67284266770 = iter 28 605558400929 := by
  decide +kernel
/-- Cell 17 at j = 891: u = 224419 + 891*262144 = 233794723, B = 134665760530, arrivals 145/145. -/
theorem cell17_arrivals :
    iter 145 134665760530 = 1 ∧ iter 145 1211991844769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134665760530 ↔ P 1211991844769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 13527506. -/
theorem cell17_meet : iter 64 134665760530 = iter 64 1211991844769 := by
  decide +kernel
/-- Cell 18 at j = 891: u = 93347 + 891*524288 = 467233955, B = 269126758162, arrivals 127/184. -/
theorem cell18_arrivals :
    iter 127 269126758162 = 1 ∧ iter 184 2422140823457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269126758162 ↔ P 2422140823457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 269126758162 ≠ iter k 2422140823457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 891: u = 409824419 + 891*452984832 = 404019309731, B = 232715122405138, arrivals 262/273. -/
theorem cell28_arrivals :
    iter 262 232715122405138 = 1 ∧ iter 273 2094436101646241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232715122405138 ↔ P 2094436101646241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 232715122405138 ≠ iter k 2094436101646241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 891: [0, 2, 3, 4, 6, 8, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1026514 ≠ iter k 9238625 ∧
    iter k 4109842 ≠ iter k 36988577 ∧
    iter k 8217874 ≠ iter k 73960865 ∧
    iter k 16433938 ≠ iter k 147905441 ∧
    iter k 65748754 ≠ iter k 591738785 ∧
    iter k 263008018 ≠ iter k 2367072161 ∧
    iter k 269126758162 ≠ iter k 2422140823457 ∧
    iter k 232715122405138 ≠ iter k 2094436101646241 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ891
