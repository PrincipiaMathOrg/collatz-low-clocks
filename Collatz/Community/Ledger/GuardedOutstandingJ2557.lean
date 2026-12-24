set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2557.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2557, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2557 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2557.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2557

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










/-- Cell 0 at j = 2557: u = 0 + 2557*2 = 5114, B = 2945746, arrivals 31/101. -/
theorem cell0_arrivals :
    iter 31 2945746 = 1 ∧ iter 101 26511713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2945746 ↔ P 26511713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2945746 = iter 100 26511713 := by
  decide +kernel
/-- Cell 1 at j = 2557: u = 1 + 2557*4 = 10229, B = 5891986, arrivals 83/159. -/
theorem cell1_arrivals :
    iter 83 5891986 = 1 ∧ iter 159 53027873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5891986 ↔ P 53027873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5891986 = iter 158 53027873 := by
  decide +kernel
/-- Cell 2 at j = 2557: u = 7 + 2557*8 = 20463, B = 11786770, arrivals 68/103. -/
theorem cell2_arrivals :
    iter 68 11786770 = 1 ∧ iter 103 106080929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11786770 ↔ P 106080929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11786770 ≠ iter k 106080929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2557: u = 11 + 2557*16 = 40923, B = 23571730, arrivals 131/85. -/
theorem cell3_arrivals :
    iter 131 23571730 = 1 ∧ iter 85 212145569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23571730 ↔ P 212145569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23571730 = iter 130 212145569 := by
  decide +kernel
/-- Cell 4 at j = 2557: u = 19 + 2557*32 = 81843, B = 47141650, arrivals 86/132. -/
theorem cell4_arrivals :
    iter 86 47141650 = 1 ∧ iter 132 424274849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47141650 ↔ P 424274849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 47141650 = iter 131 424274849 := by
  decide +kernel
/-- Cell 5 at j = 2557: u = 3 + 2557*64 = 163651, B = 94263058, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 94263058 = 1 ∧ iter 163 848367521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94263058 ↔ P 848367521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 90697016. -/
theorem cell5_meet : iter 27 94263058 = iter 27 848367521 := by
  decide +kernel
/-- Cell 6 at j = 2557: u = 99 + 2557*128 = 327395, B = 188579602, arrivals 126/88. -/
theorem cell6_arrivals :
    iter 126 188579602 = 1 ∧ iter 88 1697216417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188579602 ↔ P 1697216417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 188579602 = iter 125 1697216417 := by
  decide +kernel
/-- Cell 7 at j = 2557: u = 35 + 2557*256 = 654627, B = 377065234, arrivals 127/108. -/
theorem cell7_arrivals :
    iter 127 377065234 = 1 ∧ iter 108 3393587105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377065234 ↔ P 3393587105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 377065234 ≠ iter k 3393587105 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2557: u = 419 + 2557*512 = 1309603, B = 754331410, arrivals 147/90. -/
theorem cell8_arrivals :
    iter 147 754331410 = 1 ∧ iter 90 6788982689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754331410 ↔ P 6788982689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 754331410 ≠ iter k 6788982689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2557: u = 675 + 2557*1024 = 2619043, B = 1508568850, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 1508568850 = 1 ∧ iter 167 13577119649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1508568850 ↔ P 13577119649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 6401. -/
theorem cell9_meet : iter 86 1508568850 = iter 86 13577119649 := by
  decide +kernel
/-- Cell 10 at j = 2557: u = 163 + 2557*2048 = 5236899, B = 3016453906, arrivals 130/187. -/
theorem cell10_arrivals :
    iter 130 3016453906 = 1 ∧ iter 187 27148085153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3016453906 ↔ P 27148085153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3016453906 ≠ iter k 27148085153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2557: u = 1187 + 2557*4096 = 10474659, B = 6033403666, arrivals 188/93. -/
theorem cell11_arrivals :
    iter 188 6033403666 = 1 ∧ iter 93 54300632993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6033403666 ↔ P 54300632993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6033403666 ≠ iter k 54300632993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2557: u = 7331 + 2557*8192 = 20954275, B = 12069662482, arrivals 78/216. -/
theorem cell12_arrivals :
    iter 78 12069662482 = 1 ∧ iter 216 108626962337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12069662482 ↔ P 108626962337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12069662482 = iter 215 108626962337 := by
  decide +kernel
/-- Cell 13 at j = 2557: u = 3235 + 2557*16384 = 41897123, B = 24132742930, arrivals 198/171. -/
theorem cell13_arrivals :
    iter 198 24132742930 = 1 ∧ iter 171 217194686369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24132742930 ↔ P 217194686369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24132742930 ≠ iter k 217194686369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2557: u = 11427 + 2557*32768 = 83799203, B = 48268341010, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 48268341010 = 1 ∧ iter 134 434415069089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48268341010 ↔ P 434415069089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 153069140. -/
theorem cell14_meet : iter 40 48268341010 = iter 40 434415069089 := by
  decide +kernel
/-- Cell 16 at j = 2557: u = 27811 + 2557*131072 = 335178915, B = 193063055122, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 193063055122 = 1 ∧ iter 147 1737567496097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193063055122 ↔ P 1737567496097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 92. -/
theorem cell16_meet : iter 134 193063055122 = iter 134 1737567496097 := by
  decide +kernel
/-- Cell 17 at j = 2557: u = 224419 + 2557*262144 = 670526627, B = 386223337234, arrivals 118/229. -/
theorem cell17_arrivals :
    iter 118 386223337234 = 1 ∧ iter 229 3476010035105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386223337234 ↔ P 3476010035105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 386223337234 ≠ iter k 3476010035105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2557: u = 93347 + 2557*524288 = 1340697763, B = 772241911570, arrivals 203/138. -/
theorem cell18_arrivals :
    iter 203 772241911570 = 1 ∧ iter 138 6950177204129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772241911570 ↔ P 6950177204129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 772241911570 ≠ iter k 6950177204129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2557: u = 409824419 + 2557*452984832 = 1158692039843, B = 667406614949650, arrivals 208/227. -/
theorem cell28_arrivals :
    iter 208 667406614949650 = 1 ∧ iter 227 6006659534546849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667406614949650 ↔ P 6006659534546849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 667406614949650 ≠ iter k 6006659534546849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2557: [2, 7, 8, 10, 11, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11786770 ≠ iter k 106080929 ∧
    iter k 377065234 ≠ iter k 3393587105 ∧
    iter k 754331410 ≠ iter k 6788982689 ∧
    iter k 3016453906 ≠ iter k 27148085153 ∧
    iter k 6033403666 ≠ iter k 54300632993 ∧
    iter k 24132742930 ≠ iter k 217194686369 ∧
    iter k 386223337234 ≠ iter k 3476010035105 ∧
    iter k 772241911570 ≠ iter k 6950177204129 ∧
    iter k 667406614949650 ≠ iter k 6006659534546849 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2557
