set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1847.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1847, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1847 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1847.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1847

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










/-- Cell 0 at j = 1847: u = 0 + 1847*2 = 3694, B = 2127826, arrivals 91/175. -/
theorem cell0_arrivals :
    iter 91 2127826 = 1 ∧ iter 175 19150433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2127826 ↔ P 19150433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2127826 = iter 174 19150433 := by
  decide +kernel
/-- Cell 1 at j = 1847: u = 1 + 1847*4 = 7389, B = 4256146, arrivals 84/157. -/
theorem cell1_arrivals :
    iter 84 4256146 = 1 ∧ iter 157 38305313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4256146 ↔ P 38305313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4256146 ≠ iter k 38305313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1847: u = 7 + 1847*8 = 14783, B = 8515090, arrivals 177/158. -/
theorem cell2_arrivals :
    iter 177 8515090 = 1 ∧ iter 158 76635809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8515090 ↔ P 76635809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8515090 ≠ iter k 76635809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1847: u = 11 + 1847*16 = 29563, B = 17028370, arrivals 178/75. -/
theorem cell3_arrivals :
    iter 178 17028370 = 1 ∧ iter 75 153255329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17028370 ↔ P 153255329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17028370 ≠ iter k 153255329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1847: u = 19 + 1847*32 = 59123, B = 34054930, arrivals 106/133. -/
theorem cell4_arrivals :
    iter 106 34054930 = 1 ∧ iter 133 306494369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34054930 ↔ P 306494369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34054930 ≠ iter k 306494369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1847: u = 3 + 1847*64 = 118211, B = 68089618, arrivals 237/134. -/
theorem cell5_arrivals :
    iter 237 68089618 = 1 ∧ iter 134 612806561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68089618 ↔ P 612806561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68089618 ≠ iter k 612806561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1847: u = 99 + 1847*128 = 236515, B = 136232722, arrivals 227/200. -/
theorem cell6_arrivals :
    iter 227 136232722 = 1 ∧ iter 200 1226094497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136232722 ↔ P 1226094497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 136232722 ≠ iter k 1226094497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1847: u = 35 + 1847*256 = 472867, B = 272371474, arrivals 163/209. -/
theorem cell7_arrivals :
    iter 163 272371474 = 1 ∧ iter 209 2451343265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272371474 ↔ P 2451343265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 208, value 2. -/
theorem cell7_meet : iter 208 272371474 = iter 208 2451343265 := by
  decide +kernel
/-- Cell 8 at j = 1847: u = 419 + 1847*512 = 946083, B = 544943890, arrivals 183/107. -/
theorem cell8_arrivals :
    iter 183 544943890 = 1 ∧ iter 107 4904495009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544943890 ↔ P 4904495009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 544943890 = iter 182 4904495009 := by
  decide +kernel
/-- Cell 9 at j = 1847: u = 675 + 1847*1024 = 1892003, B = 1089793810, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 1089793810 = 1 ∧ iter 165 9808144289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089793810 ↔ P 9808144289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 11506898. -/
theorem cell9_meet : iter 24 1089793810 = iter 24 9808144289 := by
  decide +kernel
/-- Cell 10 at j = 1847: u = 163 + 1847*2048 = 3782819, B = 2178903826, arrivals 185/185. -/
theorem cell10_arrivals :
    iter 185 2178903826 = 1 ∧ iter 185 19610134433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2178903826 ↔ P 19610134433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 695. -/
theorem cell10_meet : iter 104 2178903826 = iter 104 19610134433 := by
  decide +kernel
/-- Cell 11 at j = 1847: u = 1187 + 1847*4096 = 7566499, B = 4358303506, arrivals 167/102. -/
theorem cell11_arrivals :
    iter 167 4358303506 = 1 ∧ iter 102 39224731553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4358303506 ↔ P 39224731553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4358303506 ≠ iter k 39224731553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1847: u = 7331 + 1847*8192 = 15137955, B = 8719462162, arrivals 187/233. -/
theorem cell12_arrivals :
    iter 187 8719462162 = 1 ∧ iter 233 78475159457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8719462162 ↔ P 78475159457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 8719462162 = iter 232 78475159457 := by
  decide +kernel
/-- Cell 13 at j = 1847: u = 3235 + 1847*16384 = 30264483, B = 17432342290, arrivals 188/85. -/
theorem cell13_arrivals :
    iter 188 17432342290 = 1 ∧ iter 85 156891080609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17432342290 ↔ P 156891080609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17432342290 ≠ iter k 156891080609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1847: u = 11427 + 1847*32768 = 60533923, B = 34867539730, arrivals 165/227. -/
theorem cell14_arrivals :
    iter 165 34867539730 = 1 ∧ iter 227 313807857569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34867539730 ↔ P 313807857569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 34867539730 = iter 226 313807857569 := by
  decide +kernel
/-- Cell 16 at j = 1847: u = 27811 + 1847*131072 = 242117795, B = 139459850002, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 139459850002 = 1 ∧ iter 118 1255138650017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139459850002 ↔ P 1255138650017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 155305523. -/
theorem cell16_meet : iter 32 139459850002 = iter 32 1255138650017 := by
  decide +kernel
/-- Cell 17 at j = 1847: u = 224419 + 1847*262144 = 484404387, B = 279016926994, arrivals 192/119. -/
theorem cell17_arrivals :
    iter 192 279016926994 = 1 ∧ iter 119 2511152342945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279016926994 ↔ P 2511152342945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 279016926994 ≠ iter k 2511152342945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1847: u = 93347 + 1847*524288 = 968453283, B = 557829091090, arrivals 193/212. -/
theorem cell18_arrivals :
    iter 193 557829091090 = 1 ∧ iter 212 5020461819809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557829091090 ↔ P 5020461819809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 557829091090 ≠ iter k 5020461819809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1847: u = 409824419 + 1847*452984832 = 837072809123, B = 482153938054930, arrivals 174/174. -/
theorem cell28_arrivals :
    iter 174 482153938054930 = 1 ∧ iter 174 4339385442494369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482153938054930 ↔ P 4339385442494369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 56630086103. -/
theorem cell28_meet : iter 40 482153938054930 = iter 40 4339385442494369 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1847: [1, 2, 3, 4, 5, 6, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4256146 ≠ iter k 38305313 ∧
    iter k 8515090 ≠ iter k 76635809 ∧
    iter k 17028370 ≠ iter k 153255329 ∧
    iter k 34054930 ≠ iter k 306494369 ∧
    iter k 68089618 ≠ iter k 612806561 ∧
    iter k 136232722 ≠ iter k 1226094497 ∧
    iter k 4358303506 ≠ iter k 39224731553 ∧
    iter k 17432342290 ≠ iter k 156891080609 ∧
    iter k 279016926994 ≠ iter k 2511152342945 ∧
    iter k 557829091090 ≠ iter k 5020461819809 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1847
