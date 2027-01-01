set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4157.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4157, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4157 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4157.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4157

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










/-- Cell 0 at j = 4157: u = 0 + 4157*2 = 8314, B = 4788946, arrivals 154/100. -/
theorem cell0_arrivals :
    iter 154 4788946 = 1 ∧ iter 100 43100513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4788946 ↔ P 43100513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4788946 = iter 153 43100513 := by
  decide +kernel
/-- Cell 1 at j = 4157: u = 1 + 4157*4 = 16629, B = 9578386, arrivals 128/174. -/
theorem cell1_arrivals :
    iter 128 9578386 = 1 ∧ iter 174 86205473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9578386 ↔ P 86205473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9578386 = iter 173 86205473 := by
  decide +kernel
/-- Cell 2 at j = 4157: u = 7 + 4157*8 = 33263, B = 19159570, arrivals 148/175. -/
theorem cell2_arrivals :
    iter 148 19159570 = 1 ∧ iter 175 172436129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19159570 ↔ P 172436129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19159570 ≠ iter k 172436129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4157: u = 11 + 4157*16 = 66523, B = 38317330, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 38317330 = 1 ∧ iter 176 344855969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38317330 ↔ P 344855969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 102527. -/
theorem cell3_meet : iter 45 38317330 = iter 45 344855969 := by
  decide +kernel
/-- Cell 4 at j = 4157: u = 19 + 4157*32 = 133043, B = 76632850, arrivals 177/153. -/
theorem cell4_arrivals :
    iter 177 76632850 = 1 ∧ iter 153 689695649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76632850 ↔ P 689695649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 76632850 = iter 176 689695649 := by
  decide +kernel
/-- Cell 5 at j = 4157: u = 3 + 4157*64 = 266051, B = 153245458, arrivals 224/178. -/
theorem cell5_arrivals :
    iter 224 153245458 = 1 ∧ iter 178 1379209121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153245458 ↔ P 1379209121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 223, value 2. -/
theorem cell5_meet : iter 223 153245458 = iter 223 1379209121 := by
  decide +kernel
/-- Cell 6 at j = 4157: u = 99 + 4157*128 = 532195, B = 306544402, arrivals 179/160. -/
theorem cell6_arrivals :
    iter 179 306544402 = 1 ∧ iter 160 2758899617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306544402 ↔ P 2758899617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 306544402 ≠ iter k 2758899617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4157: u = 35 + 4157*256 = 1064227, B = 612994834, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 612994834 = 1 ∧ iter 104 5516953505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612994834 ↔ P 5516953505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 29126162. -/
theorem cell7_meet : iter 25 612994834 = iter 25 5516953505 := by
  decide +kernel
/-- Cell 8 at j = 4157: u = 419 + 4157*512 = 2128803, B = 1226190610, arrivals 135/105. -/
theorem cell8_arrivals :
    iter 135 1226190610 = 1 ∧ iter 105 11035715489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226190610 ↔ P 11035715489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 1226190610 = iter 134 11035715489 := by
  decide +kernel
/-- Cell 9 at j = 4157: u = 675 + 4157*1024 = 4257443, B = 2452287250, arrivals 136/220. -/
theorem cell9_arrivals :
    iter 136 2452287250 = 1 ∧ iter 220 22070585249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2452287250 ↔ P 22070585249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 2452287250 = iter 219 22070585249 := by
  decide +kernel
/-- Cell 10 at j = 4157: u = 163 + 4157*2048 = 8513699, B = 4903890706, arrivals 159/183. -/
theorem cell10_arrivals :
    iter 159 4903890706 = 1 ∧ iter 183 44135016353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4903890706 ↔ P 44135016353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4903890706 = iter 182 44135016353 := by
  decide +kernel
/-- Cell 11 at j = 4157: u = 1187 + 4157*4096 = 17028259, B = 9808277266, arrivals 203/108. -/
theorem cell11_arrivals :
    iter 203 9808277266 = 1 ∧ iter 108 88274495393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9808277266 ↔ P 88274495393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9808277266 ≠ iter k 88274495393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4157: u = 7331 + 4157*8192 = 34061475, B = 19619409682, arrivals 223/223. -/
theorem cell12_arrivals :
    iter 223 19619409682 = 1 ∧ iter 223 176574687137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19619409682 ↔ P 176574687137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2288. -/
theorem cell12_meet : iter 153 19619409682 = iter 153 176574687137 := by
  decide +kernel
/-- Cell 13 at j = 4157: u = 3235 + 4157*16384 = 68111523, B = 39232237330, arrivals 110/186. -/
theorem cell13_arrivals :
    iter 110 39232237330 = 1 ∧ iter 186 353090135969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39232237330 ↔ P 353090135969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 39232237330 = iter 185 353090135969 := by
  decide +kernel
/-- Cell 14 at j = 4157: u = 11427 + 4157*32768 = 136228003, B = 78467329810, arrivals 206/163. -/
theorem cell14_arrivals :
    iter 206 78467329810 = 1 ∧ iter 163 706205968289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78467329810 ↔ P 706205968289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78467329810 ≠ iter k 706205968289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4157: u = 27811 + 4157*131072 = 544894115, B = 313859010322, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 313859010322 = 1 ∧ iter 113 2824731092897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313859010322 ↔ P 2824731092897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 344. -/
theorem cell16_meet : iter 90 313859010322 = iter 90 2824731092897 := by
  decide +kernel
/-- Cell 17 at j = 4157: u = 224419 + 4157*262144 = 1089957027, B = 627815247634, arrivals 190/190. -/
theorem cell17_arrivals :
    iter 190 627815247634 = 1 ∧ iter 190 5650337228705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627815247634 ↔ P 5650337228705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 1313867. -/
theorem cell17_meet : iter 68 627815247634 = iter 68 5650337228705 := by
  decide +kernel
/-- Cell 18 at j = 4157: u = 93347 + 4157*524288 = 2179558563, B = 1255425732370, arrivals 172/210. -/
theorem cell18_arrivals :
    iter 172 1255425732370 = 1 ∧ iter 210 11298831591329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255425732370 ↔ P 11298831591329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1255425732370 = iter 209 11298831591329 := by
  decide +kernel
/-- Cell 28 at j = 4157: u = 409824419 + 4157*452984832 = 1883467771043, B = 1084877436120850, arrivals 261/242. -/
theorem cell28_arrivals :
    iter 261 1084877436120850 = 1 ∧ iter 242 9763896925087649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084877436120850 ↔ P 9763896925087649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1084877436120850 ≠ iter k 9763896925087649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 4157: [2, 6, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19159570 ≠ iter k 172436129 ∧
    iter k 306544402 ≠ iter k 2758899617 ∧
    iter k 9808277266 ≠ iter k 88274495393 ∧
    iter k 78467329810 ≠ iter k 706205968289 ∧
    iter k 1084877436120850 ≠ iter k 9763896925087649 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4157
