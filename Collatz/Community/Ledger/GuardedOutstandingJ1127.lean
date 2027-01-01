set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1127.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1127, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1127 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1127.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1127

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










/-- Cell 0 at j = 1127: u = 0 + 1127*2 = 2254, B = 1298386, arrivals 106/133. -/
theorem cell0_arrivals :
    iter 106 1298386 = 1 ∧ iter 133 11685473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1298386 ↔ P 11685473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1298386 ≠ iter k 11685473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1127: u = 1 + 1127*4 = 4509, B = 2597266, arrivals 66/150. -/
theorem cell1_arrivals :
    iter 66 2597266 = 1 ∧ iter 150 23375393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2597266 ↔ P 23375393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 2597266 = iter 149 23375393 := by
  decide +kernel
/-- Cell 2 at j = 1127: u = 7 + 1127*8 = 9023, B = 5197330, arrivals 105/108. -/
theorem cell2_arrivals :
    iter 105 5197330 = 1 ∧ iter 108 46775969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5197330 ↔ P 46775969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5197330 ≠ iter k 46775969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1127: u = 11 + 1127*16 = 18043, B = 10392850, arrivals 52/171. -/
theorem cell3_arrivals :
    iter 52 10392850 = 1 ∧ iter 171 93535649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10392850 ↔ P 93535649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10392850 ≠ iter k 93535649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1127: u = 19 + 1127*32 = 36083, B = 20783890, arrivals 145/107. -/
theorem cell4_arrivals :
    iter 145 20783890 = 1 ∧ iter 107 187055009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20783890 ↔ P 187055009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 20783890 = iter 144 187055009 := by
  decide +kernel
/-- Cell 5 at j = 1127: u = 3 + 1127*64 = 72131, B = 41547538, arrivals 81/138. -/
theorem cell5_arrivals :
    iter 81 41547538 = 1 ∧ iter 138 373927841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41547538 ↔ P 373927841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41547538 ≠ iter k 373927841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1127: u = 99 + 1127*128 = 144355, B = 83148562, arrivals 90/109. -/
theorem cell6_arrivals :
    iter 90 83148562 = 1 ∧ iter 109 748337057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83148562 ↔ P 748337057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 83148562 ≠ iter k 748337057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1127: u = 35 + 1127*256 = 288547, B = 166203154, arrivals 110/75. -/
theorem cell7_arrivals :
    iter 110 166203154 = 1 ∧ iter 75 1495828385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166203154 ↔ P 1495828385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 166203154 ≠ iter k 1495828385 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1127: u = 419 + 1127*512 = 577443, B = 332607250, arrivals 111/214. -/
theorem cell8_arrivals :
    iter 111 332607250 = 1 ∧ iter 214 2993465249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332607250 ↔ P 2993465249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 332607250 ≠ iter k 2993465249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1127: u = 675 + 1127*1024 = 1154723, B = 665120530, arrivals 180/158. -/
theorem cell9_arrivals :
    iter 180 665120530 = 1 ∧ iter 158 5986084769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665120530 ↔ P 5986084769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 665120530 = iter 179 5986084769 := by
  decide +kernel
/-- Cell 10 at j = 1127: u = 163 + 1127*2048 = 2308259, B = 1329557266, arrivals 143/281. -/
theorem cell10_arrivals :
    iter 143 1329557266 = 1 ∧ iter 281 11966015393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1329557266 ↔ P 11966015393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 280, value 2. -/
theorem cell10_meet : iter 280 1329557266 = iter 280 11966015393 := by
  decide +kernel
/-- Cell 11 at j = 1127: u = 1187 + 1127*4096 = 4617379, B = 2659610386, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 2659610386 = 1 ∧ iter 125 23936493473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2659610386 ↔ P 23936493473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 1100. -/
theorem cell11_meet : iter 64 2659610386 = iter 64 23936493473 := by
  decide +kernel
/-- Cell 12 at j = 1127: u = 7331 + 1127*8192 = 9239715, B = 5322075922, arrivals 118/172. -/
theorem cell12_arrivals :
    iter 118 5322075922 = 1 ∧ iter 172 47898683297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5322075922 ↔ P 47898683297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 5322075922 = iter 171 47898683297 := by
  decide +kernel
/-- Cell 13 at j = 1127: u = 3235 + 1127*16384 = 18468003, B = 10637569810, arrivals 146/230. -/
theorem cell13_arrivals :
    iter 146 10637569810 = 1 ∧ iter 230 95738128289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10637569810 ↔ P 95738128289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 10637569810 = iter 229 95738128289 := by
  decide +kernel
/-- Cell 14 at j = 1127: u = 11427 + 1127*32768 = 36940963, B = 21277994770, arrivals 247/247. -/
theorem cell14_arrivals :
    iter 247 21277994770 = 1 ∧ iter 247 191501952929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21277994770 ↔ P 191501952929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 864681257. -/
theorem cell14_meet : iter 49 21277994770 = iter 49 191501952929 := by
  decide +kernel
/-- Cell 16 at j = 1127: u = 27811 + 1127*131072 = 147745955, B = 85101670162, arrivals 168/133. -/
theorem cell16_arrivals :
    iter 168 85101670162 = 1 ∧ iter 133 765915031457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85101670162 ↔ P 765915031457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 85101670162 ≠ iter k 765915031457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1127: u = 224419 + 1127*262144 = 295660707, B = 170300567314, arrivals 158/185. -/
theorem cell17_arrivals :
    iter 158 170300567314 = 1 ∧ iter 185 1532705105825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170300567314 ↔ P 1532705105825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 170300567314 ≠ iter k 1532705105825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1127: u = 93347 + 1127*524288 = 590965923, B = 340396371730, arrivals 121/124. -/
theorem cell18_arrivals :
    iter 121 340396371730 = 1 ∧ iter 124 3063567345569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340396371730 ↔ P 3063567345569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 340396371730 ≠ iter k 3063567345569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1127: u = 409824419 + 1127*452984832 = 510923730083, B = 294292068527890, arrivals 172/237. -/
theorem cell28_arrivals :
    iter 172 294292068527890 = 1 ∧ iter 237 2648628616751009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294292068527890 ↔ P 2648628616751009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 294292068527890 ≠ iter k 2648628616751009 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1127: [0, 2, 3, 5, 6, 7, 8, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1298386 ≠ iter k 11685473 ∧
    iter k 5197330 ≠ iter k 46775969 ∧
    iter k 10392850 ≠ iter k 93535649 ∧
    iter k 41547538 ≠ iter k 373927841 ∧
    iter k 83148562 ≠ iter k 748337057 ∧
    iter k 166203154 ≠ iter k 1495828385 ∧
    iter k 332607250 ≠ iter k 2993465249 ∧
    iter k 85101670162 ≠ iter k 765915031457 ∧
    iter k 170300567314 ≠ iter k 1532705105825 ∧
    iter k 340396371730 ≠ iter k 3063567345569 ∧
    iter k 294292068527890 ≠ iter k 2648628616751009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1127
