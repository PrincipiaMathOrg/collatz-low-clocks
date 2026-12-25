set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 262.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 262, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 262 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 262.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ262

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










/-- Cell 0 at j = 262: u = 0 + 262*2 = 524, B = 301906, arrivals 77/150. -/
theorem cell0_arrivals :
    iter 77 301906 = 1 ∧ iter 150 2717153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301906 ↔ P 2717153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 301906 ≠ iter k 2717153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 262: u = 1 + 262*4 = 1049, B = 604306, arrivals 78/94. -/
theorem cell1_arrivals :
    iter 78 604306 = 1 ∧ iter 94 5438753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604306 ↔ P 5438753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 604306 = iter 93 5438753 := by
  decide +kernel
/-- Cell 2 at j = 262: u = 7 + 262*8 = 2103, B = 1211410, arrivals 106/198. -/
theorem cell2_arrivals :
    iter 106 1211410 = 1 ∧ iter 198 10902689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211410 ↔ P 10902689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 1211410 = iter 197 10902689 := by
  decide +kernel
/-- Cell 3 at j = 262: u = 11 + 262*16 = 4203, B = 2421010, arrivals 145/115. -/
theorem cell3_arrivals :
    iter 145 2421010 = 1 ∧ iter 115 21789089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2421010 ↔ P 21789089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 2421010 = iter 144 21789089 := by
  decide +kernel
/-- Cell 4 at j = 262: u = 19 + 262*32 = 8403, B = 4840210, arrivals 54/116. -/
theorem cell4_arrivals :
    iter 54 4840210 = 1 ∧ iter 116 43561889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4840210 ↔ P 43561889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 4840210 = iter 115 43561889 := by
  decide +kernel
/-- Cell 5 at j = 262: u = 3 + 262*64 = 16771, B = 9660178, arrivals 109/174. -/
theorem cell5_arrivals :
    iter 109 9660178 = 1 ∧ iter 174 86941601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9660178 ↔ P 86941601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9660178 ≠ iter k 86941601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 262: u = 99 + 262*128 = 33635, B = 19373842, arrivals 221/164. -/
theorem cell6_arrivals :
    iter 221 19373842 = 1 ∧ iter 164 174364577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19373842 ↔ P 174364577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 19373842 ≠ iter k 174364577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 262: u = 35 + 262*256 = 67107, B = 38653714, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 38653714 = 1 ∧ iter 84 347883425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38653714 ↔ P 347883425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 1154. -/
theorem cell7_meet : iter 61 38653714 = iter 61 347883425 := by
  decide +kernel
/-- Cell 8 at j = 262: u = 419 + 262*512 = 134563, B = 77508370, arrivals 131/158. -/
theorem cell8_arrivals :
    iter 131 77508370 = 1 ∧ iter 158 697575329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77508370 ↔ P 697575329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 77508370 ≠ iter k 697575329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 262: u = 675 + 262*1024 = 268963, B = 154922770, arrivals 121/140. -/
theorem cell9_arrivals :
    iter 121 154922770 = 1 ∧ iter 140 1394304929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154922770 ↔ P 1394304929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 154922770 ≠ iter k 1394304929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 262: u = 163 + 262*2048 = 536739, B = 309161746, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 309161746 = 1 ∧ iter 141 2782455713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309161746 ↔ P 2782455713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 387326. -/
theorem cell10_meet : iter 35 309161746 = iter 35 2782455713 := by
  decide +kernel
/-- Cell 11 at j = 262: u = 1187 + 262*4096 = 1074339, B = 618819346, arrivals 245/153. -/
theorem cell11_arrivals :
    iter 245 618819346 = 1 ∧ iter 153 5569374113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618819346 ↔ P 5569374113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 244, value 2. -/
theorem cell11_meet : iter 244 618819346 = iter 244 5569374113 := by
  decide +kernel
/-- Cell 12 at j = 262: u = 7331 + 262*8192 = 2153635, B = 1240493842, arrivals 143/138. -/
theorem cell12_arrivals :
    iter 143 1240493842 = 1 ∧ iter 138 11164444577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240493842 ↔ P 11164444577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1240493842 ≠ iter k 11164444577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 262: u = 3235 + 262*16384 = 4295843, B = 2474405650, arrivals 144/171. -/
theorem cell13_arrivals :
    iter 144 2474405650 = 1 ∧ iter 171 22269650849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474405650 ↔ P 22269650849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2474405650 ≠ iter k 22269650849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 262: u = 11427 + 262*32768 = 8596643, B = 4951666450, arrivals 164/229. -/
theorem cell14_arrivals :
    iter 164 4951666450 = 1 ∧ iter 229 44564998049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4951666450 ↔ P 44564998049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4951666450 ≠ iter k 44564998049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 262: u = 27811 + 262*131072 = 34368675, B = 19796356882, arrivals 185/204. -/
theorem cell16_arrivals :
    iter 185 19796356882 = 1 ∧ iter 204 178167211937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19796356882 ↔ P 178167211937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 19796356882 ≠ iter k 178167211937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 262: u = 224419 + 262*262144 = 68906147, B = 39689940754, arrivals 129/227. -/
theorem cell17_arrivals :
    iter 129 39689940754 = 1 ∧ iter 227 357209466785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39689940754 ↔ P 357209466785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 39689940754 = iter 226 357209466785 := by
  decide +kernel
/-- Cell 18 at j = 262: u = 93347 + 262*524288 = 137456803, B = 79175118610, arrivals 114/214. -/
theorem cell18_arrivals :
    iter 114 79175118610 = 1 ∧ iter 214 712576067489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79175118610 ↔ P 712576067489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 79175118610 = iter 213 712576067489 := by
  decide +kernel
/-- Cell 28 at j = 262: u = 409824419 + 262*452984832 = 119091850403, B = 68596905832210, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 68596905832210 = 1 ∧ iter 233 617372152489889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68596905832210 ↔ P 617372152489889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 436546100. -/
theorem cell28_meet : iter 87 68596905832210 = iter 87 617372152489889 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 262: [0, 5, 6, 8, 9, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 301906 ≠ iter k 2717153 ∧
    iter k 9660178 ≠ iter k 86941601 ∧
    iter k 19373842 ≠ iter k 174364577 ∧
    iter k 77508370 ≠ iter k 697575329 ∧
    iter k 154922770 ≠ iter k 1394304929 ∧
    iter k 1240493842 ≠ iter k 11164444577 ∧
    iter k 2474405650 ≠ iter k 22269650849 ∧
    iter k 4951666450 ≠ iter k 44564998049 ∧
    iter k 19796356882 ≠ iter k 178167211937 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ262
