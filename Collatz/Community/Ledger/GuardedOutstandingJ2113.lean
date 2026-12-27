set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2113.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2113, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2113 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2113.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2113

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










/-- Cell 0 at j = 2113: u = 0 + 2113*2 = 4226, B = 2434258, arrivals 153/115. -/
theorem cell0_arrivals :
    iter 153 2434258 = 1 ∧ iter 115 21908321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2434258 ↔ P 21908321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2434258 = iter 152 21908321 := by
  decide +kernel
/-- Cell 1 at j = 2113: u = 1 + 2113*4 = 8453, B = 4869010, arrivals 78/154. -/
theorem cell1_arrivals :
    iter 78 4869010 = 1 ∧ iter 154 43821089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4869010 ↔ P 43821089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4869010 = iter 153 43821089 := by
  decide +kernel
/-- Cell 2 at j = 2113: u = 7 + 2113*8 = 16911, B = 9740818, arrivals 147/79. -/
theorem cell2_arrivals :
    iter 147 9740818 = 1 ∧ iter 79 87667361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9740818 ↔ P 87667361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9740818 = iter 146 87667361 := by
  decide +kernel
/-- Cell 3 at j = 2113: u = 11 + 2113*16 = 33819, B = 19479826, arrivals 99/80. -/
theorem cell3_arrivals :
    iter 99 19479826 = 1 ∧ iter 80 175318433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19479826 ↔ P 175318433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19479826 ≠ iter k 175318433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2113: u = 19 + 2113*32 = 67635, B = 38957842, arrivals 133/100. -/
theorem cell4_arrivals :
    iter 133 38957842 = 1 ∧ iter 100 350620577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38957842 ↔ P 350620577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38957842 ≠ iter k 350620577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2113: u = 3 + 2113*64 = 135235, B = 77895442, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 77895442 = 1 ∧ iter 134 701058977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77895442 ↔ P 701058977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 7402331. -/
theorem cell5_meet : iter 24 77895442 = iter 24 701058977 := by
  decide +kernel
/-- Cell 6 at j = 2113: u = 99 + 2113*128 = 270563, B = 155844370, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 155844370 = 1 ∧ iter 86 1402599329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155844370 ↔ P 1402599329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 1388414. -/
theorem cell6_meet : iter 29 155844370 = iter 29 1402599329 := by
  decide +kernel
/-- Cell 7 at j = 2113: u = 35 + 2113*256 = 540963, B = 311594770, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 311594770 = 1 ∧ iter 168 2804352929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311594770 ↔ P 2804352929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 46791992. -/
theorem cell7_meet : iter 17 311594770 = iter 17 2804352929 := by
  decide +kernel
/-- Cell 8 at j = 2113: u = 419 + 2113*512 = 1082275, B = 623390482, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 623390482 = 1 ∧ iter 104 5610514337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623390482 ↔ P 5610514337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 118480421. -/
theorem cell8_meet : iter 23 623390482 = iter 23 5610514337 := by
  decide +kernel
/-- Cell 9 at j = 2113: u = 675 + 2113*1024 = 2164387, B = 1246686994, arrivals 105/124. -/
theorem cell9_arrivals :
    iter 105 1246686994 = 1 ∧ iter 124 11220182945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246686994 ↔ P 11220182945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1246686994 ≠ iter k 11220182945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2113: u = 163 + 2113*2048 = 4327587, B = 2492690194, arrivals 163/193. -/
theorem cell10_arrivals :
    iter 163 2492690194 = 1 ∧ iter 193 22434211745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2492690194 ↔ P 22434211745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2492690194 = iter 192 22434211745 := by
  decide +kernel
/-- Cell 11 at j = 2113: u = 1187 + 2113*4096 = 8656035, B = 4985876242, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 4985876242 = 1 ∧ iter 164 44872886177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4985876242 ↔ P 44872886177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 24985712. -/
theorem cell11_meet : iter 33 4985876242 = iter 33 44872886177 := by
  decide +kernel
/-- Cell 12 at j = 2113: u = 7331 + 2113*8192 = 17317027, B = 9974607634, arrivals 157/249. -/
theorem cell12_arrivals :
    iter 157 9974607634 = 1 ∧ iter 249 89771468705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9974607634 ↔ P 89771468705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 248, value 2. -/
theorem cell12_meet : iter 248 9974607634 = iter 248 89771468705 := by
  decide +kernel
/-- Cell 13 at j = 2113: u = 3235 + 2113*16384 = 34622627, B = 19942633234, arrivals 90/166. -/
theorem cell13_arrivals :
    iter 90 19942633234 = 1 ∧ iter 166 179483699105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19942633234 ↔ P 179483699105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 19942633234 = iter 165 179483699105 := by
  decide +kernel
/-- Cell 14 at j = 2113: u = 11427 + 2113*32768 = 69250211, B = 39888121618, arrivals 94/213. -/
theorem cell14_arrivals :
    iter 94 39888121618 = 1 ∧ iter 213 358993094561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39888121618 ↔ P 358993094561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39888121618 ≠ iter k 358993094561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2113: u = 27811 + 2113*131072 = 276982947, B = 159542177554, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 159542177554 = 1 ∧ iter 131 1435879597985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159542177554 ↔ P 1435879597985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 333884. -/
theorem cell16_meet : iter 68 159542177554 = iter 68 1435879597985 := by
  decide +kernel
/-- Cell 17 at j = 2113: u = 224419 + 2113*262144 = 554134691, B = 319181582098, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 319181582098 = 1 ∧ iter 178 2872634238881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319181582098 ↔ P 2872634238881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 1721. -/
theorem cell17_meet : iter 140 319181582098 = iter 140 2872634238881 := by
  decide +kernel
/-- Cell 18 at j = 2113: u = 93347 + 2113*524288 = 1107913891, B = 638158401298, arrivals 171/198. -/
theorem cell18_arrivals :
    iter 171 638158401298 = 1 ∧ iter 198 5743425611681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638158401298 ↔ P 5743425611681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 638158401298 ≠ iter k 5743425611681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2113: u = 409824419 + 2113*452984832 = 957566774435, B = 551558462074642, arrivals 157/157. -/
theorem cell28_arrivals :
    iter 157 551558462074642 = 1 ∧ iter 157 4964026158671777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551558462074642 ↔ P 4964026158671777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 32390903333. -/
theorem cell28_meet : iter 41 551558462074642 = iter 41 4964026158671777 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2113: [3, 4, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19479826 ≠ iter k 175318433 ∧
    iter k 38957842 ≠ iter k 350620577 ∧
    iter k 1246686994 ≠ iter k 11220182945 ∧
    iter k 39888121618 ≠ iter k 358993094561 ∧
    iter k 638158401298 ≠ iter k 5743425611681 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2113
