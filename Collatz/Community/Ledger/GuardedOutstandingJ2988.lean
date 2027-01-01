set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2988.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2988, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2988 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2988.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2988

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










/-- Cell 0 at j = 2988: u = 0 + 2988*2 = 5976, B = 3442258, arrivals 71/209. -/
theorem cell0_arrivals :
    iter 71 3442258 = 1 ∧ iter 209 30980321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3442258 ↔ P 30980321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 208, value 2. -/
theorem cell0_meet : iter 208 3442258 = iter 208 30980321 := by
  decide +kernel
/-- Cell 1 at j = 2988: u = 1 + 2988*4 = 11953, B = 6885010, arrivals 145/80. -/
theorem cell1_arrivals :
    iter 145 6885010 = 1 ∧ iter 80 61965089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6885010 ↔ P 61965089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6885010 ≠ iter k 61965089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2988: u = 7 + 2988*8 = 23911, B = 13772818, arrivals 89/127. -/
theorem cell2_arrivals :
    iter 89 13772818 = 1 ∧ iter 127 123955361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13772818 ↔ P 123955361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13772818 = iter 126 123955361 := by
  decide +kernel
/-- Cell 3 at j = 2988: u = 11 + 2988*16 = 47819, B = 27543826, arrivals 155/128. -/
theorem cell3_arrivals :
    iter 155 27543826 = 1 ∧ iter 128 247894433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27543826 ↔ P 247894433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27543826 ≠ iter k 247894433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2988: u = 19 + 2988*32 = 95635, B = 55085842, arrivals 186/94. -/
theorem cell4_arrivals :
    iter 186 55085842 = 1 ∧ iter 94 495772577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55085842 ↔ P 495772577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 55085842 = iter 185 495772577 := by
  decide +kernel
/-- Cell 5 at j = 2988: u = 3 + 2988*64 = 191235, B = 110151442, arrivals 157/92. -/
theorem cell5_arrivals :
    iter 157 110151442 = 1 ∧ iter 92 991362977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110151442 ↔ P 991362977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110151442 ≠ iter k 991362977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2988: u = 99 + 2988*128 = 382563, B = 220356370, arrivals 158/169. -/
theorem cell6_arrivals :
    iter 158 220356370 = 1 ∧ iter 169 1983207329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220356370 ↔ P 1983207329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 220356370 ≠ iter k 1983207329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2988: u = 35 + 2988*256 = 764963, B = 440618770, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 440618770 = 1 ∧ iter 132 3965568929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440618770 ↔ P 3965568929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44111630. -/
theorem cell7_meet : iter 16 440618770 = iter 16 3965568929 := by
  decide +kernel
/-- Cell 8 at j = 2988: u = 419 + 2988*512 = 1530275, B = 881438482, arrivals 87/79. -/
theorem cell8_arrivals :
    iter 87 881438482 = 1 ∧ iter 79 7932946337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881438482 ↔ P 7932946337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 86, value 2. -/
theorem cell8_meet : iter 86 881438482 = iter 86 7932946337 := by
  decide +kernel
/-- Cell 9 at j = 2988: u = 675 + 2988*1024 = 3060387, B = 1762782994, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1762782994 = 1 ∧ iter 134 15865046945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1762782994 ↔ P 15865046945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 11939138. -/
theorem cell9_meet : iter 50 1762782994 = iter 50 15865046945 := by
  decide +kernel
/-- Cell 10 at j = 2988: u = 163 + 2988*2048 = 6119587, B = 3524882194, arrivals 219/97. -/
theorem cell10_arrivals :
    iter 219 3524882194 = 1 ∧ iter 97 31723939745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3524882194 ↔ P 31723939745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3524882194 = iter 218 31723939745 := by
  decide +kernel
/-- Cell 11 at j = 2988: u = 1187 + 2988*4096 = 12240035, B = 7050260242, arrivals 82/163. -/
theorem cell11_arrivals :
    iter 82 7050260242 = 1 ∧ iter 163 63452342177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7050260242 ↔ P 63452342177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7050260242 ≠ iter k 63452342177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2988: u = 7331 + 2988*8192 = 24485027, B = 14103375634, arrivals 102/232. -/
theorem cell12_arrivals :
    iter 102 14103375634 = 1 ∧ iter 232 126930380705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14103375634 ↔ P 126930380705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 14103375634 = iter 231 126930380705 := by
  decide +kernel
/-- Cell 13 at j = 2988: u = 3235 + 2988*16384 = 48958627, B = 28200169234, arrivals 241/287. -/
theorem cell13_arrivals :
    iter 241 28200169234 = 1 ∧ iter 287 253801523105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28200169234 ↔ P 253801523105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 286, value 2. -/
theorem cell13_meet : iter 286 28200169234 = iter 286 253801523105 := by
  decide +kernel
/-- Cell 14 at j = 2988: u = 11427 + 2988*32768 = 97922211, B = 56403193618, arrivals 223/177. -/
theorem cell14_arrivals :
    iter 223 56403193618 = 1 ∧ iter 177 507628742561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56403193618 ↔ P 507628742561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 56403193618 = iter 222 507628742561 := by
  decide +kernel
/-- Cell 16 at j = 2988: u = 27811 + 2988*131072 = 391670947, B = 225602465554, arrivals 168/141. -/
theorem cell16_arrivals :
    iter 168 225602465554 = 1 ∧ iter 141 2030422189985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225602465554 ↔ P 2030422189985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 225602465554 ≠ iter k 2030422189985 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2988: u = 224419 + 2988*262144 = 783510691, B = 451302158098, arrivals 142/226. -/
theorem cell17_arrivals :
    iter 142 451302158098 = 1 ∧ iter 226 4061719422881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451302158098 ↔ P 4061719422881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 451302158098 = iter 225 4061719422881 := by
  decide +kernel
/-- Cell 18 at j = 2988: u = 93347 + 2988*524288 = 1566665891, B = 902399553298, arrivals 227/200. -/
theorem cell18_arrivals :
    iter 227 902399553298 = 1 ∧ iter 200 8121595979681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902399553298 ↔ P 8121595979681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 902399553298 ≠ iter k 8121595979681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2988: u = 409824419 + 2988*452984832 = 1353928502435, B = 779862817402642, arrivals 316/175. -/
theorem cell28_arrivals :
    iter 316 779862817402642 = 1 ∧ iter 175 7018765356623777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779862817402642 ↔ P 7018765356623777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 779862817402642 ≠ iter k 7018765356623777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2988: [1, 3, 5, 6, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6885010 ≠ iter k 61965089 ∧
    iter k 27543826 ≠ iter k 247894433 ∧
    iter k 110151442 ≠ iter k 991362977 ∧
    iter k 220356370 ≠ iter k 1983207329 ∧
    iter k 7050260242 ≠ iter k 63452342177 ∧
    iter k 225602465554 ≠ iter k 2030422189985 ∧
    iter k 902399553298 ≠ iter k 8121595979681 ∧
    iter k 779862817402642 ≠ iter k 7018765356623777 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2988
