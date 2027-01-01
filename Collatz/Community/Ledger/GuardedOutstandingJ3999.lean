set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3999.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3999, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3999 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3999.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3999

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










/-- Cell 0 at j = 3999: u = 0 + 3999*2 = 7998, B = 4606930, arrivals 146/122. -/
theorem cell0_arrivals :
    iter 146 4606930 = 1 ∧ iter 122 41462369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4606930 ↔ P 41462369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4606930 = iter 145 41462369 := by
  decide +kernel
/-- Cell 1 at j = 3999: u = 1 + 3999*4 = 15997, B = 9214354, arrivals 74/185. -/
theorem cell1_arrivals :
    iter 74 9214354 = 1 ∧ iter 185 82929185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9214354 ↔ P 82929185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9214354 ≠ iter k 82929185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3999: u = 7 + 3999*8 = 31999, B = 18431506, arrivals 124/148. -/
theorem cell2_arrivals :
    iter 124 18431506 = 1 ∧ iter 148 165883553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18431506 ↔ P 165883553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18431506 = iter 147 165883553 := by
  decide +kernel
/-- Cell 3 at j = 3999: u = 11 + 3999*16 = 63995, B = 36861202, arrivals 76/125. -/
theorem cell3_arrivals :
    iter 76 36861202 = 1 ∧ iter 125 331750817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36861202 ↔ P 331750817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36861202 ≠ iter k 331750817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3999: u = 19 + 3999*32 = 127987, B = 73720594, arrivals 74/158. -/
theorem cell4_arrivals :
    iter 74 73720594 = 1 ∧ iter 158 663485345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73720594 ↔ P 663485345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 73720594 = iter 157 663485345 := by
  decide +kernel
/-- Cell 5 at j = 3999: u = 3 + 3999*64 = 255939, B = 147420946, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 147420946 = 1 ∧ iter 127 1326788513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147420946 ↔ P 1326788513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 89760593. -/
theorem cell5_meet : iter 34 147420946 = iter 34 1326788513 := by
  decide +kernel
/-- Cell 6 at j = 3999: u = 99 + 3999*128 = 511971, B = 294895378, arrivals 198/171. -/
theorem cell6_arrivals :
    iter 198 294895378 = 1 ∧ iter 171 2654058401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294895378 ↔ P 2654058401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 294895378 ≠ iter k 2654058401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3999: u = 35 + 3999*256 = 1023779, B = 589696786, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 589696786 = 1 ∧ iter 153 5307271073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589696786 ↔ P 5307271073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 132831596. -/
theorem cell7_meet : iter 18 589696786 = iter 18 5307271073 := by
  decide +kernel
/-- Cell 8 at j = 3999: u = 419 + 3999*512 = 2047907, B = 1179594514, arrivals 173/108. -/
theorem cell8_arrivals :
    iter 173 1179594514 = 1 ∧ iter 108 10616350625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179594514 ↔ P 10616350625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1179594514 ≠ iter k 10616350625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3999: u = 675 + 3999*1024 = 4095651, B = 2359095058, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2359095058 = 1 ∧ iter 155 21231855521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2359095058 ↔ P 21231855521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 27740. -/
theorem cell9_meet : iter 56 2359095058 = iter 56 21231855521 := by
  decide +kernel
/-- Cell 10 at j = 3999: u = 163 + 3999*2048 = 8190115, B = 4717506322, arrivals 202/194. -/
theorem cell10_arrivals :
    iter 202 4717506322 = 1 ∧ iter 194 42457556897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4717506322 ↔ P 42457556897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 4717506322 = iter 201 42457556897 := by
  decide +kernel
/-- Cell 11 at j = 3999: u = 1187 + 3999*4096 = 16381091, B = 9435508498, arrivals 233/195. -/
theorem cell11_arrivals :
    iter 233 9435508498 = 1 ∧ iter 195 84919576481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9435508498 ↔ P 84919576481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 9435508498 = iter 232 84919576481 := by
  decide +kernel
/-- Cell 12 at j = 3999: u = 7331 + 3999*8192 = 32767139, B = 18873872146, arrivals 158/112. -/
theorem cell12_arrivals :
    iter 158 18873872146 = 1 ∧ iter 112 169864849313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18873872146 ↔ P 169864849313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18873872146 = iter 157 169864849313 := by
  decide +kernel
/-- Cell 13 at j = 3999: u = 3235 + 3999*16384 = 65522851, B = 37741162258, arrivals 159/205. -/
theorem cell13_arrivals :
    iter 159 37741162258 = 1 ∧ iter 205 339670460321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37741162258 ↔ P 339670460321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 37741162258 = iter 204 339670460321 := by
  decide +kernel
/-- Cell 14 at j = 3999: u = 11427 + 3999*32768 = 131050659, B = 75485179666, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 75485179666 = 1 ∧ iter 206 679366616993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75485179666 ↔ P 679366616993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 97, value 38000. -/
theorem cell14_meet : iter 97 75485179666 = iter 97 679366616993 := by
  decide +kernel
/-- Cell 16 at j = 3999: u = 27811 + 3999*131072 = 524184739, B = 301930409746, arrivals 208/189. -/
theorem cell16_arrivals :
    iter 208 301930409746 = 1 ∧ iter 189 2717373687713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301930409746 ↔ P 2717373687713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 301930409746 ≠ iter k 2717373687713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3999: u = 224419 + 3999*262144 = 1048538275, B = 603958046482, arrivals 201/190. -/
theorem cell17_arrivals :
    iter 201 603958046482 = 1 ∧ iter 190 5435622418337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603958046482 ↔ P 5435622418337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 603958046482 ≠ iter k 5435622418337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3999: u = 93347 + 3999*524288 = 2096721059, B = 1207711330066, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1207711330066 = 1 ∧ iter 210 10869401970593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207711330066 ↔ P 10869401970593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 110, value 6014. -/
theorem cell18_meet : iter 110 1207711330066 = iter 110 10869401970593 := by
  decide +kernel
/-- Cell 28 at j = 3999: u = 409824419 + 3999*452984832 = 1811896167587, B = 1043652192530194, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 1043652192530194 = 1 ∧ iter 229 9392869732771745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043652192530194 ↔ P 9392869732771745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 206852643317. -/
theorem cell28_meet : iter 44 1043652192530194 = iter 44 9392869732771745 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3999: [1, 3, 6, 8, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9214354 ≠ iter k 82929185 ∧
    iter k 36861202 ≠ iter k 331750817 ∧
    iter k 294895378 ≠ iter k 2654058401 ∧
    iter k 1179594514 ≠ iter k 10616350625 ∧
    iter k 301930409746 ≠ iter k 2717373687713 ∧
    iter k 603958046482 ≠ iter k 5435622418337 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3999
