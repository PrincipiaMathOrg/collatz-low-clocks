set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3309.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3309, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3309 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3309.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3309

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










/-- Cell 0 at j = 3309: u = 0 + 3309*2 = 6618, B = 3812050, arrivals 57/122. -/
theorem cell0_arrivals :
    iter 57 3812050 = 1 ∧ iter 122 34308449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3812050 ↔ P 34308449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3812050 ≠ iter k 34308449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3309: u = 1 + 3309*4 = 13237, B = 7624594, arrivals 104/180. -/
theorem cell1_arrivals :
    iter 104 7624594 = 1 ∧ iter 180 68621345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7624594 ↔ P 68621345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 7624594 = iter 179 68621345 := by
  decide +kernel
/-- Cell 2 at j = 3309: u = 7 + 3309*8 = 26479, B = 15251986, arrivals 162/143. -/
theorem cell2_arrivals :
    iter 162 15251986 = 1 ∧ iter 143 137267873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15251986 ↔ P 137267873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15251986 ≠ iter k 137267873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3309: u = 11 + 3309*16 = 52955, B = 30502162, arrivals 163/106. -/
theorem cell3_arrivals :
    iter 163 30502162 = 1 ∧ iter 106 274519457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30502162 ↔ P 274519457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30502162 ≠ iter k 274519457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3309: u = 19 + 3309*32 = 105907, B = 61002514, arrivals 107/145. -/
theorem cell4_arrivals :
    iter 107 61002514 = 1 ∧ iter 145 549022625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61002514 ↔ P 549022625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 61002514 = iter 144 549022625 := by
  decide +kernel
/-- Cell 5 at j = 3309: u = 3 + 3309*64 = 211779, B = 121984786, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 121984786 = 1 ∧ iter 92 1097863073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121984786 ↔ P 1097863073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 26082224. -/
theorem cell5_meet : iter 26 121984786 = iter 26 1097863073 := by
  decide +kernel
/-- Cell 6 at j = 3309: u = 99 + 3309*128 = 423651, B = 244023058, arrivals 109/128. -/
theorem cell6_arrivals :
    iter 109 244023058 = 1 ∧ iter 128 2196207521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244023058 ↔ P 2196207521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 244023058 ≠ iter k 2196207521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3309: u = 35 + 3309*256 = 847139, B = 487952146, arrivals 205/110. -/
theorem cell7_arrivals :
    iter 205 487952146 = 1 ∧ iter 110 4391569313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487952146 ↔ P 4391569313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 487952146 ≠ iter k 4391569313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3309: u = 419 + 3309*512 = 1694627, B = 976105234, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 976105234 = 1 ∧ iter 111 8784947105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976105234 ↔ P 8784947105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 19566218. -/
theorem cell8_meet : iter 31 976105234 = iter 31 8784947105 := by
  decide +kernel
/-- Cell 9 at j = 3309: u = 675 + 3309*1024 = 3389091, B = 1952116498, arrivals 66/150. -/
theorem cell9_arrivals :
    iter 66 1952116498 = 1 ∧ iter 150 17569048481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1952116498 ↔ P 17569048481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 1952116498 = iter 149 17569048481 := by
  decide +kernel
/-- Cell 10 at j = 3309: u = 163 + 3309*2048 = 6776995, B = 3903549202, arrivals 208/132. -/
theorem cell10_arrivals :
    iter 208 3903549202 = 1 ∧ iter 132 35131942817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3903549202 ↔ P 35131942817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3903549202 = iter 207 35131942817 := by
  decide +kernel
/-- Cell 11 at j = 3309: u = 1187 + 3309*4096 = 13554851, B = 7807594258, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7807594258 = 1 ∧ iter 190 70268348321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7807594258 ↔ P 70268348321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 49519073. -/
theorem cell11_meet : iter 39 7807594258 = iter 39 70268348321 := by
  decide +kernel
/-- Cell 12 at j = 3309: u = 7331 + 3309*8192 = 27114659, B = 15618043666, arrivals 172/153. -/
theorem cell12_arrivals :
    iter 172 15618043666 = 1 ∧ iter 153 140562392993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15618043666 ↔ P 140562392993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15618043666 ≠ iter k 140562392993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3309: u = 3235 + 3309*16384 = 54217891, B = 31229505298, arrivals 257/257. -/
theorem cell13_arrivals :
    iter 257 31229505298 = 1 ∧ iter 257 281065547681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31229505298 ↔ P 281065547681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 20. -/
theorem cell13_meet : iter 251 31229505298 = iter 251 281065547681 := by
  decide +kernel
/-- Cell 14 at j = 3309: u = 11427 + 3309*32768 = 108440739, B = 62461865746, arrivals 155/117. -/
theorem cell14_arrivals :
    iter 155 62461865746 = 1 ∧ iter 117 562156791713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62461865746 ↔ P 562156791713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 62461865746 = iter 154 562156791713 := by
  decide +kernel
/-- Cell 16 at j = 3309: u = 27811 + 3309*131072 = 433745059, B = 249837154066, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 249837154066 = 1 ∧ iter 176 2248534386593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249837154066 ↔ P 2248534386593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 697133. -/
theorem cell16_meet : iter 66 249837154066 = iter 66 2248534386593 := by
  decide +kernel
/-- Cell 17 at j = 3309: u = 224419 + 3309*262144 = 867658915, B = 499771535122, arrivals 120/158. -/
theorem cell17_arrivals :
    iter 120 499771535122 = 1 ∧ iter 158 4497943816097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499771535122 ↔ P 4497943816097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 499771535122 = iter 157 4497943816097 := by
  decide +kernel
/-- Cell 18 at j = 3309: u = 93347 + 3309*524288 = 1734962339, B = 999338307346, arrivals 140/197. -/
theorem cell18_arrivals :
    iter 140 999338307346 = 1 ∧ iter 197 8994044766113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999338307346 ↔ P 8994044766113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 999338307346 ≠ iter k 8994044766113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3309: u = 409824419 + 3309*452984832 = 1499336633507, B = 863617900900114, arrivals 164/210. -/
theorem cell28_arrivals :
    iter 164 863617900900114 = 1 ∧ iter 210 7772561108101025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863617900900114 ↔ P 7772561108101025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 863617900900114 = iter 209 7772561108101025 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3309: [0, 2, 3, 6, 7, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3812050 ≠ iter k 34308449 ∧
    iter k 15251986 ≠ iter k 137267873 ∧
    iter k 30502162 ≠ iter k 274519457 ∧
    iter k 244023058 ≠ iter k 2196207521 ∧
    iter k 487952146 ≠ iter k 4391569313 ∧
    iter k 15618043666 ≠ iter k 140562392993 ∧
    iter k 999338307346 ≠ iter k 8994044766113 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3309
