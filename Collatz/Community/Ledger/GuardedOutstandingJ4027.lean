set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4027.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4027, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4027 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4027.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4027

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










/-- Cell 0 at j = 4027: u = 0 + 4027*2 = 8054, B = 4639186, arrivals 70/230. -/
theorem cell0_arrivals :
    iter 70 4639186 = 1 ∧ iter 230 41752673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4639186 ↔ P 41752673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 229, value 2. -/
theorem cell0_meet : iter 229 4639186 = iter 229 41752673 := by
  decide +kernel
/-- Cell 1 at j = 4027: u = 1 + 4027*4 = 16109, B = 9278866, arrivals 63/231. -/
theorem cell1_arrivals :
    iter 63 9278866 = 1 ∧ iter 231 83509793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9278866 ↔ P 83509793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 230, value 2. -/
theorem cell1_meet : iter 230 9278866 = iter 230 83509793 := by
  decide +kernel
/-- Cell 2 at j = 4027: u = 7 + 4027*8 = 32223, B = 18560530, arrivals 72/194. -/
theorem cell2_arrivals :
    iter 72 18560530 = 1 ∧ iter 194 167044769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18560530 ↔ P 167044769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 193, value 2. -/
theorem cell2_meet : iter 193 18560530 = iter 193 167044769 := by
  decide +kernel
/-- Cell 3 at j = 4027: u = 11 + 4027*16 = 64443, B = 37119250, arrivals 233/168. -/
theorem cell3_arrivals :
    iter 233 37119250 = 1 ∧ iter 168 334073249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37119250 ↔ P 334073249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37119250 ≠ iter k 334073249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4027: u = 19 + 4027*32 = 128883, B = 74236690, arrivals 74/142. -/
theorem cell4_arrivals :
    iter 74 74236690 = 1 ∧ iter 142 668130209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74236690 ↔ P 668130209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 74236690 = iter 141 668130209 := by
  decide +kernel
/-- Cell 5 at j = 4027: u = 3 + 4027*64 = 257731, B = 148453138, arrivals 75/254. -/
theorem cell5_arrivals :
    iter 75 148453138 = 1 ∧ iter 254 1336078241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148453138 ↔ P 1336078241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148453138 ≠ iter k 1336078241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4027: u = 99 + 4027*128 = 515555, B = 296959762, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 296959762 = 1 ∧ iter 114 2672637857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296959762 ↔ P 2672637857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 2011277. -/
theorem cell6_meet : iter 50 296959762 = iter 50 2672637857 := by
  decide +kernel
/-- Cell 7 at j = 4027: u = 35 + 4027*256 = 1030947, B = 593825554, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 593825554 = 1 ∧ iter 145 5344429985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593825554 ↔ P 5344429985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 1154. -/
theorem cell7_meet : iter 122 593825554 = iter 122 5344429985 := by
  decide +kernel
/-- Cell 8 at j = 4027: u = 419 + 4027*512 = 2062243, B = 1187852050, arrivals 200/165. -/
theorem cell8_arrivals :
    iter 200 1187852050 = 1 ∧ iter 165 10690668449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187852050 ↔ P 10690668449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1187852050 ≠ iter k 10690668449 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4027: u = 675 + 4027*1024 = 4124323, B = 2375610130, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 2375610130 = 1 ∧ iter 131 21380491169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2375610130 ↔ P 21380491169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 7274. -/
theorem cell9_meet : iter 115 2375610130 = iter 115 21380491169 := by
  decide +kernel
/-- Cell 10 at j = 4027: u = 163 + 4027*2048 = 8247459, B = 4750536466, arrivals 156/240. -/
theorem cell10_arrivals :
    iter 156 4750536466 = 1 ∧ iter 240 42754828193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4750536466 ↔ P 42754828193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4750536466 = iter 239 42754828193 := by
  decide +kernel
/-- Cell 11 at j = 4027: u = 1187 + 4027*4096 = 16495779, B = 9501568786, arrivals 176/203. -/
theorem cell11_arrivals :
    iter 176 9501568786 = 1 ∧ iter 203 85514119073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9501568786 ↔ P 85514119073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9501568786 ≠ iter k 85514119073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4027: u = 7331 + 4027*8192 = 32996515, B = 19005992722, arrivals 147/150. -/
theorem cell12_arrivals :
    iter 147 19005992722 = 1 ∧ iter 150 171053934497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19005992722 ↔ P 171053934497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19005992722 ≠ iter k 171053934497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4027: u = 3235 + 4027*16384 = 65981603, B = 38005403410, arrivals 205/243. -/
theorem cell13_arrivals :
    iter 205 38005403410 = 1 ∧ iter 243 342048630689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38005403410 ↔ P 342048630689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 242, value 2. -/
theorem cell13_meet : iter 242 38005403410 = iter 242 342048630689 := by
  decide +kernel
/-- Cell 14 at j = 4027: u = 11427 + 4027*32768 = 131968163, B = 76013661970, arrivals 225/206. -/
theorem cell14_arrivals :
    iter 225 76013661970 = 1 ∧ iter 206 684122957729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76013661970 ↔ P 684122957729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76013661970 ≠ iter k 684122957729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4027: u = 27811 + 4027*131072 = 527854755, B = 304044338962, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 304044338962 = 1 ∧ iter 208 2736399050657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304044338962 ↔ P 2736399050657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 601938470. -/
theorem cell16_meet : iter 28 304044338962 = iter 28 2736399050657 := by
  decide +kernel
/-- Cell 17 at j = 4027: u = 224419 + 4027*262144 = 1055878307, B = 608185904914, arrivals 182/228. -/
theorem cell17_arrivals :
    iter 182 608185904914 = 1 ∧ iter 228 5473673144225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608185904914 ↔ P 5473673144225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 608185904914 = iter 227 5473673144225 := by
  decide +kernel
/-- Cell 18 at j = 4027: u = 93347 + 4027*524288 = 2111401123, B = 1216167046930, arrivals 126/175. -/
theorem cell18_arrivals :
    iter 126 1216167046930 = 1 ∧ iter 175 10945503422369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216167046930 ↔ P 10945503422369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1216167046930 ≠ iter k 10945503422369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4027: u = 409824419 + 4027*452984832 = 1824579742883, B = 1050957931900690, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1050957931900690 = 1 ∧ iter 215 9458621387106209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050957931900690 ↔ P 9458621387106209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 200, value 38. -/
theorem cell28_meet : iter 200 1050957931900690 = iter 200 9458621387106209 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4027: [3, 5, 8, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37119250 ≠ iter k 334073249 ∧
    iter k 148453138 ≠ iter k 1336078241 ∧
    iter k 1187852050 ≠ iter k 10690668449 ∧
    iter k 9501568786 ≠ iter k 85514119073 ∧
    iter k 19005992722 ≠ iter k 171053934497 ∧
    iter k 76013661970 ≠ iter k 684122957729 ∧
    iter k 1216167046930 ≠ iter k 10945503422369 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4027
