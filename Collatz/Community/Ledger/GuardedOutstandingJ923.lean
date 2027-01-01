set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 923.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 923, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 923 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 923.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ923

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










/-- Cell 0 at j = 923: u = 0 + 923*2 = 1846, B = 1063378, arrivals 71/101. -/
theorem cell0_arrivals :
    iter 71 1063378 = 1 ∧ iter 101 9570401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063378 ↔ P 9570401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1063378 = iter 100 9570401 := by
  decide +kernel
/-- Cell 1 at j = 923: u = 1 + 923*4 = 3693, B = 2127250, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 2127250 = 1 ∧ iter 72 19145249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2127250 ↔ P 19145249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 1424. -/
theorem cell1_meet : iter 47 2127250 = iter 47 19145249 := by
  decide +kernel
/-- Cell 2 at j = 923: u = 7 + 923*8 = 7391, B = 4257298, arrivals 84/176. -/
theorem cell2_arrivals :
    iter 84 4257298 = 1 ∧ iter 176 38315681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4257298 ↔ P 38315681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 4257298 = iter 175 38315681 := by
  decide +kernel
/-- Cell 3 at j = 923: u = 11 + 923*16 = 14779, B = 8512786, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 8512786 = 1 ∧ iter 101 76615073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8512786 ↔ P 76615073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 6842. -/
theorem cell3_meet : iter 61 8512786 = iter 61 76615073 := by
  decide +kernel
/-- Cell 4 at j = 923: u = 19 + 923*32 = 29555, B = 17023762, arrivals 159/105. -/
theorem cell4_arrivals :
    iter 159 17023762 = 1 ∧ iter 105 153213857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17023762 ↔ P 153213857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 17023762 = iter 158 153213857 := by
  decide +kernel
/-- Cell 5 at j = 923: u = 3 + 923*64 = 59075, B = 34027282, arrivals 179/217. -/
theorem cell5_arrivals :
    iter 179 34027282 = 1 ∧ iter 217 306245537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34027282 ↔ P 306245537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 216, value 2. -/
theorem cell5_meet : iter 216 34027282 = iter 216 306245537 := by
  decide +kernel
/-- Cell 6 at j = 923: u = 99 + 923*128 = 118243, B = 68108050, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 68108050 = 1 ∧ iter 199 612972449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68108050 ↔ P 612972449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 46652780. -/
theorem cell6_meet : iter 37 68108050 = iter 37 612972449 := by
  decide +kernel
/-- Cell 7 at j = 923: u = 35 + 923*256 = 236323, B = 136122130, arrivals 162/143. -/
theorem cell7_arrivals :
    iter 162 136122130 = 1 ∧ iter 143 1225099169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136122130 ↔ P 1225099169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 136122130 ≠ iter k 1225099169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 923: u = 419 + 923*512 = 472995, B = 272445202, arrivals 117/228. -/
theorem cell8_arrivals :
    iter 117 272445202 = 1 ∧ iter 228 2452006817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272445202 ↔ P 2452006817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 272445202 ≠ iter k 2452006817 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 923: u = 675 + 923*1024 = 945827, B = 544796434, arrivals 164/145. -/
theorem cell9_arrivals :
    iter 164 544796434 = 1 ∧ iter 145 4903167905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544796434 ↔ P 4903167905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 544796434 ≠ iter k 4903167905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 923: u = 163 + 923*2048 = 1890467, B = 1088909074, arrivals 100/160. -/
theorem cell10_arrivals :
    iter 100 1088909074 = 1 ∧ iter 160 9800181665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088909074 ↔ P 9800181665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 1088909074 = iter 159 9800181665 := by
  decide +kernel
/-- Cell 11 at j = 923: u = 1187 + 923*4096 = 3781795, B = 2178314002, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 2178314002 = 1 ∧ iter 147 19604826017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2178314002 ↔ P 19604826017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 94, value 710570. -/
theorem cell11_meet : iter 94 2178314002 = iter 94 19604826017 := by
  decide +kernel
/-- Cell 12 at j = 923: u = 7331 + 923*8192 = 7568547, B = 4359483154, arrivals 205/205. -/
theorem cell12_arrivals :
    iter 205 4359483154 = 1 ∧ iter 205 39235348385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4359483154 ↔ P 39235348385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 4671155. -/
theorem cell12_meet : iter 59 4359483154 = iter 59 39235348385 := by
  decide +kernel
/-- Cell 13 at j = 923: u = 3235 + 923*16384 = 15125667, B = 8712384274, arrivals 187/179. -/
theorem cell13_arrivals :
    iter 187 8712384274 = 1 ∧ iter 179 78411458465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8712384274 ↔ P 78411458465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 8712384274 = iter 186 78411458465 := by
  decide +kernel
/-- Cell 14 at j = 923: u = 11427 + 923*32768 = 30256291, B = 17427623698, arrivals 226/188. -/
theorem cell14_arrivals :
    iter 226 17427623698 = 1 ∧ iter 188 156848613281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17427623698 ↔ P 156848613281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 17427623698 = iter 225 156848613281 := by
  decide +kernel
/-- Cell 16 at j = 923: u = 27811 + 923*131072 = 121007267, B = 69700185874, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 69700185874 = 1 ∧ iter 152 627301672865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69700185874 ↔ P 627301672865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 137990477. -/
theorem cell16_meet : iter 28 69700185874 = iter 28 627301672865 := by
  decide +kernel
/-- Cell 17 at j = 923: u = 224419 + 923*262144 = 242183331, B = 139497598738, arrivals 210/210. -/
theorem cell17_arrivals :
    iter 210 139497598738 = 1 ∧ iter 210 1255478388641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139497598738 ↔ P 1255478388641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 81, value 6312917. -/
theorem cell17_meet : iter 81 139497598738 = iter 81 1255478388641 := by
  decide +kernel
/-- Cell 18 at j = 923: u = 93347 + 923*524288 = 484011171, B = 278790434578, arrivals 173/168. -/
theorem cell18_arrivals :
    iter 173 278790434578 = 1 ∧ iter 168 2509113911201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278790434578 ↔ P 2509113911201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 278790434578 ≠ iter k 2509113911201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 923: u = 409824419 + 923*452984832 = 418514824355, B = 241064538828562, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 241064538828562 = 1 ∧ iter 216 2169580849457057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241064538828562 ↔ P 2169580849457057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 101, value 842717. -/
theorem cell28_meet : iter 101 241064538828562 = iter 101 2169580849457057 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 923: [7, 8, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 136122130 ≠ iter k 1225099169 ∧
    iter k 272445202 ≠ iter k 2452006817 ∧
    iter k 544796434 ≠ iter k 4903167905 ∧
    iter k 278790434578 ≠ iter k 2509113911201 :=
  ⟨cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ923
