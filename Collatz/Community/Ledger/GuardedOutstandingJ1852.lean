set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1852.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1852, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1852 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1852.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1852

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










/-- Cell 0 at j = 1852: u = 0 + 1852*2 = 3704, B = 2133586, arrivals 110/102. -/
theorem cell0_arrivals :
    iter 110 2133586 = 1 ∧ iter 102 19202273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2133586 ↔ P 19202273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2133586 = iter 109 19202273 := by
  decide +kernel
/-- Cell 1 at j = 1852: u = 1 + 1852*4 = 7409, B = 4267666, arrivals 111/138. -/
theorem cell1_arrivals :
    iter 111 4267666 = 1 ∧ iter 138 38408993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4267666 ↔ P 38408993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4267666 ≠ iter k 38408993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1852: u = 7 + 1852*8 = 14823, B = 8538130, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 8538130 = 1 ∧ iter 85 76843169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8538130 ↔ P 76843169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 41, value 121844. -/
theorem cell2_meet : iter 41 8538130 = iter 41 76843169 := by
  decide +kernel
/-- Cell 3 at j = 1852: u = 11 + 1852*16 = 29643, B = 17074450, arrivals 105/121. -/
theorem cell3_arrivals :
    iter 105 17074450 = 1 ∧ iter 121 153670049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17074450 ↔ P 153670049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 17074450 = iter 120 153670049 := by
  decide +kernel
/-- Cell 4 at j = 1852: u = 19 + 1852*32 = 59283, B = 34147090, arrivals 209/179. -/
theorem cell4_arrivals :
    iter 209 34147090 = 1 ∧ iter 179 307323809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34147090 ↔ P 307323809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 208, value 2. -/
theorem cell4_meet : iter 208 34147090 = iter 208 307323809 := by
  decide +kernel
/-- Cell 5 at j = 1852: u = 3 + 1852*64 = 118531, B = 68273938, arrivals 188/245. -/
theorem cell5_arrivals :
    iter 188 68273938 = 1 ∧ iter 245 614465441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68273938 ↔ P 614465441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68273938 ≠ iter k 614465441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1852: u = 99 + 1852*128 = 237155, B = 136601362, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 136601362 = 1 ∧ iter 143 1229412257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136601362 ↔ P 1229412257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 3080477. -/
theorem cell6_meet : iter 34 136601362 = iter 34 1229412257 := by
  decide +kernel
/-- Cell 7 at j = 1852: u = 35 + 1852*256 = 474147, B = 273108754, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 273108754 = 1 ∧ iter 109 2457978785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273108754 ↔ P 2457978785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27341714. -/
theorem cell7_meet : iter 16 273108754 = iter 16 2457978785 := by
  decide +kernel
/-- Cell 8 at j = 1852: u = 419 + 1852*512 = 948643, B = 546418450, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 546418450 = 1 ∧ iter 126 4917766049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546418450 ↔ P 4917766049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 5769515. -/
theorem cell8_meet : iter 24 546418450 = iter 24 4917766049 := by
  decide +kernel
/-- Cell 9 at j = 1852: u = 675 + 1852*1024 = 1897123, B = 1092742930, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1092742930 = 1 ∧ iter 138 9834686369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092742930 ↔ P 9834686369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 2711. -/
theorem cell9_meet : iter 63 1092742930 = iter 63 9834686369 := by
  decide +kernel
/-- Cell 10 at j = 1852: u = 163 + 1852*2048 = 3793059, B = 2184802066, arrivals 109/193. -/
theorem cell10_arrivals :
    iter 109 2184802066 = 1 ∧ iter 193 19663218593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2184802066 ↔ P 19663218593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2184802066 = iter 192 19663218593 := by
  decide +kernel
/-- Cell 11 at j = 1852: u = 1187 + 1852*4096 = 7586979, B = 4370099986, arrivals 129/129. -/
theorem cell11_arrivals :
    iter 129 4370099986 = 1 ∧ iter 129 39330899873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4370099986 ↔ P 39330899873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 34607207. -/
theorem cell11_meet : iter 26 4370099986 = iter 26 39330899873 := by
  decide +kernel
/-- Cell 12 at j = 1852: u = 7331 + 1852*8192 = 15178915, B = 8743055122, arrivals 95/187. -/
theorem cell12_arrivals :
    iter 95 8743055122 = 1 ∧ iter 187 78687496097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8743055122 ↔ P 78687496097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8743055122 = iter 186 78687496097 := by
  decide +kernel
/-- Cell 13 at j = 1852: u = 3235 + 1852*16384 = 30346403, B = 17479528210, arrivals 215/188. -/
theorem cell13_arrivals :
    iter 215 17479528210 = 1 ∧ iter 188 157315753889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17479528210 ↔ P 157315753889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17479528210 ≠ iter k 157315753889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1852: u = 11427 + 1852*32768 = 60697763, B = 34961911570, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 34961911570 = 1 ∧ iter 151 314657204129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34961911570 ↔ P 314657204129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 233606072. -/
theorem cell14_meet : iter 31 34961911570 = iter 31 314657204129 := by
  decide +kernel
/-- Cell 16 at j = 1852: u = 27811 + 1852*131072 = 242773155, B = 139837337362, arrivals 134/183. -/
theorem cell16_arrivals :
    iter 134 139837337362 = 1 ∧ iter 183 1258536036257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139837337362 ↔ P 1258536036257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 139837337362 ≠ iter k 1258536036257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1852: u = 224419 + 1852*262144 = 485715107, B = 279771901714, arrivals 200/154. -/
theorem cell17_arrivals :
    iter 200 279771901714 = 1 ∧ iter 154 2517947115425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279771901714 ↔ P 2517947115425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 279771901714 = iter 199 2517947115425 := by
  decide +kernel
/-- Cell 18 at j = 1852: u = 93347 + 1852*524288 = 971074723, B = 559339040530, arrivals 169/258. -/
theorem cell18_arrivals :
    iter 169 559339040530 = 1 ∧ iter 258 5034051364769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559339040530 ↔ P 5034051364769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 559339040530 ≠ iter k 5034051364769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1852: u = 409824419 + 1852*452984832 = 839337733283, B = 483458534371090, arrivals 206/190. -/
theorem cell28_arrivals :
    iter 206 483458534371090 = 1 ∧ iter 190 4351126809339809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483458534371090 ↔ P 4351126809339809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 205, value 2. -/
theorem cell28_meet : iter 205 483458534371090 = iter 205 4351126809339809 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1852: [1, 5, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4267666 ≠ iter k 38408993 ∧
    iter k 68273938 ≠ iter k 614465441 ∧
    iter k 17479528210 ≠ iter k 157315753889 ∧
    iter k 139837337362 ≠ iter k 1258536036257 ∧
    iter k 559339040530 ≠ iter k 5034051364769 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1852
