set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3342.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3342, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3342 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3342.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3342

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










/-- Cell 0 at j = 3342: u = 0 + 3342*2 = 6684, B = 3850066, arrivals 114/179. -/
theorem cell0_arrivals :
    iter 114 3850066 = 1 ∧ iter 179 34650593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3850066 ↔ P 34650593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3850066 ≠ iter k 34650593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3342: u = 1 + 3342*4 = 13369, B = 7700626, arrivals 115/180. -/
theorem cell1_arrivals :
    iter 115 7700626 = 1 ∧ iter 180 69305633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7700626 ↔ P 69305633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7700626 ≠ iter k 69305633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3342: u = 7 + 3342*8 = 26743, B = 15404050, arrivals 78/170. -/
theorem cell2_arrivals :
    iter 78 15404050 = 1 ∧ iter 170 138636449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15404050 ↔ P 138636449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15404050 = iter 169 138636449 := by
  decide +kernel
/-- Cell 3 at j = 3342: u = 11 + 3342*16 = 53483, B = 30806290, arrivals 109/174. -/
theorem cell3_arrivals :
    iter 109 30806290 = 1 ∧ iter 174 277256609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30806290 ↔ P 277256609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30806290 ≠ iter k 277256609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3342: u = 19 + 3342*32 = 106963, B = 61610770, arrivals 80/110. -/
theorem cell4_arrivals :
    iter 80 61610770 = 1 ∧ iter 110 554496929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61610770 ↔ P 554496929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 61610770 = iter 109 554496929 := by
  decide +kernel
/-- Cell 5 at j = 3342: u = 3 + 3342*64 = 213891, B = 123201298, arrivals 119/141. -/
theorem cell5_arrivals :
    iter 119 123201298 = 1 ∧ iter 141 1108811681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123201298 ↔ P 1108811681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 123201298 = iter 140 1108811681 := by
  decide +kernel
/-- Cell 6 at j = 3342: u = 99 + 3342*128 = 427875, B = 246456082, arrivals 112/239. -/
theorem cell6_arrivals :
    iter 112 246456082 = 1 ∧ iter 239 2218104737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246456082 ↔ P 2218104737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 246456082 ≠ iter k 2218104737 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3342: u = 35 + 3342*256 = 855587, B = 492818194, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 492818194 = 1 ∧ iter 129 4435363745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492818194 ↔ P 4435363745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 4939319. -/
theorem cell7_meet : iter 32 492818194 = iter 32 4435363745 := by
  decide +kernel
/-- Cell 8 at j = 3342: u = 419 + 3342*512 = 1711523, B = 985837330, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 985837330 = 1 ∧ iter 187 8872535969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985837330 ↔ P 8872535969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 111031931. -/
theorem cell8_meet : iter 19 985837330 = iter 19 8872535969 := by
  decide +kernel
/-- Cell 9 at j = 3342: u = 675 + 3342*1024 = 3422883, B = 1971580690, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1971580690 = 1 ∧ iter 115 17744226209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1971580690 ↔ P 17744226209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 25009202. -/
theorem cell9_meet : iter 38 1971580690 = iter 38 17744226209 := by
  decide +kernel
/-- Cell 10 at j = 3342: u = 163 + 3342*2048 = 6844579, B = 3942477586, arrivals 189/146. -/
theorem cell10_arrivals :
    iter 189 3942477586 = 1 ∧ iter 146 35482298273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3942477586 ↔ P 35482298273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3942477586 ≠ iter k 35482298273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3342: u = 1187 + 3342*4096 = 13690019, B = 7885451026, arrivals 255/117. -/
theorem cell11_arrivals :
    iter 255 7885451026 = 1 ∧ iter 117 70969059233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7885451026 ↔ P 70969059233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 254, value 2. -/
theorem cell11_meet : iter 254 7885451026 = iter 254 70969059233 := by
  decide +kernel
/-- Cell 12 at j = 3342: u = 7331 + 3342*8192 = 27384995, B = 15773757202, arrivals 88/191. -/
theorem cell12_arrivals :
    iter 88 15773757202 = 1 ∧ iter 191 141963814817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15773757202 ↔ P 141963814817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15773757202 ≠ iter k 141963814817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3342: u = 3235 + 3342*16384 = 54758563, B = 31540932370, arrivals 116/135. -/
theorem cell13_arrivals :
    iter 116 31540932370 = 1 ∧ iter 135 283868391329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31540932370 ↔ P 283868391329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31540932370 ≠ iter k 283868391329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3342: u = 11427 + 3342*32768 = 109522083, B = 63084719890, arrivals 120/150. -/
theorem cell14_arrivals :
    iter 120 63084719890 = 1 ∧ iter 150 567762479009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63084719890 ↔ P 567762479009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 63084719890 = iter 149 567762479009 := by
  decide +kernel
/-- Cell 16 at j = 3342: u = 27811 + 3342*131072 = 438070435, B = 252328570642, arrivals 214/168. -/
theorem cell16_arrivals :
    iter 214 252328570642 = 1 ∧ iter 168 2270957135777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252328570642 ↔ P 2270957135777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 252328570642 = iter 213 2270957135777 := by
  decide +kernel
/-- Cell 17 at j = 3342: u = 224419 + 3342*262144 = 876309667, B = 504754368274, arrivals 185/153. -/
theorem cell17_arrivals :
    iter 185 504754368274 = 1 ∧ iter 153 4542789314465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504754368274 ↔ P 4542789314465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 504754368274 = iter 184 4542789314465 := by
  decide +kernel
/-- Cell 18 at j = 3342: u = 93347 + 3342*524288 = 1752263843, B = 1009303973650, arrivals 170/224. -/
theorem cell18_arrivals :
    iter 170 1009303973650 = 1 ∧ iter 224 9083735762849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009303973650 ↔ P 9083735762849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1009303973650 = iter 223 9083735762849 := by
  decide +kernel
/-- Cell 28 at j = 3342: u = 409824419 + 3342*452984832 = 1514285132963, B = 872228236586770, arrivals 191/248. -/
theorem cell28_arrivals :
    iter 191 872228236586770 = 1 ∧ iter 248 7850054129280929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872228236586770 ↔ P 7850054129280929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 872228236586770 ≠ iter k 7850054129280929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3342: [0, 1, 3, 6, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3850066 ≠ iter k 34650593 ∧
    iter k 7700626 ≠ iter k 69305633 ∧
    iter k 30806290 ≠ iter k 277256609 ∧
    iter k 246456082 ≠ iter k 2218104737 ∧
    iter k 3942477586 ≠ iter k 35482298273 ∧
    iter k 15773757202 ≠ iter k 141963814817 ∧
    iter k 31540932370 ≠ iter k 283868391329 ∧
    iter k 872228236586770 ≠ iter k 7850054129280929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3342
