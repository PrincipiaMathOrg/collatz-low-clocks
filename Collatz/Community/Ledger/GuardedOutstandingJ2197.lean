set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2197.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2197, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2197 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2197.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2197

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










/-- Cell 0 at j = 2197: u = 0 + 2197*2 = 4394, B = 2531026, arrivals 161/88. -/
theorem cell0_arrivals :
    iter 161 2531026 = 1 ∧ iter 88 22779233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2531026 ↔ P 22779233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2531026 ≠ iter k 22779233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2197: u = 1 + 2197*4 = 8789, B = 5062546, arrivals 73/162. -/
theorem cell1_arrivals :
    iter 73 5062546 = 1 ∧ iter 162 45562913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5062546 ↔ P 45562913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5062546 ≠ iter k 45562913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2197: u = 7 + 2197*8 = 17583, B = 10127890, arrivals 125/163. -/
theorem cell2_arrivals :
    iter 125 10127890 = 1 ∧ iter 163 91151009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10127890 ↔ P 91151009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10127890 = iter 162 91151009 := by
  decide +kernel
/-- Cell 3 at j = 2197: u = 11 + 2197*16 = 35163, B = 20253970, arrivals 164/80. -/
theorem cell3_arrivals :
    iter 164 20253970 = 1 ∧ iter 80 182285729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20253970 ↔ P 182285729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 20253970 = iter 163 182285729 := by
  decide +kernel
/-- Cell 4 at j = 2197: u = 19 + 2197*32 = 70323, B = 40506130, arrivals 81/146. -/
theorem cell4_arrivals :
    iter 81 40506130 = 1 ∧ iter 146 364555169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40506130 ↔ P 364555169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40506130 ≠ iter k 364555169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2197: u = 3 + 2197*64 = 140611, B = 80992018, arrivals 77/112. -/
theorem cell5_arrivals :
    iter 77 80992018 = 1 ∧ iter 112 728928161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80992018 ↔ P 728928161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80992018 ≠ iter k 728928161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2197: u = 99 + 2197*128 = 281315, B = 162037522, arrivals 251/78. -/
theorem cell6_arrivals :
    iter 251 162037522 = 1 ∧ iter 78 1458337697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162037522 ↔ P 1458337697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 162037522 ≠ iter k 1458337697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2197: u = 35 + 2197*256 = 562467, B = 323981074, arrivals 195/168. -/
theorem cell7_arrivals :
    iter 195 323981074 = 1 ∧ iter 168 2915829665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323981074 ↔ P 2915829665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 323981074 ≠ iter k 2915829665 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2197: u = 419 + 2197*512 = 1125283, B = 648163090, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 648163090 = 1 ∧ iter 169 5833467809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648163090 ↔ P 5833467809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 27375257. -/
theorem cell8_meet : iter 22 648163090 = iter 22 5833467809 := by
  decide +kernel
/-- Cell 9 at j = 2197: u = 675 + 2197*1024 = 2250403, B = 1296232210, arrivals 86/86. -/
theorem cell9_arrivals :
    iter 86 1296232210 = 1 ∧ iter 86 11666089889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1296232210 ↔ P 11666089889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 152246. -/
theorem cell9_meet : iter 40 1296232210 = iter 40 11666089889 := by
  decide +kernel
/-- Cell 10 at j = 2197: u = 163 + 2197*2048 = 4499619, B = 2591780626, arrivals 117/117. -/
theorem cell10_arrivals :
    iter 117 2591780626 = 1 ∧ iter 117 23326025633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2591780626 ↔ P 23326025633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 4124. -/
theorem cell10_meet : iter 89 2591780626 = iter 89 23326025633 := by
  decide +kernel
/-- Cell 11 at j = 2197: u = 1187 + 2197*4096 = 9000099, B = 5184057106, arrivals 153/134. -/
theorem cell11_arrivals :
    iter 153 5184057106 = 1 ∧ iter 134 46656513953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5184057106 ↔ P 46656513953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5184057106 ≠ iter k 46656513953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2197: u = 7331 + 2197*8192 = 18005155, B = 10370969362, arrivals 146/135. -/
theorem cell12_arrivals :
    iter 146 10370969362 = 1 ∧ iter 135 93338724257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10370969362 ↔ P 93338724257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10370969362 ≠ iter k 93338724257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2197: u = 3235 + 2197*16384 = 35998883, B = 20735356690, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 20735356690 = 1 ∧ iter 174 186618210209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20735356690 ↔ P 186618210209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 51955526. -/
theorem cell13_meet : iter 34 20735356690 = iter 34 186618210209 := by
  decide +kernel
/-- Cell 14 at j = 2197: u = 11427 + 2197*32768 = 72002723, B = 41473568530, arrivals 175/186. -/
theorem cell14_arrivals :
    iter 175 41473568530 = 1 ∧ iter 186 373262116769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41473568530 ↔ P 373262116769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41473568530 ≠ iter k 373262116769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2197: u = 27811 + 2197*131072 = 287992995, B = 165883965202, arrivals 177/158. -/
theorem cell16_arrivals :
    iter 177 165883965202 = 1 ∧ iter 158 1492955686817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165883965202 ↔ P 1492955686817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 165883965202 ≠ iter k 1492955686817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2197: u = 224419 + 2197*262144 = 576154787, B = 331865157394, arrivals 124/159. -/
theorem cell17_arrivals :
    iter 124 331865157394 = 1 ∧ iter 159 2986786416545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331865157394 ↔ P 2986786416545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 331865157394 ≠ iter k 2986786416545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2197: u = 93347 + 2197*524288 = 1151954083, B = 663525551890, arrivals 179/282. -/
theorem cell18_arrivals :
    iter 179 663525551890 = 1 ∧ iter 282 5971729967009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663525551890 ↔ P 5971729967009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 663525551890 ≠ iter k 5971729967009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2197: u = 409824419 + 2197*452984832 = 995617500323, B = 573475680186130, arrivals 295/295. -/
theorem cell28_arrivals :
    iter 295 573475680186130 = 1 ∧ iter 295 5161281121675169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573475680186130 ↔ P 5161281121675169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 14093615. -/
theorem cell28_meet : iter 160 573475680186130 = iter 160 5161281121675169 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 2197: [0, 1, 4, 5, 6, 7, 11, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2531026 ≠ iter k 22779233 ∧
    iter k 5062546 ≠ iter k 45562913 ∧
    iter k 40506130 ≠ iter k 364555169 ∧
    iter k 80992018 ≠ iter k 728928161 ∧
    iter k 162037522 ≠ iter k 1458337697 ∧
    iter k 323981074 ≠ iter k 2915829665 ∧
    iter k 5184057106 ≠ iter k 46656513953 ∧
    iter k 10370969362 ≠ iter k 93338724257 ∧
    iter k 41473568530 ≠ iter k 373262116769 ∧
    iter k 165883965202 ≠ iter k 1492955686817 ∧
    iter k 331865157394 ≠ iter k 2986786416545 ∧
    iter k 663525551890 ≠ iter k 5971729967009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2197
