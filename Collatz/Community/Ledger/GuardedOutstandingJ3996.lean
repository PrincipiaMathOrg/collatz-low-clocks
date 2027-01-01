set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3996.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3996, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3996 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3996.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3996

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










/-- Cell 0 at j = 3996: u = 0 + 3996*2 = 7992, B = 4603474, arrivals 127/122. -/
theorem cell0_arrivals :
    iter 127 4603474 = 1 ∧ iter 122 41431265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4603474 ↔ P 41431265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4603474 ≠ iter k 41431265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3996: u = 1 + 3996*4 = 15985, B = 9207442, arrivals 147/193. -/
theorem cell1_arrivals :
    iter 147 9207442 = 1 ∧ iter 193 82866977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9207442 ↔ P 82866977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 9207442 = iter 192 82866977 := by
  decide +kernel
/-- Cell 2 at j = 3996: u = 7 + 3996*8 = 31975, B = 18417682, arrivals 110/208. -/
theorem cell2_arrivals :
    iter 110 18417682 = 1 ∧ iter 208 165759137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18417682 ↔ P 165759137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 18417682 = iter 207 165759137 := by
  decide +kernel
/-- Cell 3 at j = 3996: u = 11 + 3996*16 = 63947, B = 36833554, arrivals 195/168. -/
theorem cell3_arrivals :
    iter 195 36833554 = 1 ∧ iter 168 331501985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36833554 ↔ P 331501985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36833554 ≠ iter k 331501985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3996: u = 19 + 3996*32 = 127891, B = 73665298, arrivals 77/150. -/
theorem cell4_arrivals :
    iter 77 73665298 = 1 ∧ iter 150 662987681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73665298 ↔ P 662987681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73665298 ≠ iter k 662987681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3996: u = 3 + 3996*64 = 255747, B = 147310354, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 147310354 = 1 ∧ iter 151 1325793185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147310354 ↔ P 1325793185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 1388. -/
theorem cell5_meet : iter 69 147310354 = iter 69 1325793185 := by
  decide +kernel
/-- Cell 6 at j = 3996: u = 99 + 3996*128 = 511587, B = 294674194, arrivals 79/190. -/
theorem cell6_arrivals :
    iter 79 294674194 = 1 ∧ iter 190 2652067745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294674194 ↔ P 2652067745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 294674194 ≠ iter k 2652067745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3996: u = 35 + 3996*256 = 1023011, B = 589254418, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 589254418 = 1 ∧ iter 129 5303289761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589254418 ↔ P 5303289761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58991978. -/
theorem cell7_meet : iter 16 589254418 = iter 16 5303289761 := by
  decide +kernel
/-- Cell 8 at j = 3996: u = 419 + 3996*512 = 2046371, B = 1178709778, arrivals 116/135. -/
theorem cell8_arrivals :
    iter 116 1178709778 = 1 ∧ iter 135 10608388001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178709778 ↔ P 10608388001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1178709778 ≠ iter k 10608388001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3996: u = 675 + 3996*1024 = 4092579, B = 2357325586, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2357325586 = 1 ∧ iter 174 21215930273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2357325586 ↔ P 21215930273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 16463. -/
theorem cell9_meet : iter 136 2357325586 = iter 136 21215930273 := by
  decide +kernel
/-- Cell 10 at j = 3996: u = 163 + 3996*2048 = 8183971, B = 4713967378, arrivals 156/202. -/
theorem cell10_arrivals :
    iter 156 4713967378 = 1 ∧ iter 202 42425706401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4713967378 ↔ P 42425706401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 4713967378 = iter 201 42425706401 := by
  decide +kernel
/-- Cell 11 at j = 3996: u = 1187 + 3996*4096 = 16368803, B = 9428430610, arrivals 119/203. -/
theorem cell11_arrivals :
    iter 119 9428430610 = 1 ∧ iter 203 84855875489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9428430610 ↔ P 84855875489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9428430610 = iter 202 84855875489 := by
  decide +kernel
/-- Cell 12 at j = 3996: u = 7331 + 3996*8192 = 32742563, B = 18859716370, arrivals 120/166. -/
theorem cell12_arrivals :
    iter 120 18859716370 = 1 ∧ iter 166 169737447329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18859716370 ↔ P 169737447329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 18859716370 = iter 165 169737447329 := by
  decide +kernel
/-- Cell 13 at j = 3996: u = 3235 + 3996*16384 = 65473699, B = 37712850706, arrivals 216/262. -/
theorem cell13_arrivals :
    iter 216 37712850706 = 1 ∧ iter 262 339415656353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37712850706 ↔ P 339415656353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 261, value 2. -/
theorem cell13_meet : iter 261 37712850706 = iter 261 339415656353 := by
  decide +kernel
/-- Cell 14 at j = 3996: u = 11427 + 3996*32768 = 130952355, B = 75428556562, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 75428556562 = 1 ∧ iter 168 678857009057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75428556562 ↔ P 678857009057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 12614060. -/
theorem cell14_meet : iter 49 75428556562 = iter 49 678857009057 := by
  decide +kernel
/-- Cell 16 at j = 3996: u = 27811 + 3996*131072 = 523791523, B = 301703917330, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 301703917330 = 1 ∧ iter 200 2715335255969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301703917330 ↔ P 2715335255969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 39865295. -/
theorem cell16_meet : iter 43 301703917330 = iter 43 2715335255969 := by
  decide +kernel
/-- Cell 17 at j = 3996: u = 224419 + 3996*262144 = 1047751843, B = 603505061650, arrivals 125/247. -/
theorem cell17_arrivals :
    iter 125 603505061650 = 1 ∧ iter 247 5431545554849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603505061650 ↔ P 5431545554849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 603505061650 = iter 246 5431545554849 := by
  decide +kernel
/-- Cell 18 at j = 3996: u = 93347 + 3996*524288 = 2095148195, B = 1206805360402, arrivals 140/224. -/
theorem cell18_arrivals :
    iter 140 1206805360402 = 1 ∧ iter 224 10861248243617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206805360402 ↔ P 10861248243617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1206805360402 = iter 223 10861248243617 := by
  decide +kernel
/-- Cell 28 at j = 3996: u = 409824419 + 3996*452984832 = 1810537213091, B = 1042869434740498, arrivals 226/177. -/
theorem cell28_arrivals :
    iter 226 1042869434740498 = 1 ∧ iter 177 9385824912664481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042869434740498 ↔ P 9385824912664481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1042869434740498 ≠ iter k 9385824912664481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3996: [0, 3, 4, 6, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4603474 ≠ iter k 41431265 ∧
    iter k 36833554 ≠ iter k 331501985 ∧
    iter k 73665298 ≠ iter k 662987681 ∧
    iter k 294674194 ≠ iter k 2652067745 ∧
    iter k 1178709778 ≠ iter k 10608388001 ∧
    iter k 1042869434740498 ≠ iter k 9385824912664481 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3996
