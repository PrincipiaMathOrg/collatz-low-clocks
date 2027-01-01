set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3896.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3896, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3896 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3896.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3896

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










/-- Cell 0 at j = 3896: u = 0 + 3896*2 = 7792, B = 4488274, arrivals 203/76. -/
theorem cell0_arrivals :
    iter 203 4488274 = 1 ∧ iter 76 40394465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4488274 ↔ P 40394465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4488274 ≠ iter k 40394465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3896: u = 1 + 3896*4 = 15585, B = 8977042, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8977042 = 1 ∧ iter 139 80793377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8977042 ↔ P 80793377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 674039. -/
theorem cell1_meet : iter 18 8977042 = iter 18 80793377 := by
  decide +kernel
/-- Cell 2 at j = 3896: u = 7 + 3896*8 = 31175, B = 17956882, arrivals 78/78. -/
theorem cell2_arrivals :
    iter 78 17956882 = 1 ∧ iter 78 161611937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17956882 ↔ P 161611937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 452. -/
theorem cell2_meet : iter 66 17956882 = iter 66 161611937 := by
  decide +kernel
/-- Cell 3 at j = 3896: u = 11 + 3896*16 = 62347, B = 35911954, arrivals 79/187. -/
theorem cell3_arrivals :
    iter 79 35911954 = 1 ∧ iter 187 323207585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35911954 ↔ P 323207585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 35911954 = iter 186 323207585 := by
  decide +kernel
/-- Cell 4 at j = 3896: u = 19 + 3896*32 = 124691, B = 71822098, arrivals 169/80. -/
theorem cell4_arrivals :
    iter 169 71822098 = 1 ∧ iter 80 646398881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71822098 ↔ P 646398881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71822098 ≠ iter k 646398881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3896: u = 3 + 3896*64 = 249347, B = 143623954, arrivals 116/170. -/
theorem cell5_arrivals :
    iter 116 143623954 = 1 ∧ iter 170 1292615585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143623954 ↔ P 1292615585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 143623954 = iter 169 1292615585 := by
  decide +kernel
/-- Cell 6 at j = 3896: u = 99 + 3896*128 = 498787, B = 287301394, arrivals 190/171. -/
theorem cell6_arrivals :
    iter 190 287301394 = 1 ∧ iter 171 2585712545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287301394 ↔ P 2585712545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 287301394 ≠ iter k 2585712545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3896: u = 35 + 3896*256 = 997411, B = 574508818, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 574508818 = 1 ∧ iter 191 5170579361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574508818 ↔ P 5170579361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57515753. -/
theorem cell7_meet : iter 16 574508818 = iter 16 5170579361 := by
  decide +kernel
/-- Cell 8 at j = 3896: u = 419 + 3896*512 = 1995171, B = 1149218578, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 1149218578 = 1 ∧ iter 84 10342967201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149218578 ↔ P 10342967201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 86288717. -/
theorem cell8_meet : iter 18 1149218578 = iter 18 10342967201 := by
  decide +kernel
/-- Cell 9 at j = 3896: u = 675 + 3896*1024 = 3990179, B = 2298343186, arrivals 117/174. -/
theorem cell9_arrivals :
    iter 117 2298343186 = 1 ∧ iter 174 20685088673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2298343186 ↔ P 20685088673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2298343186 ≠ iter k 20685088673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3896: u = 163 + 3896*2048 = 7979171, B = 4596002578, arrivals 86/186. -/
theorem cell10_arrivals :
    iter 86 4596002578 = 1 ∧ iter 186 41364023201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4596002578 ↔ P 41364023201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4596002578 = iter 185 41364023201 := by
  decide +kernel
/-- Cell 11 at j = 3896: u = 1187 + 3896*4096 = 15959203, B = 9192501010, arrivals 92/92. -/
theorem cell11_arrivals :
    iter 92 9192501010 = 1 ∧ iter 92 82732509089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9192501010 ↔ P 82732509089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 4099412. -/
theorem cell11_meet : iter 46 9192501010 = iter 46 82732509089 := by
  decide +kernel
/-- Cell 12 at j = 3896: u = 7331 + 3896*8192 = 31923363, B = 18387857170, arrivals 120/196. -/
theorem cell12_arrivals :
    iter 120 18387857170 = 1 ∧ iter 196 165490714529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18387857170 ↔ P 165490714529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 18387857170 = iter 195 165490714529 := by
  decide +kernel
/-- Cell 13 at j = 3896: u = 3235 + 3896*16384 = 63835299, B = 36769132306, arrivals 197/216. -/
theorem cell13_arrivals :
    iter 197 36769132306 = 1 ∧ iter 216 330922190753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36769132306 ↔ P 330922190753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36769132306 ≠ iter k 330922190753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3896: u = 11427 + 3896*32768 = 127675555, B = 73541119762, arrivals 106/106. -/
theorem cell14_arrivals :
    iter 106 73541119762 = 1 ∧ iter 106 661870077857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73541119762 ↔ P 661870077857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 1297100. -/
theorem cell14_meet : iter 57 73541119762 = iter 57 661870077857 := by
  decide +kernel
/-- Cell 16 at j = 3896: u = 27811 + 3896*131072 = 510684323, B = 294154170130, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 294154170130 = 1 ∧ iter 219 2647387531169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294154170130 ↔ P 2647387531169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 245682362. -/
theorem cell16_meet : iter 34 294154170130 = iter 34 2647387531169 := by
  decide +kernel
/-- Cell 17 at j = 3896: u = 224419 + 3896*262144 = 1021537443, B = 588405567250, arrivals 182/247. -/
theorem cell17_arrivals :
    iter 182 588405567250 = 1 ∧ iter 247 5295650105249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588405567250 ↔ P 5295650105249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 588405567250 ≠ iter k 5295650105249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3896: u = 93347 + 3896*524288 = 2042719395, B = 1176606371602, arrivals 110/202. -/
theorem cell18_arrivals :
    iter 110 1176606371602 = 1 ∧ iter 202 10589457344417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176606371602 ↔ P 10589457344417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1176606371602 = iter 201 10589457344417 := by
  decide +kernel
/-- Cell 28 at j = 3896: u = 409824419 + 3896*452984832 = 1765238729891, B = 1016777508417298, arrivals 253/188. -/
theorem cell28_arrivals :
    iter 253 1016777508417298 = 1 ∧ iter 188 9150997575755681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016777508417298 ↔ P 9150997575755681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1016777508417298 ≠ iter k 9150997575755681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3896: [0, 4, 6, 9, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4488274 ≠ iter k 40394465 ∧
    iter k 71822098 ≠ iter k 646398881 ∧
    iter k 287301394 ≠ iter k 2585712545 ∧
    iter k 2298343186 ≠ iter k 20685088673 ∧
    iter k 36769132306 ≠ iter k 330922190753 ∧
    iter k 588405567250 ≠ iter k 5295650105249 ∧
    iter k 1016777508417298 ≠ iter k 9150997575755681 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3896
