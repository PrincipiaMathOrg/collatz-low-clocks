set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1130.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1130, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1130 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1130.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1130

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










/-- Cell 0 at j = 1130: u = 0 + 1130*2 = 2260, B = 1301842, arrivals 133/87. -/
theorem cell0_arrivals :
    iter 133 1301842 = 1 ∧ iter 87 11716577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1301842 ↔ P 11716577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 1301842 = iter 132 11716577 := by
  decide +kernel
/-- Cell 1 at j = 1130: u = 1 + 1130*4 = 4521, B = 2604178, arrivals 123/150. -/
theorem cell1_arrivals :
    iter 123 2604178 = 1 ∧ iter 150 23437601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2604178 ↔ P 23437601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2604178 ≠ iter k 23437601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1130: u = 7 + 1130*8 = 9047, B = 5211154, arrivals 143/273. -/
theorem cell2_arrivals :
    iter 143 5211154 = 1 ∧ iter 273 46900385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5211154 ↔ P 46900385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 272, value 2. -/
theorem cell2_meet : iter 272 5211154 = iter 272 46900385 := by
  decide +kernel
/-- Cell 3 at j = 1130: u = 11 + 1130*16 = 18091, B = 10420498, arrivals 87/163. -/
theorem cell3_arrivals :
    iter 87 10420498 = 1 ∧ iter 163 93784481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10420498 ↔ P 93784481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 10420498 = iter 162 93784481 := by
  decide +kernel
/-- Cell 4 at j = 1130: u = 19 + 1130*32 = 36179, B = 20839186, arrivals 69/107. -/
theorem cell4_arrivals :
    iter 69 20839186 = 1 ∧ iter 107 187552673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20839186 ↔ P 187552673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 20839186 = iter 106 187552673 := by
  decide +kernel
/-- Cell 5 at j = 1130: u = 3 + 1130*64 = 72323, B = 41658130, arrivals 127/222. -/
theorem cell5_arrivals :
    iter 127 41658130 = 1 ∧ iter 222 374923169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41658130 ↔ P 374923169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41658130 ≠ iter k 374923169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1130: u = 99 + 1130*128 = 144739, B = 83369746, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 83369746 = 1 ∧ iter 174 750327713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83369746 ↔ P 750327713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 63596. -/
theorem cell6_meet : iter 69 83369746 = iter 69 750327713 := by
  decide +kernel
/-- Cell 7 at j = 1130: u = 35 + 1130*256 = 289315, B = 166645522, arrivals 167/129. -/
theorem cell7_arrivals :
    iter 167 166645522 = 1 ∧ iter 129 1499809697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166645522 ↔ P 1499809697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 166645522 = iter 166 1499809697 := by
  decide +kernel
/-- Cell 8 at j = 1130: u = 419 + 1130*512 = 578979, B = 333491986, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 333491986 = 1 ∧ iter 176 3001427873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333491986 ↔ P 3001427873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 84510479. -/
theorem cell8_meet : iter 21 333491986 = iter 21 3001427873 := by
  decide +kernel
/-- Cell 9 at j = 1130: u = 675 + 1130*1024 = 1157795, B = 666890002, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 666890002 = 1 ∧ iter 93 6002010017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666890002 ↔ P 6002010017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 11882612. -/
theorem cell9_meet : iter 28 666890002 = iter 28 6002010017 := by
  decide +kernel
/-- Cell 10 at j = 1130: u = 163 + 1130*2048 = 2314403, B = 1333096210, arrivals 124/143. -/
theorem cell10_arrivals :
    iter 124 1333096210 = 1 ∧ iter 143 11997865889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1333096210 ↔ P 11997865889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1333096210 ≠ iter k 11997865889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1130: u = 1187 + 1130*4096 = 4629667, B = 2666688274, arrivals 160/171. -/
theorem cell11_arrivals :
    iter 160 2666688274 = 1 ∧ iter 171 24000194465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2666688274 ↔ P 24000194465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2666688274 ≠ iter k 24000194465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1130: u = 7331 + 1130*8192 = 9264291, B = 5336231698, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 5336231698 = 1 ∧ iter 153 48026085281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5336231698 ↔ P 48026085281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 1410194. -/
theorem cell12_meet : iter 42 5336231698 = iter 42 48026085281 := by
  decide +kernel
/-- Cell 13 at j = 1130: u = 3235 + 1130*16384 = 18517155, B = 10665881362, arrivals 154/116. -/
theorem cell13_arrivals :
    iter 154 10665881362 = 1 ∧ iter 116 95992932257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10665881362 ↔ P 95992932257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 10665881362 = iter 153 95992932257 := by
  decide +kernel
/-- Cell 14 at j = 1130: u = 11427 + 1130*32768 = 37039267, B = 21334617874, arrivals 163/239. -/
theorem cell14_arrivals :
    iter 163 21334617874 = 1 ∧ iter 239 192011560865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21334617874 ↔ P 192011560865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 21334617874 = iter 238 192011560865 := by
  decide +kernel
/-- Cell 16 at j = 1130: u = 27811 + 1130*131072 = 148139171, B = 85328162578, arrivals 149/165. -/
theorem cell16_arrivals :
    iter 149 85328162578 = 1 ∧ iter 165 767953463201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85328162578 ↔ P 767953463201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 85328162578 = iter 164 767953463201 := by
  decide +kernel
/-- Cell 17 at j = 1130: u = 224419 + 1130*262144 = 296447139, B = 170753552146, arrivals 139/166. -/
theorem cell17_arrivals :
    iter 139 170753552146 = 1 ∧ iter 166 1536781969313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170753552146 ↔ P 1536781969313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 170753552146 ≠ iter k 1536781969313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1130: u = 93347 + 1130*524288 = 592538787, B = 341302341394, arrivals 167/135. -/
theorem cell18_arrivals :
    iter 167 341302341394 = 1 ∧ iter 135 3071721072545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341302341394 ↔ P 3071721072545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 341302341394 = iter 166 3071721072545 := by
  decide +kernel
/-- Cell 28 at j = 1130: u = 409824419 + 1130*452984832 = 512282684579, B = 295074826317586, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 295074826317586 = 1 ∧ iter 248 2655673436858273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295074826317586 ↔ P 2655673436858273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 27757078778. -/
theorem cell28_meet : iter 53 295074826317586 = iter 53 2655673436858273 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1130: [1, 5, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2604178 ≠ iter k 23437601 ∧
    iter k 41658130 ≠ iter k 374923169 ∧
    iter k 1333096210 ≠ iter k 11997865889 ∧
    iter k 2666688274 ≠ iter k 24000194465 ∧
    iter k 170753552146 ≠ iter k 1536781969313 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1130
