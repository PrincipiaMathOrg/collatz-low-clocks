set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2109.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2109, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2109 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2109.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2109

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










/-- Cell 0 at j = 2109: u = 0 + 2109*2 = 4218, B = 2429650, arrivals 45/153. -/
theorem cell0_arrivals :
    iter 45 2429650 = 1 ∧ iter 153 21866849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2429650 ↔ P 21866849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2429650 = iter 152 21866849 := by
  decide +kernel
/-- Cell 1 at j = 2109: u = 1 + 2109*4 = 8437, B = 4859794, arrivals 78/154. -/
theorem cell1_arrivals :
    iter 78 4859794 = 1 ∧ iter 154 43738145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4859794 ↔ P 43738145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4859794 = iter 153 43738145 := by
  decide +kernel
/-- Cell 2 at j = 2109: u = 7 + 2109*8 = 16879, B = 9722386, arrivals 79/131. -/
theorem cell2_arrivals :
    iter 79 9722386 = 1 ∧ iter 131 87501473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9722386 ↔ P 87501473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 9722386 = iter 130 87501473 := by
  decide +kernel
/-- Cell 3 at j = 2109: u = 11 + 2109*16 = 33755, B = 19442962, arrivals 137/156. -/
theorem cell3_arrivals :
    iter 137 19442962 = 1 ∧ iter 156 174986657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19442962 ↔ P 174986657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19442962 ≠ iter k 174986657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2109: u = 19 + 2109*32 = 67507, B = 38884114, arrivals 81/138. -/
theorem cell4_arrivals :
    iter 81 38884114 = 1 ∧ iter 138 349957025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38884114 ↔ P 349957025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38884114 ≠ iter k 349957025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2109: u = 3 + 2109*64 = 134979, B = 77747986, arrivals 177/223. -/
theorem cell5_arrivals :
    iter 177 77747986 = 1 ∧ iter 223 699731873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77747986 ↔ P 699731873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 222, value 2. -/
theorem cell5_meet : iter 222 77747986 = iter 222 699731873 := by
  decide +kernel
/-- Cell 6 at j = 2109: u = 99 + 2109*128 = 270051, B = 155549458, arrivals 94/224. -/
theorem cell6_arrivals :
    iter 94 155549458 = 1 ∧ iter 224 1399945121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155549458 ↔ P 1399945121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 223, value 2. -/
theorem cell6_meet : iter 223 155549458 = iter 223 1399945121 := by
  decide +kernel
/-- Cell 7 at j = 2109: u = 35 + 2109*256 = 539939, B = 311004946, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 311004946 = 1 ∧ iter 136 2799044513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311004946 ↔ P 2799044513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 14777255. -/
theorem cell7_meet : iter 25 311004946 = iter 25 2799044513 := by
  decide +kernel
/-- Cell 8 at j = 2109: u = 419 + 2109*512 = 1080227, B = 622210834, arrivals 85/161. -/
theorem cell8_arrivals :
    iter 85 622210834 = 1 ∧ iter 161 5599897505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622210834 ↔ P 5599897505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 622210834 = iter 160 5599897505 := by
  decide +kernel
/-- Cell 9 at j = 2109: u = 675 + 2109*1024 = 2160291, B = 1244327698, arrivals 97/154. -/
theorem cell9_arrivals :
    iter 97 1244327698 = 1 ∧ iter 154 11198949281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244327698 ↔ P 11198949281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1244327698 ≠ iter k 11198949281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2109: u = 163 + 2109*2048 = 4319395, B = 2487971602, arrivals 171/182. -/
theorem cell10_arrivals :
    iter 171 2487971602 = 1 ∧ iter 182 22391744417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2487971602 ↔ P 22391744417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2487971602 ≠ iter k 22391744417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2109: u = 1187 + 2109*4096 = 8639651, B = 4976439058, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 4976439058 = 1 ∧ iter 183 44787951521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4976439058 ↔ P 44787951521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 14027861. -/
theorem cell11_meet : iter 37 4976439058 = iter 37 44787951521 := by
  decide +kernel
/-- Cell 12 at j = 2109: u = 7331 + 2109*8192 = 17284259, B = 9955733266, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9955733266 = 1 ∧ iter 157 89601599393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9955733266 ↔ P 89601599393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 911. -/
theorem cell12_meet : iter 128 9955733266 = iter 128 89601599393 := by
  decide +kernel
/-- Cell 13 at j = 2109: u = 3235 + 2109*16384 = 34557091, B = 19904884498, arrivals 166/185. -/
theorem cell13_arrivals :
    iter 166 19904884498 = 1 ∧ iter 185 179143960481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19904884498 ↔ P 179143960481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19904884498 ≠ iter k 179143960481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2109: u = 11427 + 2109*32768 = 69119139, B = 39812624146, arrivals 178/143. -/
theorem cell14_arrivals :
    iter 178 39812624146 = 1 ∧ iter 143 358313617313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39812624146 ↔ P 358313617313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39812624146 ≠ iter k 358313617313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2109: u = 27811 + 2109*131072 = 276458659, B = 159240187666, arrivals 169/234. -/
theorem cell16_arrivals :
    iter 169 159240187666 = 1 ∧ iter 234 1433161688993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159240187666 ↔ P 1433161688993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 159240187666 ≠ iter k 1433161688993 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2109: u = 224419 + 2109*262144 = 553086115, B = 318577602322, arrivals 94/170. -/
theorem cell17_arrivals :
    iter 94 318577602322 = 1 ∧ iter 170 2867198420897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318577602322 ↔ P 2867198420897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 318577602322 = iter 169 2867198420897 := by
  decide +kernel
/-- Cell 18 at j = 2109: u = 93347 + 2109*524288 = 1105816739, B = 636950441746, arrivals 152/247. -/
theorem cell18_arrivals :
    iter 152 636950441746 = 1 ∧ iter 247 5732553975713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636950441746 ↔ P 5732553975713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 636950441746 ≠ iter k 5732553975713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2109: u = 409824419 + 2109*452984832 = 955754835107, B = 550514785021714, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 550514785021714 = 1 ∧ iter 241 4954633065195425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550514785021714 ↔ P 4954633065195425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 175, value 47. -/
theorem cell28_meet : iter 175 550514785021714 = iter 175 4954633065195425 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2109: [3, 4, 9, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19442962 ≠ iter k 174986657 ∧
    iter k 38884114 ≠ iter k 349957025 ∧
    iter k 1244327698 ≠ iter k 11198949281 ∧
    iter k 2487971602 ≠ iter k 22391744417 ∧
    iter k 19904884498 ≠ iter k 179143960481 ∧
    iter k 39812624146 ≠ iter k 358313617313 ∧
    iter k 159240187666 ≠ iter k 1433161688993 ∧
    iter k 636950441746 ≠ iter k 5732553975713 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2109
