set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1166.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1166, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1166 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1166.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1166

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










/-- Cell 0 at j = 1166: u = 0 + 1166*2 = 2332, B = 1343314, arrivals 65/130. -/
theorem cell0_arrivals :
    iter 65 1343314 = 1 ∧ iter 130 12089825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1343314 ↔ P 12089825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1343314 ≠ iter k 12089825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1166: u = 1 + 1166*4 = 4665, B = 2687122, arrivals 69/66. -/
theorem cell1_arrivals :
    iter 69 2687122 = 1 ∧ iter 66 24184097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2687122 ↔ P 24184097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2687122 ≠ iter k 24184097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1166: u = 7 + 1166*8 = 9335, B = 5377042, arrivals 67/86. -/
theorem cell2_arrivals :
    iter 67 5377042 = 1 ∧ iter 86 48393377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5377042 ↔ P 48393377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5377042 ≠ iter k 48393377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1166: u = 11 + 1166*16 = 18667, B = 10752274, arrivals 209/171. -/
theorem cell3_arrivals :
    iter 209 10752274 = 1 ∧ iter 171 96770465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10752274 ↔ P 96770465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 10752274 = iter 208 96770465 := by
  decide +kernel
/-- Cell 4 at j = 1166: u = 19 + 1166*32 = 37331, B = 21502738, arrivals 218/237. -/
theorem cell4_arrivals :
    iter 218 21502738 = 1 ∧ iter 237 193524641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21502738 ↔ P 193524641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21502738 ≠ iter k 193524641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1166: u = 3 + 1166*64 = 74627, B = 42985234, arrivals 127/135. -/
theorem cell5_arrivals :
    iter 127 42985234 = 1 ∧ iter 135 386867105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42985234 ↔ P 386867105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 42985234 = iter 134 386867105 := by
  decide +kernel
/-- Cell 6 at j = 1166: u = 99 + 1166*128 = 149347, B = 86023954, arrivals 71/174. -/
theorem cell6_arrivals :
    iter 71 86023954 = 1 ∧ iter 174 774215585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86023954 ↔ P 774215585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 86023954 ≠ iter k 774215585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1166: u = 35 + 1166*256 = 298531, B = 171953938, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 171953938 = 1 ∧ iter 99 1547585441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171953938 ↔ P 1547585441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 3631250. -/
theorem cell7_meet : iter 23 171953938 = iter 23 1547585441 := by
  decide +kernel
/-- Cell 8 at j = 1166: u = 419 + 1166*512 = 597411, B = 344108818, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 344108818 = 1 ∧ iter 138 3096979361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344108818 ↔ P 3096979361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 38755955. -/
theorem cell8_meet : iter 19 344108818 = iter 19 3096979361 := by
  decide +kernel
/-- Cell 9 at j = 1166: u = 675 + 1166*1024 = 1194659, B = 688123666, arrivals 215/188. -/
theorem cell9_arrivals :
    iter 215 688123666 = 1 ∧ iter 188 6193112993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688123666 ↔ P 6193112993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 688123666 ≠ iter k 6193112993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1166: u = 163 + 1166*2048 = 2388131, B = 1375563538, arrivals 151/113. -/
theorem cell10_arrivals :
    iter 151 1375563538 = 1 ∧ iter 113 12380071841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1375563538 ↔ P 12380071841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 1375563538 = iter 150 12380071841 := by
  decide +kernel
/-- Cell 11 at j = 1166: u = 1187 + 1166*4096 = 4777123, B = 2751622930, arrivals 244/141. -/
theorem cell11_arrivals :
    iter 244 2751622930 = 1 ∧ iter 141 24764606369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2751622930 ↔ P 24764606369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2751622930 ≠ iter k 24764606369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1166: u = 7331 + 1166*8192 = 9559203, B = 5506101010, arrivals 77/96. -/
theorem cell12_arrivals :
    iter 77 5506101010 = 1 ∧ iter 96 49554909089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5506101010 ↔ P 49554909089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5506101010 ≠ iter k 49554909089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1166: u = 3235 + 1166*16384 = 19106979, B = 11005619986, arrivals 173/241. -/
theorem cell13_arrivals :
    iter 173 11005619986 = 1 ∧ iter 241 99050579873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11005619986 ↔ P 99050579873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 11005619986 = iter 240 99050579873 := by
  decide +kernel
/-- Cell 14 at j = 1166: u = 11427 + 1166*32768 = 38218915, B = 22014095122, arrivals 82/174. -/
theorem cell14_arrivals :
    iter 82 22014095122 = 1 ∧ iter 174 198126856097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22014095122 ↔ P 198126856097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 22014095122 = iter 173 198126856097 := by
  decide +kernel
/-- Cell 16 at j = 1166: u = 27811 + 1166*131072 = 152857763, B = 88046071570, arrivals 222/195. -/
theorem cell16_arrivals :
    iter 222 88046071570 = 1 ∧ iter 195 792414644129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88046071570 ↔ P 792414644129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 88046071570 ≠ iter k 792414644129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1166: u = 224419 + 1166*262144 = 305884323, B = 176189370130, arrivals 82/223. -/
theorem cell17_arrivals :
    iter 82 176189370130 = 1 ∧ iter 223 1585704331169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176189370130 ↔ P 1585704331169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 176189370130 ≠ iter k 1585704331169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1166: u = 93347 + 1166*524288 = 611413155, B = 352173977362, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 352173977362 = 1 ∧ iter 148 3169565796257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352173977362 ↔ P 3169565796257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 52350860. -/
theorem cell18_meet : iter 46 352173977362 = iter 46 3169565796257 := by
  decide +kernel
/-- Cell 28 at j = 1166: u = 409824419 + 1166*452984832 = 528590138531, B = 304467919793938, arrivals 294/275. -/
theorem cell28_arrivals :
    iter 294 304467919793938 = 1 ∧ iter 275 2740211278145441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304467919793938 ↔ P 2740211278145441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 304467919793938 ≠ iter k 2740211278145441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1166: [0, 1, 2, 4, 6, 9, 11, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1343314 ≠ iter k 12089825 ∧
    iter k 2687122 ≠ iter k 24184097 ∧
    iter k 5377042 ≠ iter k 48393377 ∧
    iter k 21502738 ≠ iter k 193524641 ∧
    iter k 86023954 ≠ iter k 774215585 ∧
    iter k 688123666 ≠ iter k 6193112993 ∧
    iter k 2751622930 ≠ iter k 24764606369 ∧
    iter k 5506101010 ≠ iter k 49554909089 ∧
    iter k 88046071570 ≠ iter k 792414644129 ∧
    iter k 176189370130 ≠ iter k 1585704331169 ∧
    iter k 304467919793938 ≠ iter k 2740211278145441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1166
