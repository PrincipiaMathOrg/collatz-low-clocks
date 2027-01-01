set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4166.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4166, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4166 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4166.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4166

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










/-- Cell 0 at j = 4166: u = 0 + 4166*2 = 8332, B = 4799314, arrivals 116/127. -/
theorem cell0_arrivals :
    iter 116 4799314 = 1 ∧ iter 127 43193825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4799314 ↔ P 43193825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4799314 ≠ iter k 43193825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4166: u = 1 + 4166*4 = 16665, B = 9599122, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 9599122 = 1 ∧ iter 66 86392097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9599122 ↔ P 86392097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 1216262. -/
theorem cell1_meet : iter 22 9599122 = iter 22 86392097 := by
  decide +kernel
/-- Cell 2 at j = 4166: u = 7 + 4166*8 = 33335, B = 19201042, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 19201042 = 1 ∧ iter 151 172809377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19201042 ↔ P 172809377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 17597. -/
theorem cell2_meet : iter 83 19201042 = iter 83 172809377 := by
  decide +kernel
/-- Cell 3 at j = 4166: u = 11 + 4166*16 = 66667, B = 38400274, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 38400274 = 1 ∧ iter 130 345602465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38400274 ↔ P 345602465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1154612. -/
theorem cell3_meet : iter 32 38400274 = iter 32 345602465 := by
  decide +kernel
/-- Cell 4 at j = 4166: u = 19 + 4166*32 = 133331, B = 76798738, arrivals 139/150. -/
theorem cell4_arrivals :
    iter 139 76798738 = 1 ∧ iter 150 691188641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76798738 ↔ P 691188641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76798738 ≠ iter k 691188641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4166: u = 3 + 4166*64 = 266627, B = 153577234, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 153577234 = 1 ∧ iter 132 1382195105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153577234 ↔ P 1382195105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 6486356. -/
theorem cell5_meet : iter 22 153577234 = iter 22 1382195105 := by
  decide +kernel
/-- Cell 6 at j = 4166: u = 99 + 4166*128 = 533347, B = 307207954, arrivals 95/244. -/
theorem cell6_arrivals :
    iter 95 307207954 = 1 ∧ iter 244 2764871585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307207954 ↔ P 2764871585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307207954 ≠ iter k 2764871585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4166: u = 35 + 4166*256 = 1066531, B = 614321938, arrivals 72/283. -/
theorem cell7_arrivals :
    iter 72 614321938 = 1 ∧ iter 283 5528897441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614321938 ↔ P 5528897441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 614321938 ≠ iter k 5528897441 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4166: u = 419 + 4166*512 = 2133411, B = 1228844818, arrivals 157/116. -/
theorem cell8_arrivals :
    iter 157 1228844818 = 1 ∧ iter 116 11059603361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228844818 ↔ P 11059603361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1228844818 ≠ iter k 11059603361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4166: u = 675 + 4166*1024 = 4266659, B = 2457595666, arrivals 174/190. -/
theorem cell9_arrivals :
    iter 174 2457595666 = 1 ∧ iter 190 22118360993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2457595666 ↔ P 22118360993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 2457595666 = iter 189 22118360993 := by
  decide +kernel
/-- Cell 10 at j = 4166: u = 163 + 4166*2048 = 8532131, B = 4914507538, arrivals 75/148. -/
theorem cell10_arrivals :
    iter 75 4914507538 = 1 ∧ iter 148 44230567841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4914507538 ↔ P 44230567841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4914507538 ≠ iter k 44230567841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4166: u = 1187 + 4166*4096 = 17065123, B = 9829510930, arrivals 76/165. -/
theorem cell11_arrivals :
    iter 76 9829510930 = 1 ∧ iter 165 88465598369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9829510930 ↔ P 88465598369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9829510930 ≠ iter k 88465598369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4166: u = 7331 + 4166*8192 = 34135203, B = 19661877010, arrivals 147/250. -/
theorem cell12_arrivals :
    iter 147 19661877010 = 1 ∧ iter 250 176956893089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19661877010 ↔ P 176956893089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19661877010 ≠ iter k 176956893089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4166: u = 3235 + 4166*16384 = 68258979, B = 39317171986, arrivals 167/148. -/
theorem cell13_arrivals :
    iter 167 39317171986 = 1 ∧ iter 148 353854547873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39317171986 ↔ P 353854547873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39317171986 ≠ iter k 353854547873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4166: u = 11427 + 4166*32768 = 136522915, B = 78637199122, arrivals 163/149. -/
theorem cell14_arrivals :
    iter 163 78637199122 = 1 ∧ iter 149 707734792097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78637199122 ↔ P 707734792097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 78637199122 = iter 162 707734792097 := by
  decide +kernel
/-- Cell 16 at j = 4166: u = 27811 + 4166*131072 = 546073763, B = 314538487570, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 314538487570 = 1 ∧ iter 162 2830846388129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314538487570 ↔ P 2830846388129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 55414901. -/
theorem cell16_meet : iter 41 314538487570 = iter 41 2830846388129 := by
  decide +kernel
/-- Cell 17 at j = 4166: u = 224419 + 4166*262144 = 1092316323, B = 629174202130, arrivals 152/166. -/
theorem cell17_arrivals :
    iter 152 629174202130 = 1 ∧ iter 166 5662567819169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629174202130 ↔ P 5662567819169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 629174202130 = iter 165 5662567819169 := by
  decide +kernel
/-- Cell 18 at j = 4166: u = 93347 + 4166*524288 = 2184277155, B = 1258143641362, arrivals 115/153. -/
theorem cell18_arrivals :
    iter 115 1258143641362 = 1 ∧ iter 153 11323292772257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258143641362 ↔ P 11323292772257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 1258143641362 = iter 152 11323292772257 := by
  decide +kernel
/-- Cell 28 at j = 4166: u = 409824419 + 4166*452984832 = 1887544634531, B = 1087225709489938, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 1087225709489938 = 1 ∧ iter 158 9785031385409441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087225709489938 ↔ P 9785031385409441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 45608852. -/
theorem cell28_meet : iter 99 1087225709489938 = iter 99 9785031385409441 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4166: [0, 4, 6, 7, 8, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4799314 ≠ iter k 43193825 ∧
    iter k 76798738 ≠ iter k 691188641 ∧
    iter k 307207954 ≠ iter k 2764871585 ∧
    iter k 614321938 ≠ iter k 5528897441 ∧
    iter k 1228844818 ≠ iter k 11059603361 ∧
    iter k 4914507538 ≠ iter k 44230567841 ∧
    iter k 9829510930 ≠ iter k 88465598369 ∧
    iter k 19661877010 ≠ iter k 176956893089 ∧
    iter k 39317171986 ≠ iter k 353854547873 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4166
