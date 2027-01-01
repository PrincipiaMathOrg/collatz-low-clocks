set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2841.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2841, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2841 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2841.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2841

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










/-- Cell 0 at j = 2841: u = 0 + 2841*2 = 5682, B = 3272914, arrivals 128/201. -/
theorem cell0_arrivals :
    iter 128 3272914 = 1 ∧ iter 201 29456225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3272914 ↔ P 29456225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3272914 ≠ iter k 29456225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2841: u = 1 + 2841*4 = 11365, B = 6546322, arrivals 64/175. -/
theorem cell1_arrivals :
    iter 64 6546322 = 1 ∧ iter 175 58916897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6546322 ↔ P 58916897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6546322 ≠ iter k 58916897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2841: u = 7 + 2841*8 = 22735, B = 13095442, arrivals 54/176. -/
theorem cell2_arrivals :
    iter 54 13095442 = 1 ∧ iter 176 117858977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13095442 ↔ P 117858977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 13095442 = iter 175 117858977 := by
  decide +kernel
/-- Cell 3 at j = 2841: u = 11 + 2841*16 = 45467, B = 26189074, arrivals 177/177. -/
theorem cell3_arrivals :
    iter 177 26189074 = 1 ∧ iter 177 235701665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26189074 ↔ P 235701665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 3161. -/
theorem cell3_meet : iter 78 26189074 = iter 78 235701665 := by
  decide +kernel
/-- Cell 4 at j = 2841: u = 19 + 2841*32 = 90931, B = 52376338, arrivals 148/186. -/
theorem cell4_arrivals :
    iter 148 52376338 = 1 ∧ iter 186 471387041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52376338 ↔ P 471387041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 52376338 = iter 185 471387041 := by
  decide +kernel
/-- Cell 5 at j = 2841: u = 3 + 2841*64 = 181827, B = 104732434, arrivals 206/206. -/
theorem cell5_arrivals :
    iter 206 104732434 = 1 ∧ iter 206 942591905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104732434 ↔ P 942591905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 3422. -/
theorem cell5_meet : iter 110 104732434 = iter 110 942591905 := by
  decide +kernel
/-- Cell 6 at j = 2841: u = 99 + 2841*128 = 363747, B = 209518354, arrivals 104/188. -/
theorem cell6_arrivals :
    iter 104 209518354 = 1 ∧ iter 188 1885665185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209518354 ↔ P 1885665185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 187, value 2. -/
theorem cell6_meet : iter 187 209518354 = iter 187 1885665185 := by
  decide +kernel
/-- Cell 7 at j = 2841: u = 35 + 2841*256 = 727331, B = 418942738, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 418942738 = 1 ∧ iter 105 3770484641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418942738 ↔ P 3770484641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 62912369. -/
theorem cell7_meet : iter 17 418942738 = iter 17 3770484641 := by
  decide +kernel
/-- Cell 8 at j = 2841: u = 419 + 2841*512 = 1455011, B = 838086418, arrivals 182/144. -/
theorem cell8_arrivals :
    iter 182 838086418 = 1 ∧ iter 144 7542777761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838086418 ↔ P 7542777761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 838086418 = iter 181 7542777761 := by
  decide +kernel
/-- Cell 9 at j = 2841: u = 675 + 2841*1024 = 2909859, B = 1676078866, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 1676078866 = 1 ∧ iter 164 15084709793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1676078866 ↔ P 15084709793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 1399889. -/
theorem cell9_meet : iter 34 1676078866 = iter 34 15084709793 := by
  decide +kernel
/-- Cell 10 at j = 2841: u = 163 + 2841*2048 = 5818531, B = 3351473938, arrivals 184/230. -/
theorem cell10_arrivals :
    iter 184 3351473938 = 1 ∧ iter 230 30163265441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3351473938 ↔ P 30163265441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 3351473938 = iter 229 30163265441 := by
  decide +kernel
/-- Cell 11 at j = 2841: u = 1187 + 2841*4096 = 11637923, B = 6703443730, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6703443730 = 1 ∧ iter 185 60330993569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6703443730 ↔ P 60330993569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 7566950. -/
theorem cell11_meet : iter 51 6703443730 = iter 51 60330993569 := by
  decide +kernel
/-- Cell 12 at j = 2841: u = 7331 + 2841*8192 = 23280803, B = 13409742610, arrivals 186/159. -/
theorem cell12_arrivals :
    iter 186 13409742610 = 1 ∧ iter 159 120687683489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13409742610 ↔ P 120687683489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13409742610 ≠ iter k 120687683489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2841: u = 3235 + 2841*16384 = 46550179, B = 26812903186, arrivals 233/187. -/
theorem cell13_arrivals :
    iter 233 26812903186 = 1 ∧ iter 187 241316128673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26812903186 ↔ P 241316128673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 26812903186 = iter 232 241316128673 := by
  decide +kernel
/-- Cell 14 at j = 2841: u = 11427 + 2841*32768 = 93105315, B = 53628661522, arrivals 215/158. -/
theorem cell14_arrivals :
    iter 215 53628661522 = 1 ∧ iter 158 482657953697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53628661522 ↔ P 482657953697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53628661522 ≠ iter k 482657953697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2841: u = 27811 + 2841*131072 = 372403363, B = 214504337170, arrivals 163/144. -/
theorem cell16_arrivals :
    iter 163 214504337170 = 1 ∧ iter 144 1930539034529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214504337170 ↔ P 1930539034529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 214504337170 ≠ iter k 1930539034529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2841: u = 224419 + 2841*262144 = 744975523, B = 429105901330, arrivals 199/237. -/
theorem cell17_arrivals :
    iter 199 429105901330 = 1 ∧ iter 237 3861953111969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429105901330 ↔ P 3861953111969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 429105901330 = iter 236 3861953111969 := by
  decide +kernel
/-- Cell 18 at j = 2841: u = 93347 + 2841*524288 = 1489595555, B = 858007039762, arrivals 116/162. -/
theorem cell18_arrivals :
    iter 116 858007039762 = 1 ∧ iter 162 7722063357857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858007039762 ↔ P 7722063357857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 858007039762 = iter 161 7722063357857 := by
  decide +kernel
/-- Cell 28 at j = 2841: u = 409824419 + 2841*452984832 = 1287339732131, B = 741507685707538, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 741507685707538 = 1 ∧ iter 197 6673569171367841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741507685707538 ↔ P 6673569171367841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 154829828855. -/
theorem cell28_meet : iter 36 741507685707538 = iter 36 6673569171367841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2841: [0, 1, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3272914 ≠ iter k 29456225 ∧
    iter k 6546322 ≠ iter k 58916897 ∧
    iter k 13409742610 ≠ iter k 120687683489 ∧
    iter k 53628661522 ≠ iter k 482657953697 ∧
    iter k 214504337170 ≠ iter k 1930539034529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2841
