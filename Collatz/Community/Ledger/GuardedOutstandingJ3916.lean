set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3916.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3916, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3916 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3916.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3916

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










/-- Cell 0 at j = 3916: u = 0 + 3916*2 = 7832, B = 4511314, arrivals 184/146. -/
theorem cell0_arrivals :
    iter 184 4511314 = 1 ∧ iter 146 40601825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4511314 ↔ P 40601825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4511314 = iter 183 40601825 := by
  decide +kernel
/-- Cell 1 at j = 3916: u = 1 + 3916*4 = 15665, B = 9023122, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 9023122 = 1 ∧ iter 139 81208097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9023122 ↔ P 81208097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 193148. -/
theorem cell1_meet : iter 42 9023122 = iter 42 81208097 := by
  decide +kernel
/-- Cell 2 at j = 3916: u = 7 + 3916*8 = 31335, B = 18049042, arrivals 94/78. -/
theorem cell2_arrivals :
    iter 94 18049042 = 1 ∧ iter 78 162441377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18049042 ↔ P 162441377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 18049042 = iter 93 162441377 := by
  decide +kernel
/-- Cell 3 at j = 3916: u = 11 + 3916*16 = 62667, B = 36096274, arrivals 176/79. -/
theorem cell3_arrivals :
    iter 176 36096274 = 1 ∧ iter 79 324866465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36096274 ↔ P 324866465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36096274 ≠ iter k 324866465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3916: u = 19 + 3916*32 = 125331, B = 72190738, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 72190738 = 1 ∧ iter 96 649716641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72190738 ↔ P 649716641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 90443. -/
theorem cell4_meet : iter 35 72190738 = iter 35 649716641 := by
  decide +kernel
/-- Cell 5 at j = 3916: u = 3 + 3916*64 = 250627, B = 144361234, arrivals 151/143. -/
theorem cell5_arrivals :
    iter 151 144361234 = 1 ∧ iter 143 1299251105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144361234 ↔ P 1299251105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 144361234 = iter 150 1299251105 := by
  decide +kernel
/-- Cell 6 at j = 3916: u = 99 + 3916*128 = 501347, B = 288775954, arrivals 114/82. -/
theorem cell6_arrivals :
    iter 114 288775954 = 1 ∧ iter 82 2598983585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288775954 ↔ P 2598983585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 288775954 = iter 113 2598983585 := by
  decide +kernel
/-- Cell 7 at j = 3916: u = 35 + 3916*256 = 1002531, B = 577457938, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 577457938 = 1 ∧ iter 145 5197121441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577457938 ↔ P 5197121441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57810998. -/
theorem cell7_meet : iter 16 577457938 = iter 16 5197121441 := by
  decide +kernel
/-- Cell 8 at j = 3916: u = 419 + 3916*512 = 2005411, B = 1155116818, arrivals 173/100. -/
theorem cell8_arrivals :
    iter 173 1155116818 = 1 ∧ iter 100 10396051361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155116818 ↔ P 10396051361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1155116818 ≠ iter k 10396051361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3916: u = 675 + 3916*1024 = 4010659, B = 2310139666, arrivals 174/182. -/
theorem cell9_arrivals :
    iter 174 2310139666 = 1 ∧ iter 182 20791256993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2310139666 ↔ P 20791256993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 2310139666 = iter 181 20791256993 := by
  decide +kernel
/-- Cell 10 at j = 3916: u = 163 + 3916*2048 = 8020131, B = 4619595538, arrivals 148/121. -/
theorem cell10_arrivals :
    iter 148 4619595538 = 1 ∧ iter 121 41576359841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4619595538 ↔ P 41576359841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4619595538 ≠ iter k 41576359841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3916: u = 1187 + 3916*4096 = 16041123, B = 9239686930, arrivals 122/149. -/
theorem cell11_arrivals :
    iter 122 9239686930 = 1 ∧ iter 149 83157182369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9239686930 ↔ P 83157182369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9239686930 ≠ iter k 83157182369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3916: u = 7331 + 3916*8192 = 32087203, B = 18482229010, arrivals 158/185. -/
theorem cell12_arrivals :
    iter 158 18482229010 = 1 ∧ iter 185 166340061089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18482229010 ↔ P 166340061089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18482229010 ≠ iter k 166340061089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3916: u = 3235 + 3916*16384 = 64162979, B = 36957875986, arrivals 197/262. -/
theorem cell13_arrivals :
    iter 197 36957875986 = 1 ∧ iter 262 332620883873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36957875986 ↔ P 332620883873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36957875986 ≠ iter k 332620883873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3916: u = 11427 + 3916*32768 = 128330915, B = 73918607122, arrivals 190/198. -/
theorem cell14_arrivals :
    iter 190 73918607122 = 1 ∧ iter 198 665267464097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73918607122 ↔ P 665267464097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 73918607122 = iter 197 665267464097 := by
  decide +kernel
/-- Cell 16 at j = 3916: u = 27811 + 3916*131072 = 513305763, B = 295664119570, arrivals 162/189. -/
theorem cell16_arrivals :
    iter 162 295664119570 = 1 ∧ iter 189 2660977076129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295664119570 ↔ P 2660977076129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 295664119570 ≠ iter k 2660977076129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3916: u = 224419 + 3916*262144 = 1026780323, B = 591425466130, arrivals 93/190. -/
theorem cell17_arrivals :
    iter 93 591425466130 = 1 ∧ iter 190 5322829195169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591425466130 ↔ P 5322829195169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 591425466130 ≠ iter k 5322829195169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3916: u = 93347 + 3916*524288 = 2053205155, B = 1182646169362, arrivals 267/267. -/
theorem cell18_arrivals :
    iter 267 1182646169362 = 1 ∧ iter 267 10643815524257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182646169362 ↔ P 10643815524257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 113150. -/
theorem cell18_meet : iter 120 1182646169362 = iter 120 10643815524257 := by
  decide +kernel
/-- Cell 28 at j = 3916: u = 409824419 + 3916*452984832 = 1774298426531, B = 1021995893681938, arrivals 199/291. -/
theorem cell28_arrivals :
    iter 199 1021995893681938 = 1 ∧ iter 291 9197963043137441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021995893681938 ↔ P 9197963043137441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1021995893681938 = iter 290 9197963043137441 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3916: [3, 8, 10, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36096274 ≠ iter k 324866465 ∧
    iter k 1155116818 ≠ iter k 10396051361 ∧
    iter k 4619595538 ≠ iter k 41576359841 ∧
    iter k 9239686930 ≠ iter k 83157182369 ∧
    iter k 18482229010 ≠ iter k 166340061089 ∧
    iter k 36957875986 ≠ iter k 332620883873 ∧
    iter k 295664119570 ≠ iter k 2660977076129 ∧
    iter k 591425466130 ≠ iter k 5322829195169 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3916
