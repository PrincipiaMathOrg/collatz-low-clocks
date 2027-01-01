set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1949.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1949, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1949 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1949.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1949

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










/-- Cell 0 at j = 1949: u = 0 + 1949*2 = 3898, B = 2245330, arrivals 75/107. -/
theorem cell0_arrivals :
    iter 75 2245330 = 1 ∧ iter 107 20207969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2245330 ↔ P 20207969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2245330 = iter 106 20207969 := by
  decide +kernel
/-- Cell 1 at j = 1949: u = 1 + 1949*4 = 7797, B = 4491154, arrivals 138/92. -/
theorem cell1_arrivals :
    iter 138 4491154 = 1 ∧ iter 92 40420385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4491154 ↔ P 40420385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4491154 = iter 137 40420385 := by
  decide +kernel
/-- Cell 2 at j = 1949: u = 7 + 1949*8 = 15599, B = 8985106, arrivals 158/177. -/
theorem cell2_arrivals :
    iter 158 8985106 = 1 ∧ iter 177 80865953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8985106 ↔ P 80865953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8985106 ≠ iter k 80865953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1949: u = 11 + 1949*16 = 31195, B = 17968402, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 17968402 = 1 ∧ iter 110 161715617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17968402 ↔ P 161715617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 12836. -/
theorem cell3_meet : iter 58 17968402 = iter 58 161715617 := by
  decide +kernel
/-- Cell 4 at j = 1949: u = 19 + 1949*32 = 62387, B = 35934994, arrivals 103/179. -/
theorem cell4_arrivals :
    iter 103 35934994 = 1 ∧ iter 179 323414945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35934994 ↔ P 323414945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 35934994 = iter 178 323414945 := by
  decide +kernel
/-- Cell 5 at j = 1949: u = 3 + 1949*64 = 124739, B = 71849746, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 71849746 = 1 ∧ iter 164 646647713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71849746 ↔ P 646647713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 35515424. -/
theorem cell5_meet : iter 66 71849746 = iter 66 646647713 := by
  decide +kernel
/-- Cell 6 at j = 1949: u = 99 + 1949*128 = 249571, B = 143752978, arrivals 181/181. -/
theorem cell6_arrivals :
    iter 181 143752978 = 1 ∧ iter 181 1293776801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143752978 ↔ P 1293776801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 75, value 46262. -/
theorem cell6_meet : iter 75 143752978 = iter 75 1293776801 := by
  decide +kernel
/-- Cell 7 at j = 1949: u = 35 + 1949*256 = 498979, B = 287411986, arrivals 114/98. -/
theorem cell7_arrivals :
    iter 114 287411986 = 1 ∧ iter 98 2586707873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287411986 ↔ P 2586707873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 2. -/
theorem cell7_meet : iter 113 287411986 = iter 113 2586707873 := by
  decide +kernel
/-- Cell 8 at j = 1949: u = 419 + 1949*512 = 998307, B = 575024914, arrivals 115/99. -/
theorem cell8_arrivals :
    iter 115 575024914 = 1 ∧ iter 99 5175224225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575024914 ↔ P 5175224225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 114, value 2. -/
theorem cell8_meet : iter 114 575024914 = iter 114 5175224225 := by
  decide +kernel
/-- Cell 9 at j = 1949: u = 675 + 1949*1024 = 1996451, B = 1149955858, arrivals 173/165. -/
theorem cell9_arrivals :
    iter 173 1149955858 = 1 ∧ iter 165 10349602721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149955858 ↔ P 10349602721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1149955858 = iter 172 10349602721 := by
  decide +kernel
/-- Cell 10 at j = 1949: u = 163 + 1949*2048 = 3991715, B = 2299227922, arrivals 117/117. -/
theorem cell10_arrivals :
    iter 117 2299227922 = 1 ∧ iter 117 20693051297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2299227922 ↔ P 20693051297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 67, value 28871. -/
theorem cell10_meet : iter 67 2299227922 = iter 67 20693051297 := by
  decide +kernel
/-- Cell 11 at j = 1949: u = 1187 + 1949*4096 = 7984291, B = 4598951698, arrivals 186/186. -/
theorem cell11_arrivals :
    iter 186 4598951698 = 1 ∧ iter 186 41390565281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4598951698 ↔ P 41390565281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 911. -/
theorem cell11_meet : iter 157 4598951698 = iter 157 41390565281 := by
  decide +kernel
/-- Cell 12 at j = 1949: u = 7331 + 1949*8192 = 15973539, B = 9200758546, arrivals 187/195. -/
theorem cell12_arrivals :
    iter 187 9200758546 = 1 ∧ iter 195 82806826913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9200758546 ↔ P 82806826913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 9200758546 = iter 194 82806826913 := by
  decide +kernel
/-- Cell 13 at j = 1949: u = 3235 + 1949*16384 = 31935651, B = 18394935058, arrivals 104/172. -/
theorem cell13_arrivals :
    iter 104 18394935058 = 1 ∧ iter 172 165554415521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18394935058 ↔ P 165554415521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 18394935058 = iter 171 165554415521 := by
  decide +kernel
/-- Cell 14 at j = 1949: u = 11427 + 1949*32768 = 63876259, B = 36792725266, arrivals 189/189. -/
theorem cell14_arrivals :
    iter 189 36792725266 = 1 ∧ iter 189 331134527393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36792725266 ↔ P 331134527393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 373789685. -/
theorem cell14_meet : iter 51 36792725266 = iter 51 331134527393 := by
  decide +kernel
/-- Cell 16 at j = 1949: u = 27811 + 1949*131072 = 255487139, B = 147160592146, arrivals 191/191. -/
theorem cell16_arrivals :
    iter 191 147160592146 = 1 ∧ iter 191 1324445329313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147160592146 ↔ P 1324445329313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 911. -/
theorem cell16_meet : iter 162 147160592146 = iter 162 1324445329313 := by
  decide +kernel
/-- Cell 17 at j = 1949: u = 224419 + 1949*262144 = 511143075, B = 294418411282, arrivals 108/173. -/
theorem cell17_arrivals :
    iter 108 294418411282 = 1 ∧ iter 173 2649765701537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294418411282 ↔ P 2649765701537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 294418411282 ≠ iter k 2649765701537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1949: u = 93347 + 1949*524288 = 1021930659, B = 588632059666, arrivals 193/266. -/
theorem cell18_arrivals :
    iter 193 588632059666 = 1 ∧ iter 266 5297688536993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588632059666 ↔ P 5297688536993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 588632059666 ≠ iter k 5297688536993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1949: u = 409824419 + 1949*452984832 = 883277261987, B = 508767702904594, arrivals 198/168. -/
theorem cell28_arrivals :
    iter 198 508767702904594 = 1 ∧ iter 168 4578909326141345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508767702904594 ↔ P 4578909326141345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 508767702904594 = iter 197 4578909326141345 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1949: [2, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8985106 ≠ iter k 80865953 ∧
    iter k 294418411282 ≠ iter k 2649765701537 ∧
    iter k 588632059666 ≠ iter k 5297688536993 :=
  ⟨cell2_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1949
