set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3041.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3041, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3041 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3041.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3041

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










/-- Cell 0 at j = 3041: u = 0 + 3041*2 = 6082, B = 3503314, arrivals 144/125. -/
theorem cell0_arrivals :
    iter 144 3503314 = 1 ∧ iter 125 31529825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3503314 ↔ P 31529825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3503314 ≠ iter k 31529825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3041: u = 1 + 3041*4 = 12165, B = 7007122, arrivals 126/172. -/
theorem cell1_arrivals :
    iter 126 7007122 = 1 ∧ iter 172 63064097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7007122 ↔ P 63064097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7007122 = iter 171 63064097 := by
  decide +kernel
/-- Cell 2 at j = 3041: u = 7 + 3041*8 = 24335, B = 14017042, arrivals 119/135. -/
theorem cell2_arrivals :
    iter 119 14017042 = 1 ∧ iter 135 126153377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14017042 ↔ P 126153377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14017042 = iter 134 126153377 := by
  decide +kernel
/-- Cell 3 at j = 3041: u = 11 + 3041*16 = 48667, B = 28032274, arrivals 128/120. -/
theorem cell3_arrivals :
    iter 128 28032274 = 1 ∧ iter 120 252290465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28032274 ↔ P 252290465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 28032274 = iter 127 252290465 := by
  decide +kernel
/-- Cell 4 at j = 3041: u = 19 + 3041*32 = 97331, B = 56062738, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 56062738 = 1 ∧ iter 83 504564641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56062738 ↔ P 504564641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 45056. -/
theorem cell4_meet : iter 61 56062738 = iter 61 504564641 := by
  decide +kernel
/-- Cell 5 at j = 3041: u = 3 + 3041*64 = 194627, B = 112105234, arrivals 149/106. -/
theorem cell5_arrivals :
    iter 149 112105234 = 1 ∧ iter 106 1008947105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112105234 ↔ P 1008947105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112105234 ≠ iter k 1008947105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3041: u = 99 + 3041*128 = 389347, B = 224263954, arrivals 150/107. -/
theorem cell6_arrivals :
    iter 150 224263954 = 1 ∧ iter 107 2018375585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224263954 ↔ P 2018375585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 224263954 ≠ iter k 2018375585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3041: u = 35 + 3041*256 = 778531, B = 448433938, arrivals 208/208. -/
theorem cell7_arrivals :
    iter 208 448433938 = 1 ∧ iter 208 4035905441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448433938 ↔ P 4035905441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 67341044. -/
theorem cell7_meet : iter 17 448433938 = iter 17 4035905441 := by
  decide +kernel
/-- Cell 8 at j = 3041: u = 419 + 3041*512 = 1557411, B = 897068818, arrivals 141/125. -/
theorem cell8_arrivals :
    iter 141 897068818 = 1 ∧ iter 125 8073619361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897068818 ↔ P 8073619361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 897068818 = iter 140 8073619361 := by
  decide +kernel
/-- Cell 9 at j = 3041: u = 675 + 3041*1024 = 3114659, B = 1794043666, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1794043666 = 1 ∧ iter 172 16146392993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1794043666 ↔ P 16146392993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 113657519. -/
theorem cell9_meet : iter 23 1794043666 = iter 23 16146392993 := by
  decide +kernel
/-- Cell 10 at j = 3041: u = 163 + 3041*2048 = 6228131, B = 3587403538, arrivals 200/154. -/
theorem cell10_arrivals :
    iter 200 3587403538 = 1 ∧ iter 154 32286631841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3587403538 ↔ P 32286631841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3587403538 = iter 199 32286631841 := by
  decide +kernel
/-- Cell 11 at j = 3041: u = 1187 + 3041*4096 = 12457123, B = 7175302930, arrivals 220/144. -/
theorem cell11_arrivals :
    iter 220 7175302930 = 1 ∧ iter 144 64577726369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7175302930 ↔ P 64577726369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7175302930 = iter 219 64577726369 := by
  decide +kernel
/-- Cell 12 at j = 3041: u = 7331 + 3041*8192 = 24919203, B = 14353461010, arrivals 113/221. -/
theorem cell12_arrivals :
    iter 113 14353461010 = 1 ∧ iter 221 129181149089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14353461010 ↔ P 129181149089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14353461010 = iter 220 129181149089 := by
  decide +kernel
/-- Cell 13 at j = 3041: u = 3235 + 3041*16384 = 49826979, B = 28700339986, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 28700339986 = 1 ∧ iter 114 258303059873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28700339986 ↔ P 258303059873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 108236. -/
theorem cell13_meet : iter 83 28700339986 = iter 83 258303059873 := by
  decide +kernel
/-- Cell 14 at j = 3041: u = 11427 + 3041*32768 = 99658915, B = 57403535122, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 57403535122 = 1 ∧ iter 139 516631816097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57403535122 ↔ P 516631816097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 51374. -/
theorem cell14_meet : iter 93 57403535122 = iter 93 516631816097 := by
  decide +kernel
/-- Cell 16 at j = 3041: u = 27811 + 3041*131072 = 398617763, B = 229603831570, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 229603831570 = 1 ∧ iter 179 2066434484129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229603831570 ↔ P 2066434484129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 127845911. -/
theorem cell16_meet : iter 33 229603831570 = iter 33 2066434484129 := by
  decide +kernel
/-- Cell 17 at j = 3041: u = 224419 + 3041*262144 = 797404323, B = 459304890130, arrivals 218/188. -/
theorem cell17_arrivals :
    iter 218 459304890130 = 1 ∧ iter 188 4133744011169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459304890130 ↔ P 4133744011169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 459304890130 = iter 217 4133744011169 := by
  decide +kernel
/-- Cell 18 at j = 3041: u = 93347 + 3041*524288 = 1594453155, B = 918405017362, arrivals 119/189. -/
theorem cell18_arrivals :
    iter 119 918405017362 = 1 ∧ iter 189 8265645156257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918405017362 ↔ P 8265645156257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 918405017362 = iter 188 8265645156257 := by
  decide +kernel
/-- Cell 28 at j = 3041: u = 409824419 + 3041*452984832 = 1377936698531, B = 793691538353938, arrivals 224/297. -/
theorem cell28_arrivals :
    iter 224 793691538353938 = 1 ∧ iter 297 7143223845185441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793691538353938 ↔ P 7143223845185441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 793691538353938 ≠ iter k 7143223845185441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3041: [0, 5, 6, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3503314 ≠ iter k 31529825 ∧
    iter k 112105234 ≠ iter k 1008947105 ∧
    iter k 224263954 ≠ iter k 2018375585 ∧
    iter k 793691538353938 ≠ iter k 7143223845185441 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3041
