set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1771.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1771, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1771 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1771.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1771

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










/-- Cell 0 at j = 1771: u = 0 + 1771*2 = 3542, B = 2040274, arrivals 186/91. -/
theorem cell0_arrivals :
    iter 186 2040274 = 1 ∧ iter 91 18362465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2040274 ↔ P 18362465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2040274 ≠ iter k 18362465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1771: u = 1 + 1771*4 = 7085, B = 4081042, arrivals 157/168. -/
theorem cell1_arrivals :
    iter 157 4081042 = 1 ∧ iter 168 36729377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4081042 ↔ P 36729377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4081042 ≠ iter k 36729377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1771: u = 7 + 1771*8 = 14175, B = 8164882, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 8164882 = 1 ∧ iter 85 73483937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8164882 ↔ P 73483937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 20459. -/
theorem cell2_meet : iter 34 8164882 = iter 34 73483937 := by
  decide +kernel
/-- Cell 3 at j = 1771: u = 11 + 1771*16 = 28347, B = 16327954, arrivals 159/132. -/
theorem cell3_arrivals :
    iter 159 16327954 = 1 ∧ iter 132 146951585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16327954 ↔ P 146951585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16327954 ≠ iter k 146951585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1771: u = 19 + 1771*32 = 56691, B = 32654098, arrivals 63/152. -/
theorem cell4_arrivals :
    iter 63 32654098 = 1 ∧ iter 152 293886881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32654098 ↔ P 293886881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32654098 ≠ iter k 293886881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1771: u = 3 + 1771*64 = 113347, B = 65287954, arrivals 134/99. -/
theorem cell5_arrivals :
    iter 134 65287954 = 1 ∧ iter 99 587591585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65287954 ↔ P 587591585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65287954 ≠ iter k 587591585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1771: u = 99 + 1771*128 = 226787, B = 130629394, arrivals 154/116. -/
theorem cell6_arrivals :
    iter 154 130629394 = 1 ∧ iter 116 1175664545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130629394 ↔ P 1175664545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 130629394 = iter 153 1175664545 := by
  decide +kernel
/-- Cell 7 at j = 1771: u = 35 + 1771*256 = 453411, B = 261164818, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 261164818 = 1 ∧ iter 136 2350483361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261164818 ↔ P 2350483361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 132363983. -/
theorem cell7_meet : iter 20 261164818 = iter 20 2350483361 := by
  decide +kernel
/-- Cell 8 at j = 1771: u = 419 + 1771*512 = 907171, B = 522530578, arrivals 137/221. -/
theorem cell8_arrivals :
    iter 137 522530578 = 1 ∧ iter 221 4702775201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522530578 ↔ P 4702775201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 220, value 2. -/
theorem cell8_meet : iter 220 522530578 = iter 220 4702775201 := by
  decide +kernel
/-- Cell 9 at j = 1771: u = 675 + 1771*1024 = 1814179, B = 1044967186, arrivals 138/157. -/
theorem cell9_arrivals :
    iter 138 1044967186 = 1 ∧ iter 157 9404704673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044967186 ↔ P 9404704673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1044967186 ≠ iter k 9404704673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1771: u = 163 + 1771*2048 = 3627171, B = 2089250578, arrivals 166/177. -/
theorem cell10_arrivals :
    iter 166 2089250578 = 1 ∧ iter 177 18803255201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2089250578 ↔ P 18803255201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2089250578 ≠ iter k 18803255201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1771: u = 1187 + 1771*4096 = 7255203, B = 4178997010, arrivals 140/140. -/
theorem cell11_arrivals :
    iter 140 4178997010 = 1 ∧ iter 140 37610973089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4178997010 ↔ P 37610973089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 1326746. -/
theorem cell11_meet : iter 56 4178997010 = iter 56 37610973089 := by
  decide +kernel
/-- Cell 12 at j = 1771: u = 7331 + 1771*8192 = 14515363, B = 8360849170, arrivals 198/122. -/
theorem cell12_arrivals :
    iter 198 8360849170 = 1 ∧ iter 122 75247642529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8360849170 ↔ P 75247642529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 8360849170 = iter 197 75247642529 := by
  decide +kernel
/-- Cell 13 at j = 1771: u = 3235 + 1771*16384 = 29019299, B = 16715116306, arrivals 207/207. -/
theorem cell13_arrivals :
    iter 207 16715116306 = 1 ∧ iter 207 150436046753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16715116306 ↔ P 150436046753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 141352472. -/
theorem cell13_meet : iter 37 16715116306 = iter 37 150436046753 := by
  decide +kernel
/-- Cell 14 at j = 1771: u = 11427 + 1771*32768 = 58043555, B = 33433087762, arrivals 162/200. -/
theorem cell14_arrivals :
    iter 162 33433087762 = 1 ∧ iter 200 300897789857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33433087762 ↔ P 300897789857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 33433087762 = iter 199 300897789857 := by
  decide +kernel
/-- Cell 16 at j = 1771: u = 27811 + 1771*131072 = 232156323, B = 133722042130, arrivals 110/91. -/
theorem cell16_arrivals :
    iter 110 133722042130 = 1 ∧ iter 91 1203498379169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133722042130 ↔ P 1203498379169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 133722042130 ≠ iter k 1203498379169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1771: u = 224419 + 1771*262144 = 464481443, B = 267541311250, arrivals 146/176. -/
theorem cell17_arrivals :
    iter 146 267541311250 = 1 ∧ iter 176 2407871801249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267541311250 ↔ P 2407871801249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 267541311250 = iter 175 2407871801249 := by
  decide +kernel
/-- Cell 18 at j = 1771: u = 93347 + 1771*524288 = 928607395, B = 534877859602, arrivals 147/231. -/
theorem cell18_arrivals :
    iter 147 534877859602 = 1 ∧ iter 231 4813900736417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534877859602 ↔ P 4813900736417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 534877859602 = iter 230 4813900736417 := by
  decide +kernel
/-- Cell 28 at j = 1771: u = 409824419 + 1771*452984832 = 802645961891, B = 462324074049298, arrivals 152/152. -/
theorem cell28_arrivals :
    iter 152 462324074049298 = 1 ∧ iter 152 4160916666443681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462324074049298 ↔ P 4160916666443681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 12885887315. -/
theorem cell28_meet : iter 50 462324074049298 = iter 50 4160916666443681 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1771: [0, 1, 3, 4, 5, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2040274 ≠ iter k 18362465 ∧
    iter k 4081042 ≠ iter k 36729377 ∧
    iter k 16327954 ≠ iter k 146951585 ∧
    iter k 32654098 ≠ iter k 293886881 ∧
    iter k 65287954 ≠ iter k 587591585 ∧
    iter k 1044967186 ≠ iter k 9404704673 ∧
    iter k 2089250578 ≠ iter k 18803255201 ∧
    iter k 133722042130 ≠ iter k 1203498379169 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1771
