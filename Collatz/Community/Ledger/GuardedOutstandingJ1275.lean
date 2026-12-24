set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1275.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1275, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1275 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1275.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1275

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










/-- Cell 0 at j = 1275: u = 0 + 1275*2 = 2550, B = 1468882, arrivals 138/203. -/
theorem cell0_arrivals :
    iter 138 1468882 = 1 ∧ iter 203 13219937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1468882 ↔ P 13219937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1468882 ≠ iter k 13219937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1275: u = 1 + 1275*4 = 5101, B = 2938258, arrivals 63/101. -/
theorem cell1_arrivals :
    iter 63 2938258 = 1 ∧ iter 101 26444321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2938258 ↔ P 26444321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 2938258 = iter 100 26444321 := by
  decide +kernel
/-- Cell 2 at j = 1275: u = 7 + 1275*8 = 10207, B = 5879314, arrivals 105/140. -/
theorem cell2_arrivals :
    iter 105 5879314 = 1 ∧ iter 140 52913825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5879314 ↔ P 52913825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5879314 ≠ iter k 52913825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1275: u = 11 + 1275*16 = 20411, B = 11756818, arrivals 84/103. -/
theorem cell3_arrivals :
    iter 84 11756818 = 1 ∧ iter 103 105811361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11756818 ↔ P 105811361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11756818 ≠ iter k 105811361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1275: u = 19 + 1275*32 = 40819, B = 23511826, arrivals 85/161. -/
theorem cell4_arrivals :
    iter 85 23511826 = 1 ∧ iter 161 211606433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23511826 ↔ P 211606433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 23511826 = iter 160 211606433 := by
  decide +kernel
/-- Cell 5 at j = 1275: u = 3 + 1275*64 = 81603, B = 47003410, arrivals 208/143. -/
theorem cell5_arrivals :
    iter 208 47003410 = 1 ∧ iter 143 423030689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47003410 ↔ P 423030689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47003410 ≠ iter k 423030689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1275: u = 99 + 1275*128 = 163299, B = 94060306, arrivals 120/125. -/
theorem cell6_arrivals :
    iter 120 94060306 = 1 ∧ iter 125 846542753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94060306 ↔ P 846542753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 94060306 ≠ iter k 846542753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1275: u = 35 + 1275*256 = 326435, B = 188026642, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 188026642 = 1 ∧ iter 191 1692239777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188026642 ↔ P 1692239777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 142943960. -/
theorem cell7_meet : iter 21 188026642 = iter 21 1692239777 := by
  decide +kernel
/-- Cell 8 at j = 1275: u = 419 + 1275*512 = 653219, B = 376254226, arrivals 119/146. -/
theorem cell8_arrivals :
    iter 119 376254226 = 1 ∧ iter 146 3386288033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376254226 ↔ P 3386288033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 376254226 ≠ iter k 3386288033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1275: u = 675 + 1275*1024 = 1306275, B = 752414482, arrivals 128/109. -/
theorem cell9_arrivals :
    iter 128 752414482 = 1 ∧ iter 109 6771730337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752414482 ↔ P 6771730337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 752414482 ≠ iter k 6771730337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1275: u = 163 + 1275*2048 = 2611363, B = 1504145170, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 1504145170 = 1 ∧ iter 110 13537306529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1504145170 ↔ P 13537306529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 31, value 3350099. -/
theorem cell10_meet : iter 31 1504145170 = iter 31 13537306529 := by
  decide +kernel
/-- Cell 11 at j = 1275: u = 1187 + 1275*4096 = 5223587, B = 3008786194, arrivals 138/195. -/
theorem cell11_arrivals :
    iter 138 3008786194 = 1 ∧ iter 195 27079075745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3008786194 ↔ P 27079075745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3008786194 ≠ iter k 27079075745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1275: u = 7331 + 1275*8192 = 10452131, B = 6020427538, arrivals 115/115. -/
theorem cell12_arrivals :
    iter 115 6020427538 = 1 ∧ iter 115 54183847841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6020427538 ↔ P 54183847841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 188777. -/
theorem cell12_meet : iter 53 6020427538 = iter 53 54183847841 := by
  decide +kernel
/-- Cell 13 at j = 1275: u = 3235 + 1275*16384 = 20892835, B = 12034273042, arrivals 216/197. -/
theorem cell13_arrivals :
    iter 216 12034273042 = 1 ∧ iter 197 108308457377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12034273042 ↔ P 108308457377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12034273042 ≠ iter k 108308457377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1275: u = 11427 + 1275*32768 = 41790627, B = 24071401234, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 24071401234 = 1 ∧ iter 144 216642611105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24071401234 ↔ P 216642611105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 3102077. -/
theorem cell14_meet : iter 89 24071401234 = iter 89 216642611105 := by
  decide +kernel
/-- Cell 16 at j = 1275: u = 27811 + 1275*131072 = 167144611, B = 96275296018, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 96275296018 = 1 ∧ iter 154 866477664161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96275296018 ↔ P 866477664161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 190603136. -/
theorem cell16_meet : iter 28 96275296018 = iter 28 866477664161 := by
  decide +kernel
/-- Cell 17 at j = 1275: u = 224419 + 1275*262144 = 334458019, B = 192647819026, arrivals 193/228. -/
theorem cell17_arrivals :
    iter 193 192647819026 = 1 ∧ iter 228 1733830371233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192647819026 ↔ P 1733830371233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 192647819026 ≠ iter k 1733830371233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1275: u = 93347 + 1275*524288 = 668560547, B = 385090875154, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 385090875154 = 1 ∧ iter 221 3465817876385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385090875154 ↔ P 3465817876385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 5690. -/
theorem cell18_meet : iter 175 385090875154 = iter 175 3465817876385 := by
  decide +kernel
/-- Cell 28 at j = 1275: u = 409824419 + 1275*452984832 = 577965485219, B = 332908119486226, arrivals 272/199. -/
theorem cell28_arrivals :
    iter 272 332908119486226 = 1 ∧ iter 199 2996173075376033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332908119486226 ↔ P 2996173075376033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 332908119486226 ≠ iter k 2996173075376033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1275: [0, 2, 3, 5, 6, 8, 9, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1468882 ≠ iter k 13219937 ∧
    iter k 5879314 ≠ iter k 52913825 ∧
    iter k 11756818 ≠ iter k 105811361 ∧
    iter k 47003410 ≠ iter k 423030689 ∧
    iter k 94060306 ≠ iter k 846542753 ∧
    iter k 376254226 ≠ iter k 3386288033 ∧
    iter k 752414482 ≠ iter k 6771730337 ∧
    iter k 3008786194 ≠ iter k 27079075745 ∧
    iter k 12034273042 ≠ iter k 108308457377 ∧
    iter k 192647819026 ≠ iter k 1733830371233 ∧
    iter k 332908119486226 ≠ iter k 2996173075376033 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1275
