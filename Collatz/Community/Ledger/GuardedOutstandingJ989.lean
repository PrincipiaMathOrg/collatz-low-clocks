set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 989.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 989, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 989 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 989.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ989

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










/-- Cell 0 at j = 989: u = 0 + 989*2 = 1978, B = 1139410, arrivals 55/163. -/
theorem cell0_arrivals :
    iter 55 1139410 = 1 ∧ iter 163 10254689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139410 ↔ P 10254689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 1139410 = iter 162 10254689 := by
  decide +kernel
/-- Cell 1 at j = 989: u = 1 + 989*4 = 3957, B = 2279314, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 2279314 = 1 ∧ iter 118 20513825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2279314 ↔ P 20513825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 2288. -/
theorem cell1_meet : iter 48 2279314 = iter 48 20513825 := by
  decide +kernel
/-- Cell 2 at j = 989: u = 7 + 989*8 = 7919, B = 4561426, arrivals 146/89. -/
theorem cell2_arrivals :
    iter 146 4561426 = 1 ∧ iter 89 41052833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4561426 ↔ P 41052833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4561426 ≠ iter k 41052833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 989: u = 11 + 989*16 = 15835, B = 9121042, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 9121042 = 1 ∧ iter 93 82089377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9121042 ↔ P 82089377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 385229. -/
theorem cell3_meet : iter 22 9121042 = iter 22 82089377 := by
  decide +kernel
/-- Cell 4 at j = 989: u = 19 + 989*32 = 31667, B = 18240274, arrivals 110/167. -/
theorem cell4_arrivals :
    iter 110 18240274 = 1 ∧ iter 167 164162465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18240274 ↔ P 164162465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18240274 ≠ iter k 164162465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 989: u = 3 + 989*64 = 63299, B = 36460306, arrivals 168/76. -/
theorem cell5_arrivals :
    iter 168 36460306 = 1 ∧ iter 76 328142753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36460306 ↔ P 328142753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 36460306 = iter 167 328142753 := by
  decide +kernel
/-- Cell 6 at j = 989: u = 99 + 989*128 = 126691, B = 72974098, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 72974098 = 1 ∧ iter 131 656766881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72974098 ↔ P 656766881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 2600498. -/
theorem cell6_meet : iter 27 72974098 = iter 27 656766881 := by
  decide +kernel
/-- Cell 7 at j = 989: u = 35 + 989*256 = 253219, B = 145854226, arrivals 132/94. -/
theorem cell7_arrivals :
    iter 132 145854226 = 1 ∧ iter 94 1312688033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145854226 ↔ P 1312688033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 145854226 = iter 131 1312688033 := by
  decide +kernel
/-- Cell 8 at j = 989: u = 419 + 989*512 = 506787, B = 291909394, arrivals 133/152. -/
theorem cell8_arrivals :
    iter 133 291909394 = 1 ∧ iter 152 2627184545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291909394 ↔ P 2627184545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 291909394 ≠ iter k 2627184545 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 989: u = 675 + 989*1024 = 1013411, B = 583724818, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 583724818 = 1 ∧ iter 115 5253523361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583724818 ↔ P 5253523361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 99, value 74. -/
theorem cell9_meet : iter 99 583724818 = iter 99 5253523361 := by
  decide +kernel
/-- Cell 10 at j = 989: u = 163 + 989*2048 = 2025635, B = 1166765842, arrivals 116/192. -/
theorem cell10_arrivals :
    iter 116 1166765842 = 1 ∧ iter 192 10500892577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166765842 ↔ P 10500892577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 1166765842 = iter 191 10500892577 := by
  decide +kernel
/-- Cell 11 at j = 989: u = 1187 + 989*4096 = 4052131, B = 2334027538, arrivals 182/166. -/
theorem cell11_arrivals :
    iter 182 2334027538 = 1 ∧ iter 166 21006247841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2334027538 ↔ P 21006247841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 2334027538 = iter 181 21006247841 := by
  decide +kernel
/-- Cell 12 at j = 989: u = 7331 + 989*8192 = 8109219, B = 4670910226, arrivals 99/102. -/
theorem cell12_arrivals :
    iter 99 4670910226 = 1 ∧ iter 102 42038192033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4670910226 ↔ P 42038192033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4670910226 ≠ iter k 42038192033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 989: u = 3235 + 989*16384 = 16207011, B = 9335238418, arrivals 119/103. -/
theorem cell13_arrivals :
    iter 119 9335238418 = 1 ∧ iter 103 84017145761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9335238418 ↔ P 84017145761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 2. -/
theorem cell13_meet : iter 118 9335238418 = iter 118 84017145761 := by
  decide +kernel
/-- Cell 14 at j = 989: u = 11427 + 989*32768 = 32418979, B = 18673331986, arrivals 185/139. -/
theorem cell14_arrivals :
    iter 185 18673331986 = 1 ∧ iter 139 168059987873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18673331986 ↔ P 168059987873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 18673331986 = iter 184 168059987873 := by
  decide +kernel
/-- Cell 16 at j = 989: u = 27811 + 989*131072 = 129658019, B = 74683019026, arrivals 187/141. -/
theorem cell16_arrivals :
    iter 187 74683019026 = 1 ∧ iter 141 672147171233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74683019026 ↔ P 672147171233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 74683019026 = iter 186 672147171233 := by
  decide +kernel
/-- Cell 17 at j = 989: u = 224419 + 989*262144 = 259484835, B = 149463265042, arrivals 161/142. -/
theorem cell17_arrivals :
    iter 161 149463265042 = 1 ∧ iter 142 1345169385377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149463265042 ↔ P 1345169385377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 149463265042 ≠ iter k 1345169385377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 989: u = 93347 + 989*524288 = 518614179, B = 298721767186, arrivals 108/192. -/
theorem cell18_arrivals :
    iter 108 298721767186 = 1 ∧ iter 192 2688495904673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298721767186 ↔ P 2688495904673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 298721767186 = iter 191 2688495904673 := by
  decide +kernel
/-- Cell 28 at j = 989: u = 409824419 + 989*452984832 = 448411823267, B = 258285210201874, arrivals 129/129. -/
theorem cell28_arrivals :
    iter 129 258285210201874 = 1 ∧ iter 129 2324566891816865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258285210201874 ↔ P 2324566891816865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 2277783344. -/
theorem cell28_meet : iter 58 258285210201874 = iter 58 2324566891816865 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 989: [2, 4, 8, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4561426 ≠ iter k 41052833 ∧
    iter k 18240274 ≠ iter k 164162465 ∧
    iter k 291909394 ≠ iter k 2627184545 ∧
    iter k 4670910226 ≠ iter k 42038192033 ∧
    iter k 149463265042 ≠ iter k 1345169385377 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ989
