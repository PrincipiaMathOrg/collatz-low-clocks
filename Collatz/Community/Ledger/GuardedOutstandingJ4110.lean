set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4110.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4110, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4110 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4110.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4110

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










/-- Cell 0 at j = 4110: u = 0 + 4110*2 = 8220, B = 4734802, arrivals 108/146. -/
theorem cell0_arrivals :
    iter 108 4734802 = 1 ∧ iter 146 42613217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4734802 ↔ P 42613217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4734802 = iter 145 42613217 := by
  decide +kernel
/-- Cell 1 at j = 4110: u = 1 + 4110*4 = 16441, B = 9470098, arrivals 117/128. -/
theorem cell1_arrivals :
    iter 117 9470098 = 1 ∧ iter 128 85230881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9470098 ↔ P 85230881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9470098 ≠ iter k 85230881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4110: u = 7 + 4110*8 = 32887, B = 18942994, arrivals 148/259. -/
theorem cell2_arrivals :
    iter 148 18942994 = 1 ∧ iter 259 170486945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18942994 ↔ P 170486945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18942994 ≠ iter k 170486945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4110: u = 11 + 4110*16 = 65771, B = 37884178, arrivals 187/260. -/
theorem cell3_arrivals :
    iter 187 37884178 = 1 ∧ iter 260 340957601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37884178 ↔ P 340957601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37884178 ≠ iter k 340957601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4110: u = 19 + 4110*32 = 131539, B = 75766546, arrivals 88/261. -/
theorem cell4_arrivals :
    iter 88 75766546 = 1 ∧ iter 261 681898913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75766546 ↔ P 681898913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75766546 ≠ iter k 681898913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4110: u = 3 + 4110*64 = 263043, B = 151512850, arrivals 89/173. -/
theorem cell5_arrivals :
    iter 89 151512850 = 1 ∧ iter 173 1363615649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151512850 ↔ P 1363615649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 151512850 = iter 172 1363615649 := by
  decide +kernel
/-- Cell 6 at j = 4110: u = 99 + 4110*128 = 526179, B = 303079186, arrivals 152/114. -/
theorem cell6_arrivals :
    iter 152 303079186 = 1 ∧ iter 114 2727712673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303079186 ↔ P 2727712673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 303079186 = iter 151 2727712673 := by
  decide +kernel
/-- Cell 7 at j = 4110: u = 35 + 4110*256 = 1052195, B = 606064402, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 606064402 = 1 ∧ iter 175 5454579617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606064402 ↔ P 5454579617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 19197911. -/
theorem cell7_meet : iter 24 606064402 = iter 24 5454579617 := by
  decide +kernel
/-- Cell 8 at j = 4110: u = 419 + 4110*512 = 2104739, B = 1212329746, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1212329746 = 1 ∧ iter 108 10910967713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212329746 ↔ P 10910967713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 136541099. -/
theorem cell8_meet : iter 19 1212329746 = iter 19 10910967713 := by
  decide +kernel
/-- Cell 9 at j = 4110: u = 675 + 4110*1024 = 4209315, B = 2424565522, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2424565522 = 1 ∧ iter 193 21821089697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2424565522 ↔ P 21821089697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 262741097. -/
theorem cell9_meet : iter 46 2424565522 = iter 46 21821089697 := by
  decide +kernel
/-- Cell 10 at j = 4110: u = 163 + 4110*2048 = 8417443, B = 4848447250, arrivals 305/167. -/
theorem cell10_arrivals :
    iter 305 4848447250 = 1 ∧ iter 167 43636025249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4848447250 ↔ P 43636025249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 304, value 2. -/
theorem cell10_meet : iter 304 4848447250 = iter 304 43636025249 := by
  decide +kernel
/-- Cell 11 at j = 4110: u = 1187 + 4110*4096 = 16835747, B = 9697390354, arrivals 203/146. -/
theorem cell11_arrivals :
    iter 203 9697390354 = 1 ∧ iter 146 87276513185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9697390354 ↔ P 87276513185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9697390354 ≠ iter k 87276513185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4110: u = 7331 + 4110*8192 = 33676451, B = 19397635858, arrivals 158/112. -/
theorem cell12_arrivals :
    iter 158 19397635858 = 1 ∧ iter 112 174578722721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19397635858 ↔ P 174578722721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 19397635858 = iter 157 174578722721 := by
  decide +kernel
/-- Cell 13 at j = 4110: u = 3235 + 4110*16384 = 67341475, B = 38788689682, arrivals 167/159. -/
theorem cell13_arrivals :
    iter 167 38788689682 = 1 ∧ iter 159 349098207137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38788689682 ↔ P 349098207137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 38788689682 = iter 166 349098207137 := by
  decide +kernel
/-- Cell 14 at j = 4110: u = 11427 + 4110*32768 = 134687907, B = 77580234514, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 77580234514 = 1 ∧ iter 160 698222110625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77580234514 ↔ P 698222110625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 3383. -/
theorem cell14_meet : iter 72 77580234514 = iter 72 698222110625 := by
  decide +kernel
/-- Cell 16 at j = 4110: u = 27811 + 4110*131072 = 538733731, B = 310310629138, arrivals 100/189. -/
theorem cell16_arrivals :
    iter 100 310310629138 = 1 ∧ iter 189 2792795662241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310310629138 ↔ P 2792795662241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 310310629138 ≠ iter k 2792795662241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4110: u = 224419 + 4110*262144 = 1077636259, B = 620718485266, arrivals 190/255. -/
theorem cell17_arrivals :
    iter 190 620718485266 = 1 ∧ iter 255 5586466367393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620718485266 ↔ P 5586466367393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 620718485266 ≠ iter k 5586466367393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4110: u = 93347 + 4110*524288 = 2154917027, B = 1241232207634, arrivals 172/294. -/
theorem cell18_arrivals :
    iter 172 1241232207634 = 1 ∧ iter 294 11171089868705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241232207634 ↔ P 11171089868705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 293, value 2. -/
theorem cell18_meet : iter 293 1241232207634 = iter 293 11171089868705 := by
  decide +kernel
/-- Cell 28 at j = 4110: u = 409824419 + 4110*452984832 = 1862177483939, B = 1072614230748946, arrivals 261/142. -/
theorem cell28_arrivals :
    iter 261 1072614230748946 = 1 ∧ iter 142 9653528076740513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072614230748946 ↔ P 9653528076740513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1072614230748946 ≠ iter k 9653528076740513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4110: [1, 2, 3, 4, 11, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9470098 ≠ iter k 85230881 ∧
    iter k 18942994 ≠ iter k 170486945 ∧
    iter k 37884178 ≠ iter k 340957601 ∧
    iter k 75766546 ≠ iter k 681898913 ∧
    iter k 9697390354 ≠ iter k 87276513185 ∧
    iter k 310310629138 ≠ iter k 2792795662241 ∧
    iter k 620718485266 ≠ iter k 5586466367393 ∧
    iter k 1072614230748946 ≠ iter k 9653528076740513 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4110
