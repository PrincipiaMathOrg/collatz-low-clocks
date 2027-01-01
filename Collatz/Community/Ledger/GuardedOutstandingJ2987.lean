set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2987.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2987, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2987 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2987.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2987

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










/-- Cell 0 at j = 2987: u = 0 + 2987*2 = 5974, B = 3441106, arrivals 90/125. -/
theorem cell0_arrivals :
    iter 90 3441106 = 1 ∧ iter 125 30969953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3441106 ↔ P 30969953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3441106 ≠ iter k 30969953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2987: u = 1 + 2987*4 = 11949, B = 6882706, arrivals 72/91. -/
theorem cell1_arrivals :
    iter 72 6882706 = 1 ∧ iter 91 61944353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6882706 ↔ P 61944353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6882706 ≠ iter k 61944353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2987: u = 7 + 2987*8 = 23903, B = 13768210, arrivals 206/127. -/
theorem cell2_arrivals :
    iter 206 13768210 = 1 ∧ iter 127 123913889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13768210 ↔ P 123913889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13768210 ≠ iter k 123913889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2987: u = 11 + 2987*16 = 47803, B = 27534610, arrivals 90/93. -/
theorem cell3_arrivals :
    iter 90 27534610 = 1 ∧ iter 93 247811489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27534610 ↔ P 247811489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27534610 ≠ iter k 247811489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2987: u = 19 + 2987*32 = 95603, B = 55067410, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 55067410 = 1 ∧ iter 156 495606689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55067410 ↔ P 495606689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 5967452. -/
theorem cell4_meet : iter 46 55067410 = iter 46 495606689 := by
  decide +kernel
/-- Cell 5 at j = 2987: u = 3 + 2987*64 = 191171, B = 110114578, arrivals 130/233. -/
theorem cell5_arrivals :
    iter 130 110114578 = 1 ∧ iter 233 991031201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110114578 ↔ P 991031201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110114578 ≠ iter k 991031201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2987: u = 99 + 2987*128 = 382435, B = 220282642, arrivals 234/142. -/
theorem cell6_arrivals :
    iter 234 220282642 = 1 ∧ iter 142 1982543777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220282642 ↔ P 1982543777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 233, value 2. -/
theorem cell6_meet : iter 233 220282642 = iter 233 1982543777 := by
  decide +kernel
/-- Cell 7 at j = 2987: u = 35 + 2987*256 = 764707, B = 440471314, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 440471314 = 1 ∧ iter 159 3964241825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440471314 ↔ P 3964241825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 223240394. -/
theorem cell7_meet : iter 20 440471314 = iter 20 3964241825 := by
  decide +kernel
/-- Cell 8 at j = 2987: u = 419 + 2987*512 = 1529763, B = 881143570, arrivals 144/95. -/
theorem cell8_arrivals :
    iter 144 881143570 = 1 ∧ iter 95 7930292129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881143570 ↔ P 7930292129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 881143570 ≠ iter k 7930292129 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2987: u = 675 + 2987*1024 = 3059363, B = 1762193170, arrivals 99/153. -/
theorem cell9_arrivals :
    iter 99 1762193170 = 1 ∧ iter 153 15859738529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1762193170 ↔ P 15859738529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1762193170 = iter 152 15859738529 := by
  decide +kernel
/-- Cell 10 at j = 2987: u = 163 + 2987*2048 = 6117539, B = 3523702546, arrivals 97/135. -/
theorem cell10_arrivals :
    iter 97 3523702546 = 1 ∧ iter 135 31713322913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3523702546 ↔ P 31713322913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3523702546 = iter 134 31713322913 := by
  decide +kernel
/-- Cell 11 at j = 2987: u = 1187 + 2987*4096 = 12235939, B = 7047900946, arrivals 277/101. -/
theorem cell11_arrivals :
    iter 277 7047900946 = 1 ∧ iter 101 63431108513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7047900946 ↔ P 63431108513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 276, value 2. -/
theorem cell11_meet : iter 276 7047900946 = iter 276 63431108513 := by
  decide +kernel
/-- Cell 12 at j = 2987: u = 7331 + 2987*8192 = 24476835, B = 14098657042, arrivals 148/175. -/
theorem cell12_arrivals :
    iter 148 14098657042 = 1 ∧ iter 175 126887913377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14098657042 ↔ P 126887913377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14098657042 ≠ iter k 126887913377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2987: u = 3235 + 2987*16384 = 48942243, B = 28190732050, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 28190732050 = 1 ∧ iter 165 253716588449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28190732050 ↔ P 253716588449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 641. -/
theorem cell13_meet : iter 130 28190732050 = iter 130 253716588449 := by
  decide +kernel
/-- Cell 14 at j = 2987: u = 11427 + 2987*32768 = 97889443, B = 56384319250, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 56384319250 = 1 ∧ iter 166 507458873249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56384319250 ↔ P 507458873249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 178806629. -/
theorem cell14_meet : iter 40 56384319250 = iter 40 507458873249 := by
  decide +kernel
/-- Cell 16 at j = 2987: u = 27811 + 2987*131072 = 391539875, B = 225526968082, arrivals 244/179. -/
theorem cell16_arrivals :
    iter 244 225526968082 = 1 ∧ iter 179 2029742712737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225526968082 ↔ P 2029742712737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 225526968082 ≠ iter k 2029742712737 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2987: u = 224419 + 2987*262144 = 783248547, B = 451151163154, arrivals 199/245. -/
theorem cell17_arrivals :
    iter 199 451151163154 = 1 ∧ iter 245 4060360468385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451151163154 ↔ P 4060360468385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 451151163154 = iter 244 4060360468385 := by
  decide +kernel
/-- Cell 18 at j = 2987: u = 93347 + 2987*524288 = 1566141603, B = 902097563410, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 902097563410 = 1 ∧ iter 143 8118878070689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902097563410 ↔ P 8118878070689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 119. -/
theorem cell18_meet : iter 120 902097563410 = iter 120 8118878070689 := by
  decide +kernel
/-- Cell 28 at j = 2987: u = 409824419 + 2987*452984832 = 1353475517603, B = 779601898139410, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 779601898139410 = 1 ∧ iter 159 7016417083254689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779601898139410 ↔ P 7016417083254689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 183132062741. -/
theorem cell28_meet : iter 39 779601898139410 = iter 39 7016417083254689 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2987: [0, 1, 2, 3, 5, 8, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3441106 ≠ iter k 30969953 ∧
    iter k 6882706 ≠ iter k 61944353 ∧
    iter k 13768210 ≠ iter k 123913889 ∧
    iter k 27534610 ≠ iter k 247811489 ∧
    iter k 110114578 ≠ iter k 991031201 ∧
    iter k 881143570 ≠ iter k 7930292129 ∧
    iter k 14098657042 ≠ iter k 126887913377 ∧
    iter k 225526968082 ≠ iter k 2029742712737 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2987
