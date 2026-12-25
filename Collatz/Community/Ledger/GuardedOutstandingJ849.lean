set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 849.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 849, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 849 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 849.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ849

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










/-- Cell 0 at j = 849: u = 0 + 849*2 = 1698, B = 978130, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 978130 = 1 ∧ iter 85 8803169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978130 ↔ P 8803169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 3980. -/
theorem cell0_meet : iter 65 978130 = iter 65 8803169 := by
  decide +kernel
/-- Cell 1 at j = 849: u = 1 + 849*4 = 3397, B = 1956754, arrivals 102/102. -/
theorem cell1_arrivals :
    iter 102 1956754 = 1 ∧ iter 102 17610785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1956754 ↔ P 17610785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 38. -/
theorem cell1_meet : iter 87 1956754 = iter 87 17610785 := by
  decide +kernel
/-- Cell 2 at j = 849: u = 7 + 849*8 = 6799, B = 3916306, arrivals 141/122. -/
theorem cell2_arrivals :
    iter 141 3916306 = 1 ∧ iter 122 35246753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3916306 ↔ P 35246753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3916306 ≠ iter k 35246753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 849: u = 11 + 849*16 = 13595, B = 7830802, arrivals 134/104. -/
theorem cell3_arrivals :
    iter 134 7830802 = 1 ∧ iter 104 70477217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7830802 ↔ P 70477217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 7830802 = iter 133 70477217 := by
  decide +kernel
/-- Cell 4 at j = 849: u = 19 + 849*32 = 27187, B = 15659794, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 15659794 = 1 ∧ iter 132 140938145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15659794 ↔ P 140938145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 17921. -/
theorem cell4_meet : iter 70 15659794 = iter 70 140938145 := by
  decide +kernel
/-- Cell 5 at j = 849: u = 3 + 849*64 = 54339, B = 31299346, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 31299346 = 1 ∧ iter 106 281694113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31299346 ↔ P 281694113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 91, value 38. -/
theorem cell5_meet : iter 91 31299346 = iter 91 281694113 := by
  decide +kernel
/-- Cell 6 at j = 849: u = 99 + 849*128 = 108771, B = 62652178, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 62652178 = 1 ∧ iter 107 563869601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62652178 ↔ P 563869601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 7938371. -/
theorem cell6_meet : iter 22 62652178 = iter 22 563869601 := by
  decide +kernel
/-- Cell 7 at j = 849: u = 35 + 849*256 = 217379, B = 125210386, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 125210386 = 1 ∧ iter 119 1126893473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125210386 ↔ P 1126893473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 18802766. -/
theorem cell7_meet : iter 17 125210386 = iter 17 1126893473 := by
  decide +kernel
/-- Cell 8 at j = 849: u = 419 + 849*512 = 435107, B = 250621714, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 250621714 = 1 ∧ iter 120 2255595425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250621714 ↔ P 2255595425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 4421. -/
theorem cell8_meet : iter 57 250621714 = iter 57 2255595425 := by
  decide +kernel
/-- Cell 9 at j = 849: u = 675 + 849*1024 = 870051, B = 501149458, arrivals 148/121. -/
theorem cell9_arrivals :
    iter 148 501149458 = 1 ∧ iter 121 4510345121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501149458 ↔ P 4510345121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 501149458 ≠ iter k 4510345121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 849: u = 163 + 849*2048 = 1738915, B = 1001615122, arrivals 214/130. -/
theorem cell10_arrivals :
    iter 214 1001615122 = 1 ∧ iter 130 9014536097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001615122 ↔ P 9014536097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 1001615122 = iter 213 9014536097 := by
  decide +kernel
/-- Cell 11 at j = 849: u = 1187 + 849*4096 = 3478691, B = 2003726098, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 2003726098 = 1 ∧ iter 112 18033534881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2003726098 ↔ P 18033534881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 2261837. -/
theorem cell11_meet : iter 51 2003726098 = iter 51 18033534881 := by
  decide +kernel
/-- Cell 12 at j = 849: u = 7331 + 849*8192 = 6962339, B = 4010307346, arrivals 140/143. -/
theorem cell12_arrivals :
    iter 140 4010307346 = 1 ∧ iter 143 36092766113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4010307346 ↔ P 36092766113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4010307346 ≠ iter k 36092766113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 849: u = 3235 + 849*16384 = 13913251, B = 8014032658, arrivals 114/160. -/
theorem cell13_arrivals :
    iter 114 8014032658 = 1 ∧ iter 160 72126293921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8014032658 ↔ P 72126293921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 8014032658 = iter 159 72126293921 := by
  decide +kernel
/-- Cell 14 at j = 849: u = 11427 + 849*32768 = 27831459, B = 16030920466, arrivals 161/145. -/
theorem cell14_arrivals :
    iter 161 16030920466 = 1 ∧ iter 145 144278284193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16030920466 ↔ P 144278284193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 16030920466 = iter 160 144278284193 := by
  decide +kernel
/-- Cell 16 at j = 849: u = 27811 + 849*131072 = 111307939, B = 64113372946, arrivals 220/220. -/
theorem cell16_arrivals :
    iter 220 64113372946 = 1 ∧ iter 220 577020356513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64113372946 ↔ P 577020356513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 20. -/
theorem cell16_meet : iter 214 64113372946 = iter 214 577020356513 := by
  decide +kernel
/-- Cell 17 at j = 849: u = 224419 + 849*262144 = 222784675, B = 128323972882, arrivals 129/145. -/
theorem cell17_arrivals :
    iter 129 128323972882 = 1 ∧ iter 145 1154915755937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128323972882 ↔ P 1154915755937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 128323972882 = iter 144 1154915755937 := by
  decide +kernel
/-- Cell 18 at j = 849: u = 93347 + 849*524288 = 445213859, B = 256443182866, arrivals 260/222. -/
theorem cell18_arrivals :
    iter 260 256443182866 = 1 ∧ iter 222 2307988645793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256443182866 ↔ P 2307988645793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 259, value 2. -/
theorem cell18_meet : iter 259 256443182866 = iter 259 2307988645793 := by
  decide +kernel
/-- Cell 28 at j = 849: u = 409824419 + 849*452984832 = 384993946787, B = 221756513349394, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 221756513349394 = 1 ∧ iter 273 1995808620144545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221756513349394 ↔ P 1995808620144545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 52981391. -/
theorem cell28_meet : iter 106 221756513349394 = iter 106 1995808620144545 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 849: [2, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3916306 ≠ iter k 35246753 ∧
    iter k 501149458 ≠ iter k 4510345121 ∧
    iter k 4010307346 ≠ iter k 36092766113 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ849
