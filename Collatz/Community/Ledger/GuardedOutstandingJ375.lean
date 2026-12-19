set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 375.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 375, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 375 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 375.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ375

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










/-- Cell 0 at j = 375: u = 0 + 375*2 = 750, B = 432082, arrivals 65/65. -/
theorem cell0_arrivals :
    iter 65 432082 = 1 ∧ iter 65 3888737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432082 ↔ P 3888737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 344. -/
theorem cell0_meet : iter 42 432082 = iter 42 3888737 := by
  decide +kernel
/-- Cell 1 at j = 375: u = 1 + 375*4 = 1501, B = 864658, arrivals 50/69. -/
theorem cell1_arrivals :
    iter 50 864658 = 1 ∧ iter 69 7781921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864658 ↔ P 7781921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 864658 ≠ iter k 7781921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 375: u = 7 + 375*8 = 3007, B = 1732114, arrivals 70/124. -/
theorem cell2_arrivals :
    iter 70 1732114 = 1 ∧ iter 124 15589025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1732114 ↔ P 15589025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 1732114 = iter 123 15589025 := by
  decide +kernel
/-- Cell 3 at j = 375: u = 11 + 375*16 = 6011, B = 3462418, arrivals 136/106. -/
theorem cell3_arrivals :
    iter 136 3462418 = 1 ∧ iter 106 31161761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3462418 ↔ P 31161761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 3462418 = iter 135 31161761 := by
  decide +kernel
/-- Cell 4 at j = 375: u = 19 + 375*32 = 12019, B = 6923026, arrivals 126/137. -/
theorem cell4_arrivals :
    iter 126 6923026 = 1 ∧ iter 137 62307233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6923026 ↔ P 62307233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6923026 ≠ iter k 62307233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 375: u = 3 + 375*64 = 24003, B = 13825810, arrivals 146/127. -/
theorem cell5_arrivals :
    iter 146 13825810 = 1 ∧ iter 127 124432289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13825810 ↔ P 124432289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13825810 ≠ iter k 124432289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 375: u = 99 + 375*128 = 48099, B = 27705106, arrivals 120/74. -/
theorem cell6_arrivals :
    iter 120 27705106 = 1 ∧ iter 74 249345953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27705106 ↔ P 249345953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 27705106 = iter 119 249345953 := by
  decide +kernel
/-- Cell 7 at j = 375: u = 35 + 375*256 = 96035, B = 55316242, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 55316242 = 1 ∧ iter 124 497846177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55316242 ↔ P 497846177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 2628326. -/
theorem cell7_meet : iter 25 55316242 = iter 25 497846177 := by
  decide +kernel
/-- Cell 8 at j = 375: u = 419 + 375*512 = 192419, B = 110833426, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 110833426 = 1 ∧ iter 92 997500833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110833426 ↔ P 997500833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 2340533. -/
theorem cell8_meet : iter 23 110833426 = iter 23 997500833 := by
  decide +kernel
/-- Cell 9 at j = 375: u = 675 + 375*1024 = 384675, B = 221572882, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 221572882 = 1 ∧ iter 112 1994155937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221572882 ↔ P 1994155937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 5263967. -/
theorem cell9_meet : iter 26 221572882 = iter 26 1994155937 := by
  decide +kernel
/-- Cell 10 at j = 375: u = 163 + 375*2048 = 768163, B = 442461970, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 442461970 = 1 ∧ iter 170 3982157729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442461970 ↔ P 3982157729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 4209428. -/
theorem cell10_meet : iter 40 442461970 = iter 40 3982157729 := by
  decide +kernel
/-- Cell 11 at j = 375: u = 1187 + 375*4096 = 1537187, B = 885419794, arrivals 144/236. -/
theorem cell11_arrivals :
    iter 144 885419794 = 1 ∧ iter 236 7968778145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885419794 ↔ P 7968778145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 885419794 = iter 235 7968778145 := by
  decide +kernel
/-- Cell 12 at j = 375: u = 7331 + 375*8192 = 3079331, B = 1773694738, arrivals 145/80. -/
theorem cell12_arrivals :
    iter 145 1773694738 = 1 ∧ iter 80 15963252641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1773694738 ↔ P 15963252641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1773694738 ≠ iter k 15963252641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 375: u = 3235 + 375*16384 = 6147235, B = 3540807442, arrivals 200/162. -/
theorem cell13_arrivals :
    iter 200 3540807442 = 1 ∧ iter 162 31867266977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3540807442 ↔ P 31867266977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 3540807442 = iter 199 31867266977 := by
  decide +kernel
/-- Cell 14 at j = 375: u = 11427 + 375*32768 = 12299427, B = 7084470034, arrivals 174/131. -/
theorem cell14_arrivals :
    iter 174 7084470034 = 1 ∧ iter 131 63760230305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7084470034 ↔ P 63760230305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7084470034 ≠ iter k 63760230305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 375: u = 27811 + 375*131072 = 49179811, B = 28327571218, arrivals 176/271. -/
theorem cell16_arrivals :
    iter 176 28327571218 = 1 ∧ iter 271 254948140961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28327571218 ↔ P 254948140961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 28327571218 ≠ iter k 254948140961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 375: u = 224419 + 375*262144 = 98528419, B = 56752369426, arrivals 150/223. -/
theorem cell17_arrivals :
    iter 150 56752369426 = 1 ∧ iter 223 510771324833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56752369426 ↔ P 510771324833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 56752369426 ≠ iter k 510771324833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 375: u = 93347 + 375*524288 = 196701347, B = 113299975954, arrivals 197/178. -/
theorem cell18_arrivals :
    iter 197 113299975954 = 1 ∧ iter 178 1019699783585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113299975954 ↔ P 1019699783585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 113299975954 ≠ iter k 1019699783585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 375: u = 409824419 + 375*452984832 = 170279136419, B = 98080782577426, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 98080782577426 = 1 ∧ iter 229 882727043196833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98080782577426 ↔ P 882727043196833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 94, value 541829. -/
theorem cell28_meet : iter 94 98080782577426 = iter 94 882727043196833 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 375: [1, 4, 5, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 864658 ≠ iter k 7781921 ∧
    iter k 6923026 ≠ iter k 62307233 ∧
    iter k 13825810 ≠ iter k 124432289 ∧
    iter k 1773694738 ≠ iter k 15963252641 ∧
    iter k 7084470034 ≠ iter k 63760230305 ∧
    iter k 28327571218 ≠ iter k 254948140961 ∧
    iter k 56752369426 ≠ iter k 510771324833 ∧
    iter k 113299975954 ≠ iter k 1019699783585 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ375
