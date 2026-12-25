set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2717.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2717, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2717 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2717.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2717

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










/-- Cell 0 at j = 2717: u = 0 + 2717*2 = 5434, B = 3130066, arrivals 109/136. -/
theorem cell0_arrivals :
    iter 109 3130066 = 1 ∧ iter 136 28170593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3130066 ↔ P 28170593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3130066 ≠ iter k 28170593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2717: u = 1 + 2717*4 = 10869, B = 6260626, arrivals 156/137. -/
theorem cell1_arrivals :
    iter 156 6260626 = 1 ∧ iter 137 56345633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6260626 ↔ P 56345633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6260626 ≠ iter k 56345633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2717: u = 7 + 2717*8 = 21743, B = 12524050, arrivals 122/122. -/
theorem cell2_arrivals :
    iter 122 12524050 = 1 ∧ iter 122 112716449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12524050 ↔ P 112716449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 52, value 190856. -/
theorem cell2_meet : iter 52 12524050 = iter 52 112716449 := by
  decide +kernel
/-- Cell 3 at j = 2717: u = 11 + 2717*16 = 43483, B = 25046290, arrivals 150/77. -/
theorem cell3_arrivals :
    iter 150 25046290 = 1 ∧ iter 77 225416609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25046290 ↔ P 225416609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25046290 ≠ iter k 225416609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2717: u = 19 + 2717*32 = 86963, B = 50090770, arrivals 113/178. -/
theorem cell4_arrivals :
    iter 113 50090770 = 1 ∧ iter 178 450816929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50090770 ↔ P 450816929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50090770 ≠ iter k 450816929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2717: u = 3 + 2717*64 = 173891, B = 100161298, arrivals 217/95. -/
theorem cell5_arrivals :
    iter 217 100161298 = 1 ∧ iter 95 901451681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100161298 ↔ P 901451681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 216, value 2. -/
theorem cell5_meet : iter 216 100161298 = iter 216 901451681 := by
  decide +kernel
/-- Cell 6 at j = 2717: u = 99 + 2717*128 = 347875, B = 200376082, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 200376082 = 1 ∧ iter 180 1803384737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200376082 ↔ P 1803384737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 2144594. -/
theorem cell6_meet : iter 43 200376082 = iter 43 1803384737 := by
  decide +kernel
/-- Cell 7 at j = 2717: u = 35 + 2717*256 = 695587, B = 400658194, arrivals 135/97. -/
theorem cell7_arrivals :
    iter 135 400658194 = 1 ∧ iter 97 3605923745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400658194 ↔ P 3605923745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 400658194 = iter 134 3605923745 := by
  decide +kernel
/-- Cell 8 at j = 2717: u = 419 + 2717*512 = 1391523, B = 801517330, arrivals 144/98. -/
theorem cell8_arrivals :
    iter 144 801517330 = 1 ∧ iter 98 7213655969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801517330 ↔ P 7213655969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 801517330 = iter 143 7213655969 := by
  decide +kernel
/-- Cell 9 at j = 2717: u = 675 + 2717*1024 = 2782883, B = 1602940690, arrivals 156/145. -/
theorem cell9_arrivals :
    iter 156 1602940690 = 1 ∧ iter 145 14426466209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1602940690 ↔ P 14426466209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1602940690 ≠ iter k 14426466209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2717: u = 163 + 2717*2048 = 5564579, B = 3205197586, arrivals 81/119. -/
theorem cell10_arrivals :
    iter 81 3205197586 = 1 ∧ iter 119 28846778273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3205197586 ↔ P 28846778273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 3205197586 = iter 118 28846778273 := by
  decide +kernel
/-- Cell 11 at j = 2717: u = 1187 + 2717*4096 = 11130019, B = 6410891026, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 6410891026 = 1 ∧ iter 101 57698019233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6410891026 ↔ P 57698019233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 14473424. -/
theorem cell11_meet : iter 50 6410891026 = iter 50 57698019233 := by
  decide +kernel
/-- Cell 12 at j = 2717: u = 7331 + 2717*8192 = 22264995, B = 12824637202, arrivals 132/186. -/
theorem cell12_arrivals :
    iter 132 12824637202 = 1 ∧ iter 186 115421734817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12824637202 ↔ P 115421734817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12824637202 = iter 185 115421734817 := by
  decide +kernel
/-- Cell 13 at j = 2717: u = 3235 + 2717*16384 = 44518563, B = 25642692370, arrivals 130/103. -/
theorem cell13_arrivals :
    iter 130 25642692370 = 1 ∧ iter 103 230784231329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25642692370 ↔ P 230784231329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25642692370 ≠ iter k 230784231329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2717: u = 11427 + 2717*32768 = 89042083, B = 51288239890, arrivals 150/226. -/
theorem cell14_arrivals :
    iter 150 51288239890 = 1 ∧ iter 226 461594159009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51288239890 ↔ P 461594159009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 51288239890 = iter 225 461594159009 := by
  decide +kernel
/-- Cell 16 at j = 2717: u = 27811 + 2717*131072 = 356150435, B = 205142650642, arrivals 171/152. -/
theorem cell16_arrivals :
    iter 171 205142650642 = 1 ∧ iter 152 1846283855777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205142650642 ↔ P 1846283855777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 205142650642 ≠ iter k 1846283855777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2717: u = 224419 + 2717*262144 = 712469667, B = 410382528274, arrivals 153/191. -/
theorem cell17_arrivals :
    iter 153 410382528274 = 1 ∧ iter 191 3693442754465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410382528274 ↔ P 3693442754465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 410382528274 = iter 190 3693442754465 := by
  decide +kernel
/-- Cell 18 at j = 2717: u = 93347 + 2717*524288 = 1424583843, B = 820560293650, arrivals 146/222. -/
theorem cell18_arrivals :
    iter 146 820560293650 = 1 ∧ iter 222 7385042642849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820560293650 ↔ P 7385042642849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 820560293650 = iter 221 7385042642849 := by
  decide +kernel
/-- Cell 28 at j = 2717: u = 409824419 + 2717*452984832 = 1231169612963, B = 709153697066770, arrivals 281/281. -/
theorem cell28_arrivals :
    iter 281 709153697066770 = 1 ∧ iter 281 6382383273600929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709153697066770 ↔ P 6382383273600929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 8132584214. -/
theorem cell28_meet : iter 102 709153697066770 = iter 102 6382383273600929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2717: [0, 1, 3, 4, 9, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3130066 ≠ iter k 28170593 ∧
    iter k 6260626 ≠ iter k 56345633 ∧
    iter k 25046290 ≠ iter k 225416609 ∧
    iter k 50090770 ≠ iter k 450816929 ∧
    iter k 1602940690 ≠ iter k 14426466209 ∧
    iter k 25642692370 ≠ iter k 230784231329 ∧
    iter k 205142650642 ≠ iter k 1846283855777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2717
