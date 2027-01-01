set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 895.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 895, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 895 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 895.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ895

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










/-- Cell 0 at j = 895: u = 0 + 895*2 = 1790, B = 1031122, arrivals 101/120. -/
theorem cell0_arrivals :
    iter 101 1031122 = 1 ∧ iter 120 9280097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031122 ↔ P 9280097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1031122 ≠ iter k 9280097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 895: u = 1 + 895*4 = 3581, B = 2062738, arrivals 137/121. -/
theorem cell1_arrivals :
    iter 137 2062738 = 1 ∧ iter 121 18564641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2062738 ↔ P 18564641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 2062738 = iter 136 18564641 := by
  decide +kernel
/-- Cell 2 at j = 895: u = 7 + 895*8 = 7167, B = 4128274, arrivals 92/111. -/
theorem cell2_arrivals :
    iter 92 4128274 = 1 ∧ iter 111 37154465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4128274 ↔ P 37154465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4128274 ≠ iter k 37154465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 895: u = 11 + 895*16 = 14331, B = 8254738, arrivals 131/112. -/
theorem cell3_arrivals :
    iter 131 8254738 = 1 ∧ iter 112 74292641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8254738 ↔ P 74292641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8254738 ≠ iter k 74292641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 895: u = 19 + 895*32 = 28659, B = 16507666, arrivals 113/75. -/
theorem cell4_arrivals :
    iter 113 16507666 = 1 ∧ iter 75 148568993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16507666 ↔ P 148568993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 16507666 = iter 112 148568993 := by
  decide +kernel
/-- Cell 5 at j = 895: u = 3 + 895*64 = 57283, B = 32995090, arrivals 141/152. -/
theorem cell5_arrivals :
    iter 141 32995090 = 1 ∧ iter 152 296955809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32995090 ↔ P 296955809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32995090 ≠ iter k 296955809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 895: u = 99 + 895*128 = 114659, B = 66043666, arrivals 161/115. -/
theorem cell6_arrivals :
    iter 161 66043666 = 1 ∧ iter 115 594392993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66043666 ↔ P 594392993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 66043666 = iter 160 594392993 := by
  decide +kernel
/-- Cell 7 at j = 895: u = 35 + 895*256 = 229155, B = 131993362, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 131993362 = 1 ∧ iter 146 1187940257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131993362 ↔ P 1187940257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 29732042. -/
theorem cell7_meet : iter 18 131993362 = iter 18 1187940257 := by
  decide +kernel
/-- Cell 8 at j = 895: u = 419 + 895*512 = 458659, B = 264187666, arrivals 220/117. -/
theorem cell8_arrivals :
    iter 220 264187666 = 1 ∧ iter 117 2377688993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264187666 ↔ P 2377688993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 264187666 ≠ iter k 2377688993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 895: u = 675 + 895*1024 = 917155, B = 528281362, arrivals 118/137. -/
theorem cell9_arrivals :
    iter 118 528281362 = 1 ∧ iter 137 4754532257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528281362 ↔ P 4754532257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 528281362 ≠ iter k 4754532257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 895: u = 163 + 895*2048 = 1833123, B = 1055878930, arrivals 165/119. -/
theorem cell10_arrivals :
    iter 165 1055878930 = 1 ∧ iter 119 9502910369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055878930 ↔ P 9502910369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 1055878930 = iter 164 9502910369 := by
  decide +kernel
/-- Cell 11 at j = 895: u = 1187 + 895*4096 = 3667107, B = 2112253714, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 2112253714 = 1 ∧ iter 147 19010283425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2112253714 ↔ P 19010283425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 1010. -/
theorem cell11_meet : iter 105 2112253714 = iter 105 19010283425 := by
  decide +kernel
/-- Cell 12 at j = 895: u = 7331 + 895*8192 = 7339171, B = 4227362578, arrivals 121/224. -/
theorem cell12_arrivals :
    iter 121 4227362578 = 1 ∧ iter 224 38046263201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4227362578 ↔ P 38046263201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4227362578 ≠ iter k 38046263201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 895: u = 3235 + 895*16384 = 14666915, B = 8448143122, arrivals 206/122. -/
theorem cell13_arrivals :
    iter 206 8448143122 = 1 ∧ iter 122 76033288097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8448143122 ↔ P 76033288097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 8448143122 = iter 205 76033288097 := by
  decide +kernel
/-- Cell 14 at j = 895: u = 11427 + 895*32768 = 29338787, B = 16899141394, arrivals 150/172. -/
theorem cell14_arrivals :
    iter 150 16899141394 = 1 ∧ iter 172 152092272545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16899141394 ↔ P 152092272545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 16899141394 = iter 171 152092272545 := by
  decide +kernel
/-- Cell 16 at j = 895: u = 27811 + 895*131072 = 117337251, B = 67586256658, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 67586256658 = 1 ∧ iter 125 608276309921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67586256658 ↔ P 608276309921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 2384138. -/
theorem cell16_meet : iter 56 67586256658 = iter 56 608276309921 := by
  decide +kernel
/-- Cell 17 at j = 895: u = 224419 + 895*262144 = 234843299, B = 135269740306, arrivals 126/126. -/
theorem cell17_arrivals :
    iter 126 135269740306 = 1 ∧ iter 126 1217427662753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135269740306 ↔ P 1217427662753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 7540472. -/
theorem cell17_meet : iter 49 135269740306 = iter 49 1217427662753 := by
  decide +kernel
/-- Cell 18 at j = 895: u = 93347 + 895*524288 = 469331107, B = 270334717714, arrivals 211/127. -/
theorem cell18_arrivals :
    iter 211 270334717714 = 1 ∧ iter 127 2433012459425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270334717714 ↔ P 2433012459425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 270334717714 = iter 210 2433012459425 := by
  decide +kernel
/-- Cell 28 at j = 895: u = 409824419 + 895*452984832 = 405831249059, B = 233758799458066, arrivals 132/216. -/
theorem cell28_arrivals :
    iter 132 233758799458066 = 1 ∧ iter 216 2103829195122593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233758799458066 ↔ P 2103829195122593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 233758799458066 = iter 215 2103829195122593 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 895: [0, 2, 3, 5, 8, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1031122 ≠ iter k 9280097 ∧
    iter k 4128274 ≠ iter k 37154465 ∧
    iter k 8254738 ≠ iter k 74292641 ∧
    iter k 32995090 ≠ iter k 296955809 ∧
    iter k 264187666 ≠ iter k 2377688993 ∧
    iter k 528281362 ≠ iter k 4754532257 ∧
    iter k 4227362578 ≠ iter k 38046263201 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ895
