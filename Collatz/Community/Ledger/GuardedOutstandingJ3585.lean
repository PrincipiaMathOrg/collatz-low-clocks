set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3585.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3585, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3585 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3585.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3585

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










/-- Cell 0 at j = 3585: u = 0 + 3585*2 = 7170, B = 4130002, arrivals 122/168. -/
theorem cell0_arrivals :
    iter 122 4130002 = 1 ∧ iter 168 37170017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4130002 ↔ P 37170017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4130002 = iter 167 37170017 := by
  decide +kernel
/-- Cell 1 at j = 3585: u = 1 + 3585*4 = 14341, B = 8260498, arrivals 74/93. -/
theorem cell1_arrivals :
    iter 74 8260498 = 1 ∧ iter 93 74344481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8260498 ↔ P 74344481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8260498 ≠ iter k 74344481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3585: u = 7 + 3585*8 = 28687, B = 16523794, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 16523794 = 1 ∧ iter 113 148714145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16523794 ↔ P 148714145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 533. -/
theorem cell2_meet : iter 91 16523794 = iter 91 148714145 := by
  decide +kernel
/-- Cell 3 at j = 3585: u = 11 + 3585*16 = 57371, B = 33045778, arrivals 114/95. -/
theorem cell3_arrivals :
    iter 114 33045778 = 1 ∧ iter 95 297412001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33045778 ↔ P 297412001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33045778 ≠ iter k 297412001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3585: u = 19 + 3585*32 = 114739, B = 66089746, arrivals 115/153. -/
theorem cell4_arrivals :
    iter 115 66089746 = 1 ∧ iter 153 594807713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66089746 ↔ P 594807713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 66089746 = iter 152 594807713 := by
  decide +kernel
/-- Cell 5 at j = 3585: u = 3 + 3585*64 = 229443, B = 132159250, arrivals 116/200. -/
theorem cell5_arrivals :
    iter 116 132159250 = 1 ∧ iter 200 1189433249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132159250 ↔ P 1189433249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 132159250 = iter 199 1189433249 := by
  decide +kernel
/-- Cell 6 at j = 3585: u = 99 + 3585*128 = 458979, B = 264371986, arrivals 136/117. -/
theorem cell6_arrivals :
    iter 136 264371986 = 1 ∧ iter 117 2379347873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264371986 ↔ P 2379347873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 264371986 ≠ iter k 2379347873 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3585: u = 35 + 3585*256 = 917795, B = 528650002, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 528650002 = 1 ∧ iter 83 4757850017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528650002 ↔ P 4757850017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 79387040. -/
theorem cell7_meet : iter 17 528650002 = iter 17 4757850017 := by
  decide +kernel
/-- Cell 8 at j = 3585: u = 419 + 3585*512 = 1835939, B = 1057500946, arrivals 119/157. -/
theorem cell8_arrivals :
    iter 119 1057500946 = 1 ∧ iter 157 9517508513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057500946 ↔ P 9517508513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1057500946 = iter 156 9517508513 := by
  decide +kernel
/-- Cell 9 at j = 3585: u = 675 + 3585*1024 = 3671715, B = 2114907922, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2114907922 = 1 ∧ iter 120 19034171297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2114907922 ↔ P 19034171297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 200977706. -/
theorem cell9_meet : iter 24 2114907922 = iter 24 19034171297 := by
  decide +kernel
/-- Cell 10 at j = 3585: u = 163 + 3585*2048 = 7342243, B = 4229132050, arrivals 132/102. -/
theorem cell10_arrivals :
    iter 132 4229132050 = 1 ∧ iter 102 38062188449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4229132050 ↔ P 38062188449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4229132050 = iter 131 38062188449 := by
  decide +kernel
/-- Cell 11 at j = 3585: u = 1187 + 3585*4096 = 14685347, B = 8458759954, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 8458759954 = 1 ∧ iter 103 76128839585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8458759954 ↔ P 76128839585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 2014112. -/
theorem cell11_meet : iter 58 8458759954 = iter 58 76128839585 := by
  decide +kernel
/-- Cell 12 at j = 3585: u = 7331 + 3585*8192 = 29375651, B = 16920375058, arrivals 123/199. -/
theorem cell12_arrivals :
    iter 123 16920375058 = 1 ∧ iter 199 152283375521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16920375058 ↔ P 152283375521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16920375058 = iter 198 152283375521 := by
  decide +kernel
/-- Cell 13 at j = 3585: u = 3235 + 3585*16384 = 58739875, B = 33834168082, arrivals 135/162. -/
theorem cell13_arrivals :
    iter 135 33834168082 = 1 ∧ iter 162 304507512737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33834168082 ↔ P 304507512737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33834168082 ≠ iter k 304507512737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3585: u = 11427 + 3585*32768 = 117484707, B = 67671191314, arrivals 125/163. -/
theorem cell14_arrivals :
    iter 125 67671191314 = 1 ∧ iter 163 609040721825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67671191314 ↔ P 609040721825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 67671191314 = iter 162 609040721825 := by
  decide +kernel
/-- Cell 16 at j = 3585: u = 27811 + 3585*131072 = 469920931, B = 270674456338, arrivals 165/154. -/
theorem cell16_arrivals :
    iter 165 270674456338 = 1 ∧ iter 154 2436070107041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270674456338 ↔ P 2436070107041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 270674456338 ≠ iter k 2436070107041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3585: u = 224419 + 3585*262144 = 940010659, B = 541446139666, arrivals 131/193. -/
theorem cell17_arrivals :
    iter 131 541446139666 = 1 ∧ iter 193 4873015256993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541446139666 ↔ P 4873015256993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 541446139666 = iter 192 4873015256993 := by
  decide +kernel
/-- Cell 18 at j = 3585: u = 93347 + 3585*524288 = 1879665827, B = 1082687516434, arrivals 140/167. -/
theorem cell18_arrivals :
    iter 140 1082687516434 = 1 ∧ iter 167 9744187647905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082687516434 ↔ P 9744187647905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1082687516434 ≠ iter k 9744187647905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3585: u = 409824419 + 3585*452984832 = 1624360447139, B = 935631617552146, arrivals 321/321. -/
theorem cell28_arrivals :
    iter 321 935631617552146 = 1 ∧ iter 321 8420684557969313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935631617552146 ↔ P 8420684557969313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 46360721189. -/
theorem cell28_meet : iter 46 935631617552146 = iter 46 8420684557969313 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3585: [1, 3, 6, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8260498 ≠ iter k 74344481 ∧
    iter k 33045778 ≠ iter k 297412001 ∧
    iter k 264371986 ≠ iter k 2379347873 ∧
    iter k 33834168082 ≠ iter k 304507512737 ∧
    iter k 270674456338 ≠ iter k 2436070107041 ∧
    iter k 1082687516434 ≠ iter k 9744187647905 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3585
