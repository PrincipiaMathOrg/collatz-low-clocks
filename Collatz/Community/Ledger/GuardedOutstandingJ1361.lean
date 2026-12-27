set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1361.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1361, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1361 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1361.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1361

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










/-- Cell 0 at j = 1361: u = 0 + 1361*2 = 2722, B = 1567954, arrivals 135/119. -/
theorem cell0_arrivals :
    iter 135 1567954 = 1 ∧ iter 119 14111585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1567954 ↔ P 14111585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1567954 = iter 134 14111585 := by
  decide +kernel
/-- Cell 1 at j = 1361: u = 1 + 1361*4 = 5445, B = 3136402, arrivals 117/136. -/
theorem cell1_arrivals :
    iter 117 3136402 = 1 ∧ iter 136 28227617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3136402 ↔ P 28227617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3136402 ≠ iter k 28227617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1361: u = 7 + 1361*8 = 10895, B = 6275602, arrivals 202/91. -/
theorem cell2_arrivals :
    iter 202 6275602 = 1 ∧ iter 91 56480417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6275602 ↔ P 56480417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6275602 ≠ iter k 56480417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1361: u = 11 + 1361*16 = 21787, B = 12549394, arrivals 195/176. -/
theorem cell3_arrivals :
    iter 195 12549394 = 1 ∧ iter 176 112944545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12549394 ↔ P 112944545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12549394 ≠ iter k 112944545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1361: u = 19 + 1361*32 = 43571, B = 25096978, arrivals 123/93. -/
theorem cell4_arrivals :
    iter 123 25096978 = 1 ∧ iter 93 225872801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25096978 ↔ P 225872801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 25096978 = iter 122 225872801 := by
  decide +kernel
/-- Cell 5 at j = 1361: u = 3 + 1361*64 = 87107, B = 50173714, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 50173714 = 1 ∧ iter 94 451563425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50173714 ↔ P 451563425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 443. -/
theorem cell5_meet : iter 58 50173714 = iter 58 451563425 := by
  decide +kernel
/-- Cell 6 at j = 1361: u = 99 + 1361*128 = 174307, B = 100400914, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 100400914 = 1 ∧ iter 95 903608225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100400914 ↔ P 903608225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 12721340. -/
theorem cell6_meet : iter 22 100400914 = iter 22 903608225 := by
  decide +kernel
/-- Cell 7 at j = 1361: u = 35 + 1361*256 = 348451, B = 200707858, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 200707858 = 1 ∧ iter 123 1806370721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200707858 ↔ P 1806370721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 30140174. -/
theorem cell7_meet : iter 17 200707858 = iter 17 1806370721 := by
  decide +kernel
/-- Cell 8 at j = 1361: u = 419 + 1361*512 = 697251, B = 401616658, arrivals 200/97. -/
theorem cell8_arrivals :
    iter 200 401616658 = 1 ∧ iter 97 3614549921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401616658 ↔ P 3614549921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 401616658 ≠ iter k 3614549921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1361: u = 675 + 1361*1024 = 1394339, B = 803139346, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 803139346 = 1 ∧ iter 201 7228254113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803139346 ↔ P 7228254113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 47810. -/
theorem cell9_meet : iter 60 803139346 = iter 60 7228254113 := by
  decide +kernel
/-- Cell 10 at j = 1361: u = 163 + 1361*2048 = 2787491, B = 1605594898, arrivals 126/129. -/
theorem cell10_arrivals :
    iter 126 1605594898 = 1 ∧ iter 129 14450354081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1605594898 ↔ P 14450354081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1605594898 ≠ iter k 14450354081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1361: u = 1187 + 1361*4096 = 5575843, B = 3211685650, arrivals 287/287. -/
theorem cell11_arrivals :
    iter 287 3211685650 = 1 ∧ iter 287 28905170849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3211685650 ↔ P 28905170849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 3222578. -/
theorem cell11_meet : iter 48 3211685650 = iter 48 28905170849 := by
  decide +kernel
/-- Cell 12 at j = 1361: u = 7331 + 1361*8192 = 11156643, B = 6426226450, arrivals 101/177. -/
theorem cell12_arrivals :
    iter 101 6426226450 = 1 ∧ iter 177 57836038049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6426226450 ↔ P 57836038049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6426226450 = iter 176 57836038049 := by
  decide +kernel
/-- Cell 13 at j = 1361: u = 3235 + 1361*16384 = 22301859, B = 12845870866, arrivals 102/300. -/
theorem cell13_arrivals :
    iter 102 12845870866 = 1 ∧ iter 300 115612837793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12845870866 ↔ P 115612837793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 299, value 2. -/
theorem cell13_meet : iter 299 12845870866 = iter 299 115612837793 := by
  decide +kernel
/-- Cell 14 at j = 1361: u = 11427 + 1361*32768 = 44608675, B = 25694596882, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 25694596882 = 1 ∧ iter 152 231251371937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25694596882 ↔ P 231251371937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 131, value 7877. -/
theorem cell14_meet : iter 131 25694596882 = iter 131 231251371937 := by
  decide +kernel
/-- Cell 16 at j = 1361: u = 27811 + 1361*131072 = 178416803, B = 102768078610, arrivals 208/151. -/
theorem cell16_arrivals :
    iter 208 102768078610 = 1 ∧ iter 151 924912707489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102768078610 ↔ P 924912707489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 102768078610 ≠ iter k 924912707489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1361: u = 224419 + 1361*262144 = 357002403, B = 205633384210, arrivals 133/133. -/
theorem cell17_arrivals :
    iter 133 205633384210 = 1 ∧ iter 133 1850700457889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205633384210 ↔ P 1850700457889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 5094587. -/
theorem cell17_meet : iter 47 205633384210 = iter 47 1850700457889 := by
  decide +kernel
/-- Cell 18 at j = 1361: u = 93347 + 1361*524288 = 713649315, B = 411062005522, arrivals 267/107. -/
theorem cell18_arrivals :
    iter 267 411062005522 = 1 ∧ iter 107 3699558049697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411062005522 ↔ P 3699558049697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 411062005522 = iter 266 3699558049697 := by
  decide +kernel
/-- Cell 28 at j = 1361: u = 409824419 + 1361*452984832 = 616922180771, B = 355347176124178, arrivals 280/196. -/
theorem cell28_arrivals :
    iter 280 355347176124178 = 1 ∧ iter 196 3198124585117601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355347176124178 ↔ P 3198124585117601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 355347176124178 = iter 279 3198124585117601 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1361: [1, 2, 3, 8, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3136402 ≠ iter k 28227617 ∧
    iter k 6275602 ≠ iter k 56480417 ∧
    iter k 12549394 ≠ iter k 112944545 ∧
    iter k 401616658 ≠ iter k 3614549921 ∧
    iter k 1605594898 ≠ iter k 14450354081 ∧
    iter k 102768078610 ≠ iter k 924912707489 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1361
