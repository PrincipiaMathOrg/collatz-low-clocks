set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3242.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3242, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3242 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3242.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3242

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










/-- Cell 0 at j = 3242: u = 0 + 3242*2 = 6484, B = 3734866, arrivals 179/114. -/
theorem cell0_arrivals :
    iter 179 3734866 = 1 ∧ iter 114 33613793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3734866 ↔ P 33613793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3734866 ≠ iter k 33613793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3242: u = 1 + 3242*4 = 12969, B = 7470226, arrivals 69/69. -/
theorem cell1_arrivals :
    iter 69 7470226 = 1 ∧ iter 69 67232033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7470226 ↔ P 67232033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 798626. -/
theorem cell1_meet : iter 27 7470226 = iter 27 67232033 := by
  decide +kernel
/-- Cell 2 at j = 3242: u = 7 + 3242*8 = 25943, B = 14943250, arrivals 70/127. -/
theorem cell2_arrivals :
    iter 70 14943250 = 1 ∧ iter 127 134489249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14943250 ↔ P 134489249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14943250 ≠ iter k 134489249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3242: u = 11 + 3242*16 = 51883, B = 29884690, arrivals 98/201. -/
theorem cell3_arrivals :
    iter 98 29884690 = 1 ∧ iter 201 268962209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29884690 ↔ P 268962209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29884690 ≠ iter k 268962209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3242: u = 19 + 3242*32 = 103763, B = 59767570, arrivals 94/183. -/
theorem cell4_arrivals :
    iter 94 59767570 = 1 ∧ iter 183 537908129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59767570 ↔ P 537908129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59767570 ≠ iter k 537908129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3242: u = 3 + 3242*64 = 207491, B = 119514898, arrivals 179/119. -/
theorem cell5_arrivals :
    iter 179 119514898 = 1 ∧ iter 119 1075634081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119514898 ↔ P 1075634081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 119514898 = iter 178 1075634081 := by
  decide +kernel
/-- Cell 6 at j = 3242: u = 99 + 3242*128 = 415075, B = 239083282, arrivals 74/101. -/
theorem cell6_arrivals :
    iter 74 239083282 = 1 ∧ iter 101 2151749537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239083282 ↔ P 2151749537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 239083282 ≠ iter k 2151749537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3242: u = 35 + 3242*256 = 829987, B = 478072594, arrivals 186/102. -/
theorem cell7_arrivals :
    iter 186 478072594 = 1 ∧ iter 102 4302653345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478072594 ↔ P 4302653345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 478072594 = iter 185 4302653345 := by
  decide +kernel
/-- Cell 8 at j = 3242: u = 419 + 3242*512 = 1660323, B = 956346130, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 956346130 = 1 ∧ iter 76 8607115169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956346130 ↔ P 8607115169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 242348456. -/
theorem cell8_meet : iter 21 956346130 = iter 21 8607115169 := by
  decide +kernel
/-- Cell 9 at j = 3242: u = 675 + 3242*1024 = 3320483, B = 1912598290, arrivals 207/161. -/
theorem cell9_arrivals :
    iter 207 1912598290 = 1 ∧ iter 161 17213384609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1912598290 ↔ P 17213384609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 1912598290 = iter 206 17213384609 := by
  decide +kernel
/-- Cell 10 at j = 3242: u = 163 + 3242*2048 = 6639779, B = 3824512786, arrivals 162/189. -/
theorem cell10_arrivals :
    iter 162 3824512786 = 1 ∧ iter 189 34420615073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3824512786 ↔ P 34420615073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3824512786 ≠ iter k 34420615073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3242: u = 1187 + 3242*4096 = 13280419, B = 7649521426, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7649521426 = 1 ∧ iter 182 68845692833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7649521426 ↔ P 68845692833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 115, value 2603. -/
theorem cell11_meet : iter 115 7649521426 = iter 115 68845692833 := by
  decide +kernel
/-- Cell 12 at j = 3242: u = 7331 + 3242*8192 = 26565795, B = 15301898002, arrivals 80/210. -/
theorem cell12_arrivals :
    iter 80 15301898002 = 1 ∧ iter 210 137717082017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15301898002 ↔ P 137717082017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15301898002 = iter 209 137717082017 := by
  decide +kernel
/-- Cell 13 at j = 3242: u = 3235 + 3242*16384 = 53120163, B = 30597213970, arrivals 108/203. -/
theorem cell13_arrivals :
    iter 108 30597213970 = 1 ∧ iter 203 275374925729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30597213970 ↔ P 275374925729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30597213970 ≠ iter k 275374925729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3242: u = 11427 + 3242*32768 = 106245283, B = 61197283090, arrivals 258/231. -/
theorem cell14_arrivals :
    iter 258 61197283090 = 1 ∧ iter 231 550775547809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61197283090 ↔ P 550775547809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61197283090 ≠ iter k 550775547809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3242: u = 27811 + 3242*131072 = 424963235, B = 244778823442, arrivals 233/111. -/
theorem cell16_arrivals :
    iter 233 244778823442 = 1 ∧ iter 111 2203009410977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244778823442 ↔ P 2203009410977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 244778823442 = iter 232 2203009410977 := by
  decide +kernel
/-- Cell 17 at j = 3242: u = 224419 + 3242*262144 = 850095267, B = 489654873874, arrivals 142/207. -/
theorem cell17_arrivals :
    iter 142 489654873874 = 1 ∧ iter 207 4406893864865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489654873874 ↔ P 4406893864865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 489654873874 ≠ iter k 4406893864865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3242: u = 93347 + 3242*524288 = 1699835043, B = 979104984850, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 979104984850 = 1 ∧ iter 192 8811944863649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979104984850 ↔ P 8811944863649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 310845539. -/
theorem cell18_meet : iter 56 979104984850 = iter 56 8811944863649 := by
  decide +kernel
/-- Cell 28 at j = 3242: u = 409824419 + 3242*452984832 = 1468986649763, B = 846136310263570, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 846136310263570 = 1 ∧ iter 221 7615226792372129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846136310263570 ↔ P 7615226792372129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 17747606. -/
theorem cell28_meet : iter 100 846136310263570 = iter 100 7615226792372129 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3242: [0, 2, 3, 4, 6, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3734866 ≠ iter k 33613793 ∧
    iter k 14943250 ≠ iter k 134489249 ∧
    iter k 29884690 ≠ iter k 268962209 ∧
    iter k 59767570 ≠ iter k 537908129 ∧
    iter k 239083282 ≠ iter k 2151749537 ∧
    iter k 3824512786 ≠ iter k 34420615073 ∧
    iter k 30597213970 ≠ iter k 275374925729 ∧
    iter k 61197283090 ≠ iter k 550775547809 ∧
    iter k 489654873874 ≠ iter k 4406893864865 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3242
