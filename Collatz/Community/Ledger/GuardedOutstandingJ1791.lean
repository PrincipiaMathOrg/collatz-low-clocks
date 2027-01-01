set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1791.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1791, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1791 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1791.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1791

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










/-- Cell 0 at j = 1791: u = 0 + 1791*2 = 3582, B = 2063314, arrivals 110/110. -/
theorem cell0_arrivals :
    iter 110 2063314 = 1 ∧ iter 110 18569825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2063314 ↔ P 18569825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 261434. -/
theorem cell0_meet : iter 22 2063314 = iter 22 18569825 := by
  decide +kernel
/-- Cell 1 at j = 1791: u = 1 + 1791*4 = 7165, B = 4127122, arrivals 130/73. -/
theorem cell1_arrivals :
    iter 130 4127122 = 1 ∧ iter 73 37144097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4127122 ↔ P 37144097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4127122 ≠ iter k 37144097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1791: u = 7 + 1791*8 = 14335, B = 8257042, arrivals 131/131. -/
theorem cell2_arrivals :
    iter 131 8257042 = 1 ∧ iter 131 74313377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8257042 ↔ P 74313377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 15518. -/
theorem cell2_meet : iter 36 8257042 = iter 36 74313377 := by
  decide +kernel
/-- Cell 3 at j = 1791: u = 11 + 1791*16 = 28667, B = 16512274, arrivals 170/113. -/
theorem cell3_arrivals :
    iter 170 16512274 = 1 ∧ iter 113 148610465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16512274 ↔ P 148610465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16512274 ≠ iter k 148610465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1791: u = 19 + 1791*32 = 57331, B = 33022738, arrivals 68/114. -/
theorem cell4_arrivals :
    iter 68 33022738 = 1 ∧ iter 114 297204641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33022738 ↔ P 297204641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 33022738 = iter 113 297204641 := by
  decide +kernel
/-- Cell 5 at j = 1791: u = 3 + 1791*64 = 114627, B = 66025234, arrivals 153/145. -/
theorem cell5_arrivals :
    iter 153 66025234 = 1 ∧ iter 145 594227105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66025234 ↔ P 594227105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 66025234 = iter 152 594227105 := by
  decide +kernel
/-- Cell 6 at j = 1791: u = 99 + 1791*128 = 229347, B = 132103954, arrivals 154/70. -/
theorem cell6_arrivals :
    iter 154 132103954 = 1 ∧ iter 70 1188935585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132103954 ↔ P 1188935585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 132103954 = iter 153 1188935585 := by
  decide +kernel
/-- Cell 7 at j = 1791: u = 35 + 1791*256 = 458531, B = 264113938, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 264113938 = 1 ∧ iter 117 2377025441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264113938 ↔ P 2377025441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 59492738. -/
theorem cell7_meet : iter 18 264113938 = iter 18 2377025441 := by
  decide +kernel
/-- Cell 8 at j = 1791: u = 419 + 1791*512 = 917411, B = 528428818, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 528428818 = 1 ∧ iter 118 4755859361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528428818 ↔ P 4755859361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 596504. -/
theorem cell8_meet : iter 51 528428818 = iter 51 4755859361 := by
  decide +kernel
/-- Cell 9 at j = 1791: u = 675 + 1791*1024 = 1834659, B = 1056763666, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1056763666 = 1 ∧ iter 119 9510872993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056763666 ↔ P 9510872993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 754877. -/
theorem cell9_meet : iter 58 1056763666 = iter 58 9510872993 := by
  decide +kernel
/-- Cell 10 at j = 1791: u = 163 + 1791*2048 = 3668131, B = 2112843538, arrivals 158/223. -/
theorem cell10_arrivals :
    iter 158 2112843538 = 1 ∧ iter 223 19015591841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2112843538 ↔ P 19015591841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2112843538 ≠ iter k 19015591841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1791: u = 1187 + 1791*4096 = 7337123, B = 4226182930, arrivals 121/205. -/
theorem cell11_arrivals :
    iter 121 4226182930 = 1 ∧ iter 205 38035646369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4226182930 ↔ P 38035646369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 204, value 2. -/
theorem cell11_meet : iter 204 4226182930 = iter 204 38035646369 := by
  decide +kernel
/-- Cell 12 at j = 1791: u = 7331 + 1791*8192 = 14679203, B = 8455221010, arrivals 122/217. -/
theorem cell12_arrivals :
    iter 122 8455221010 = 1 ∧ iter 217 76096989089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8455221010 ↔ P 76096989089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8455221010 ≠ iter k 76096989089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1791: u = 3235 + 1791*16384 = 29346979, B = 16903859986, arrivals 226/123. -/
theorem cell13_arrivals :
    iter 226 16903859986 = 1 ∧ iter 123 152134739873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16903859986 ↔ P 152134739873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16903859986 ≠ iter k 152134739873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1791: u = 11427 + 1791*32768 = 58698915, B = 33810575122, arrivals 124/162. -/
theorem cell14_arrivals :
    iter 124 33810575122 = 1 ∧ iter 162 304295176097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33810575122 ↔ P 304295176097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 161, value 2. -/
theorem cell14_meet : iter 161 33810575122 = iter 161 304295176097 := by
  decide +kernel
/-- Cell 16 at j = 1791: u = 27811 + 1791*131072 = 234777763, B = 135231991570, arrivals 229/126. -/
theorem cell16_arrivals :
    iter 229 135231991570 = 1 ∧ iter 126 1217087924129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135231991570 ↔ P 1217087924129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 135231991570 ≠ iter k 1217087924129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1791: u = 224419 + 1791*262144 = 469724323, B = 270561210130, arrivals 146/238. -/
theorem cell17_arrivals :
    iter 146 270561210130 = 1 ∧ iter 238 2435050891169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270561210130 ↔ P 2435050891169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 270561210130 = iter 237 2435050891169 := by
  decide +kernel
/-- Cell 18 at j = 1791: u = 93347 + 1791*524288 = 939093155, B = 540917657362, arrivals 158/128. -/
theorem cell18_arrivals :
    iter 158 540917657362 = 1 ∧ iter 128 4868258916257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540917657362 ↔ P 4868258916257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 540917657362 = iter 157 4868258916257 := by
  decide +kernel
/-- Cell 28 at j = 1791: u = 409824419 + 1791*452984832 = 811705658531, B = 467542459313938, arrivals 255/244. -/
theorem cell28_arrivals :
    iter 255 467542459313938 = 1 ∧ iter 244 4207882133825441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467542459313938 ↔ P 4207882133825441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 467542459313938 ≠ iter k 4207882133825441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1791: [1, 3, 10, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4127122 ≠ iter k 37144097 ∧
    iter k 16512274 ≠ iter k 148610465 ∧
    iter k 2112843538 ≠ iter k 19015591841 ∧
    iter k 8455221010 ≠ iter k 76096989089 ∧
    iter k 16903859986 ≠ iter k 152134739873 ∧
    iter k 135231991570 ≠ iter k 1217087924129 ∧
    iter k 467542459313938 ≠ iter k 4207882133825441 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1791
