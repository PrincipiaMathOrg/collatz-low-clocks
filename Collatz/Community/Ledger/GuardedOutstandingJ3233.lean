set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3233.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3233, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3233 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3233.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3233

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










/-- Cell 0 at j = 3233: u = 0 + 3233*2 = 6466, B = 3724498, arrivals 122/160. -/
theorem cell0_arrivals :
    iter 122 3724498 = 1 ∧ iter 160 33520481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3724498 ↔ P 33520481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3724498 = iter 159 33520481 := by
  decide +kernel
/-- Cell 1 at j = 3233: u = 1 + 3233*4 = 12933, B = 7449490, arrivals 134/115. -/
theorem cell1_arrivals :
    iter 134 7449490 = 1 ∧ iter 115 67045409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7449490 ↔ P 67045409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7449490 ≠ iter k 67045409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3233: u = 7 + 3233*8 = 25871, B = 14901778, arrivals 124/116. -/
theorem cell2_arrivals :
    iter 124 14901778 = 1 ∧ iter 116 134116001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14901778 ↔ P 134116001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 14901778 = iter 123 134116001 := by
  decide +kernel
/-- Cell 3 at j = 3233: u = 11 + 3233*16 = 51739, B = 29801746, arrivals 136/63. -/
theorem cell3_arrivals :
    iter 136 29801746 = 1 ∧ iter 63 268215713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29801746 ↔ P 268215713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29801746 ≠ iter k 268215713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3233: u = 19 + 3233*32 = 103475, B = 59601682, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 59601682 = 1 ∧ iter 137 536415137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59601682 ↔ P 536415137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 707987. -/
theorem cell4_meet : iter 27 59601682 = iter 27 536415137 := by
  decide +kernel
/-- Cell 5 at j = 3233: u = 3 + 3233*64 = 206915, B = 119183122, arrivals 138/165. -/
theorem cell5_arrivals :
    iter 138 119183122 = 1 ∧ iter 165 1072648097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119183122 ↔ P 1072648097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119183122 ≠ iter k 1072648097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3233: u = 99 + 3233*128 = 413923, B = 238419730, arrivals 101/166. -/
theorem cell6_arrivals :
    iter 101 238419730 = 1 ∧ iter 166 2145777569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238419730 ↔ P 2145777569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 238419730 ≠ iter k 2145777569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3233: u = 35 + 3233*256 = 827683, B = 476745490, arrivals 270/270. -/
theorem cell7_arrivals :
    iter 270 476745490 = 1 ∧ iter 270 4290709409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476745490 ↔ P 4290709409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 71592572. -/
theorem cell7_meet : iter 17 476745490 = iter 17 4290709409 := by
  decide +kernel
/-- Cell 8 at j = 3233: u = 419 + 3233*512 = 1655715, B = 953691922, arrivals 68/68. -/
theorem cell8_arrivals :
    iter 68 953691922 = 1 ∧ iter 68 8583227297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953691922 ↔ P 8583227297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 120837926. -/
theorem cell8_meet : iter 22 953691922 = iter 22 8583227297 := by
  decide +kernel
/-- Cell 9 at j = 3233: u = 675 + 3233*1024 = 3311267, B = 1907289874, arrivals 188/131. -/
theorem cell9_arrivals :
    iter 188 1907289874 = 1 ∧ iter 131 17165608865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1907289874 ↔ P 17165608865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1907289874 ≠ iter k 17165608865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3233: u = 163 + 3233*2048 = 6621347, B = 3813895954, arrivals 132/273. -/
theorem cell10_arrivals :
    iter 132 3813895954 = 1 ∧ iter 273 34325063585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3813895954 ↔ P 34325063585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3813895954 ≠ iter k 34325063585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3233: u = 1187 + 3233*4096 = 13243555, B = 7628287762, arrivals 247/247. -/
theorem cell11_arrivals :
    iter 247 7628287762 = 1 ∧ iter 247 68654589857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7628287762 ↔ P 68654589857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 13092617. -/
theorem cell11_meet : iter 71 7628287762 = iter 71 68654589857 := by
  decide +kernel
/-- Cell 12 at j = 3233: u = 7331 + 3233*8192 = 26492067, B = 15259430674, arrivals 172/248. -/
theorem cell12_arrivals :
    iter 172 15259430674 = 1 ∧ iter 248 137334876065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15259430674 ↔ P 137334876065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 15259430674 = iter 247 137334876065 := by
  decide +kernel
/-- Cell 13 at j = 3233: u = 3235 + 3233*16384 = 52972707, B = 30512279314, arrivals 165/295. -/
theorem cell13_arrivals :
    iter 165 30512279314 = 1 ∧ iter 295 274610513825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30512279314 ↔ P 274610513825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 294, value 2. -/
theorem cell13_meet : iter 294 30512279314 = iter 294 274610513825 := by
  decide +kernel
/-- Cell 14 at j = 3233: u = 11427 + 3233*32768 = 105950371, B = 61027413778, arrivals 109/212. -/
theorem cell14_arrivals :
    iter 109 61027413778 = 1 ∧ iter 212 549246724001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61027413778 ↔ P 549246724001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61027413778 ≠ iter k 549246724001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3233: u = 27811 + 3233*131072 = 423783587, B = 244099346194, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 244099346194 = 1 ∧ iter 138 2196894115745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244099346194 ↔ P 2196894115745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 681122. -/
theorem cell16_meet : iter 66 244099346194 = iter 66 2196894115745 := by
  decide +kernel
/-- Cell 17 at j = 3233: u = 224419 + 3233*262144 = 847735971, B = 488295919378, arrivals 299/177. -/
theorem cell17_arrivals :
    iter 299 488295919378 = 1 ∧ iter 177 4394663274401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488295919378 ↔ P 4394663274401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 298, value 2. -/
theorem cell17_meet : iter 298 488295919378 = iter 298 4394663274401 := by
  decide +kernel
/-- Cell 18 at j = 3233: u = 93347 + 3233*524288 = 1695116451, B = 976387075858, arrivals 216/254. -/
theorem cell18_arrivals :
    iter 216 976387075858 = 1 ∧ iter 254 8787483682721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976387075858 ↔ P 8787483682721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 976387075858 = iter 253 8787483682721 := by
  decide +kernel
/-- Cell 28 at j = 3233: u = 409824419 + 3233*452984832 = 1464909786275, B = 843788036894482, arrivals 221/281. -/
theorem cell28_arrivals :
    iter 221 843788036894482 = 1 ∧ iter 281 7594092332050337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843788036894482 ↔ P 7594092332050337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 843788036894482 = iter 280 7594092332050337 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3233: [1, 3, 5, 6, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7449490 ≠ iter k 67045409 ∧
    iter k 29801746 ≠ iter k 268215713 ∧
    iter k 119183122 ≠ iter k 1072648097 ∧
    iter k 238419730 ≠ iter k 2145777569 ∧
    iter k 1907289874 ≠ iter k 17165608865 ∧
    iter k 3813895954 ≠ iter k 34325063585 ∧
    iter k 61027413778 ≠ iter k 549246724001 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3233
