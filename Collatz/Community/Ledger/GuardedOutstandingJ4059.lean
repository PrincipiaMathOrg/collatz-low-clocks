set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4059.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4059, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4059 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4059.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4059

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










/-- Cell 0 at j = 4059: u = 0 + 4059*2 = 8118, B = 4676050, arrivals 103/138. -/
theorem cell0_arrivals :
    iter 103 4676050 = 1 ∧ iter 138 42084449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4676050 ↔ P 42084449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4676050 ≠ iter k 42084449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4059: u = 1 + 4059*4 = 16237, B = 9352594, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 9352594 = 1 ∧ iter 147 84173345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9352594 ↔ P 84173345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9352594 = iter 146 84173345 := by
  decide +kernel
/-- Cell 2 at j = 4059: u = 7 + 4059*8 = 32479, B = 18707986, arrivals 194/194. -/
theorem cell2_arrivals :
    iter 194 18707986 = 1 ∧ iter 194 168371873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18707986 ↔ P 168371873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 218. -/
theorem cell2_meet : iter 121 18707986 = iter 121 168371873 := by
  decide +kernel
/-- Cell 3 at j = 4059: u = 11 + 4059*16 = 64955, B = 37414162, arrivals 103/195. -/
theorem cell3_arrivals :
    iter 103 37414162 = 1 ∧ iter 195 336727457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37414162 ↔ P 336727457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 37414162 = iter 194 336727457 := by
  decide +kernel
/-- Cell 4 at j = 4059: u = 19 + 4059*32 = 129907, B = 74826514, arrivals 196/196. -/
theorem cell4_arrivals :
    iter 196 74826514 = 1 ∧ iter 196 673438625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74826514 ↔ P 673438625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 4070. -/
theorem cell4_meet : iter 95 74826514 = iter 95 673438625 := by
  decide +kernel
/-- Cell 5 at j = 4059: u = 3 + 4059*64 = 259779, B = 149632786, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 149632786 = 1 ∧ iter 124 1346695073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149632786 ↔ P 1346695073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 53444. -/
theorem cell5_meet : iter 59 149632786 = iter 59 1346695073 := by
  decide +kernel
/-- Cell 6 at j = 4059: u = 99 + 4059*128 = 519651, B = 299319058, arrivals 141/109. -/
theorem cell6_arrivals :
    iter 141 299319058 = 1 ∧ iter 109 2693871521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299319058 ↔ P 2693871521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 299319058 = iter 140 2693871521 := by
  decide +kernel
/-- Cell 7 at j = 4059: u = 35 + 4059*256 = 1039139, B = 598544146, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 598544146 = 1 ∧ iter 142 5386897313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598544146 ↔ P 5386897313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 682549031. -/
theorem cell7_meet : iter 22 598544146 = iter 22 5386897313 := by
  decide +kernel
/-- Cell 8 at j = 4059: u = 419 + 4059*512 = 2078627, B = 1197289234, arrivals 70/211. -/
theorem cell8_arrivals :
    iter 70 1197289234 = 1 ∧ iter 211 10775603105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197289234 ↔ P 10775603105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1197289234 ≠ iter k 10775603105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4059: u = 675 + 4059*1024 = 4157091, B = 2394484498, arrivals 109/128. -/
theorem cell9_arrivals :
    iter 109 2394484498 = 1 ∧ iter 128 21550360481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2394484498 ↔ P 21550360481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2394484498 ≠ iter k 21550360481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4059: u = 163 + 4059*2048 = 8312995, B = 4788285202, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 4788285202 = 1 ∧ iter 113 43094566817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4788285202 ↔ P 43094566817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 533837. -/
theorem cell10_meet : iter 48 4788285202 = iter 48 43094566817 := by
  decide +kernel
/-- Cell 11 at j = 4059: u = 1187 + 4059*4096 = 16626851, B = 9577066258, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9577066258 = 1 ∧ iter 130 86193596321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9577066258 ↔ P 86193596321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 6081041. -/
theorem cell11_meet : iter 55 9577066258 = iter 55 86193596321 := by
  decide +kernel
/-- Cell 12 at j = 4059: u = 7331 + 4059*8192 = 33258659, B = 19156987666, arrivals 215/204. -/
theorem cell12_arrivals :
    iter 215 19156987666 = 1 ∧ iter 204 172412888993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19156987666 ↔ P 172412888993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19156987666 ≠ iter k 172412888993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4059: u = 3235 + 4059*16384 = 66505891, B = 38307393298, arrivals 140/167. -/
theorem cell13_arrivals :
    iter 140 38307393298 = 1 ∧ iter 167 344766539681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38307393298 ↔ P 344766539681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38307393298 ≠ iter k 344766539681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4059: u = 11427 + 4059*32768 = 133016739, B = 76617641746, arrivals 206/187. -/
theorem cell14_arrivals :
    iter 206 76617641746 = 1 ∧ iter 187 689558775713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76617641746 ↔ P 689558775713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76617641746 ≠ iter k 689558775713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4059: u = 27811 + 4059*131072 = 532049059, B = 306460258066, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 306460258066 = 1 ∧ iter 208 2758142322593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306460258066 ↔ P 2758142322593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 606721439. -/
theorem cell16_meet : iter 28 306460258066 = iter 28 2758142322593 := by
  decide +kernel
/-- Cell 17 at j = 4059: u = 224419 + 4059*262144 = 1064266915, B = 613017743122, arrivals 120/209. -/
theorem cell17_arrivals :
    iter 120 613017743122 = 1 ∧ iter 209 5517159688097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613017743122 ↔ P 5517159688097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 613017743122 ≠ iter k 5517159688097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4059: u = 93347 + 4059*524288 = 2128178339, B = 1225830723346, arrivals 210/156. -/
theorem cell18_arrivals :
    iter 210 1225830723346 = 1 ∧ iter 156 11032476510113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225830723346 ↔ P 11032476510113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1225830723346 = iter 209 11032476510113 := by
  decide +kernel
/-- Cell 28 at j = 4059: u = 409824419 + 4059*452984832 = 1839075257507, B = 1059307348324114, arrivals 261/226. -/
theorem cell28_arrivals :
    iter 261 1059307348324114 = 1 ∧ iter 226 9533766134917025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059307348324114 ↔ P 9533766134917025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1059307348324114 ≠ iter k 9533766134917025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4059: [0, 8, 9, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4676050 ≠ iter k 42084449 ∧
    iter k 1197289234 ≠ iter k 10775603105 ∧
    iter k 2394484498 ≠ iter k 21550360481 ∧
    iter k 19156987666 ≠ iter k 172412888993 ∧
    iter k 38307393298 ≠ iter k 344766539681 ∧
    iter k 76617641746 ≠ iter k 689558775713 ∧
    iter k 613017743122 ≠ iter k 5517159688097 ∧
    iter k 1059307348324114 ≠ iter k 9533766134917025 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4059
