set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1948.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1948, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1948 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1948.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1948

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










/-- Cell 0 at j = 1948: u = 0 + 1948*2 = 3896, B = 2244178, arrivals 145/183. -/
theorem cell0_arrivals :
    iter 145 2244178 = 1 ∧ iter 183 20197601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2244178 ↔ P 20197601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 182, value 2. -/
theorem cell0_meet : iter 182 2244178 = iter 182 20197601 := by
  decide +kernel
/-- Cell 1 at j = 1948: u = 1 + 1948*4 = 7793, B = 4488850, arrivals 92/108. -/
theorem cell1_arrivals :
    iter 92 4488850 = 1 ∧ iter 108 40399649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4488850 ↔ P 40399649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 4488850 = iter 107 40399649 := by
  decide +kernel
/-- Cell 2 at j = 1948: u = 7 + 1948*8 = 15591, B = 8980498, arrivals 93/109. -/
theorem cell2_arrivals :
    iter 93 8980498 = 1 ∧ iter 109 80824481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8980498 ↔ P 80824481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 8980498 = iter 108 80824481 := by
  decide +kernel
/-- Cell 3 at j = 1948: u = 11 + 1948*16 = 31179, B = 17959186, arrivals 110/162. -/
theorem cell3_arrivals :
    iter 110 17959186 = 1 ∧ iter 162 161632673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17959186 ↔ P 161632673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 17959186 = iter 161 161632673 := by
  decide +kernel
/-- Cell 4 at j = 1948: u = 19 + 1948*32 = 62355, B = 35916562, arrivals 206/160. -/
theorem cell4_arrivals :
    iter 206 35916562 = 1 ∧ iter 160 323249057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35916562 ↔ P 323249057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 205, value 2. -/
theorem cell4_meet : iter 205 35916562 = iter 205 323249057 := by
  decide +kernel
/-- Cell 5 at j = 1948: u = 3 + 1948*64 = 124675, B = 71812882, arrivals 104/80. -/
theorem cell5_arrivals :
    iter 104 71812882 = 1 ∧ iter 80 646315937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71812882 ↔ P 646315937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 103, value 2. -/
theorem cell5_meet : iter 103 71812882 = iter 103 646315937 := by
  decide +kernel
/-- Cell 6 at j = 1948: u = 99 + 1948*128 = 249443, B = 143679250, arrivals 143/162. -/
theorem cell6_arrivals :
    iter 143 143679250 = 1 ∧ iter 162 1293113249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143679250 ↔ P 1293113249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 143679250 ≠ iter k 1293113249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1948: u = 35 + 1948*256 = 498723, B = 287264530, arrivals 209/209. -/
theorem cell7_arrivals :
    iter 209 287264530 = 1 ∧ iter 209 2585380769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287264530 ↔ P 2585380769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28758890. -/
theorem cell7_meet : iter 16 287264530 = iter 16 2585380769 := by
  decide +kernel
/-- Cell 8 at j = 1948: u = 419 + 1948*512 = 997795, B = 574730002, arrivals 115/83. -/
theorem cell8_arrivals :
    iter 115 574730002 = 1 ∧ iter 83 5172570017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574730002 ↔ P 5172570017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 114, value 2. -/
theorem cell8_meet : iter 114 574730002 = iter 114 5172570017 := by
  decide +kernel
/-- Cell 9 at j = 1948: u = 675 + 1948*1024 = 1995427, B = 1149366034, arrivals 100/116. -/
theorem cell9_arrivals :
    iter 100 1149366034 = 1 ∧ iter 116 10344294305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149366034 ↔ P 10344294305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 1149366034 = iter 115 10344294305 := by
  decide +kernel
/-- Cell 10 at j = 1948: u = 163 + 1948*2048 = 3989667, B = 2298048274, arrivals 90/212. -/
theorem cell10_arrivals :
    iter 90 2298048274 = 1 ∧ iter 212 20682434465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2298048274 ↔ P 20682434465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2298048274 = iter 211 20682434465 := by
  decide +kernel
/-- Cell 11 at j = 1948: u = 1187 + 1948*4096 = 7980195, B = 4596592402, arrivals 118/86. -/
theorem cell11_arrivals :
    iter 118 4596592402 = 1 ∧ iter 86 41369331617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4596592402 ↔ P 41369331617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 2. -/
theorem cell11_meet : iter 117 4596592402 = iter 117 41369331617 := by
  decide +kernel
/-- Cell 12 at j = 1948: u = 7331 + 1948*8192 = 15965347, B = 9196039954, arrivals 103/260. -/
theorem cell12_arrivals :
    iter 103 9196039954 = 1 ∧ iter 260 82764359585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9196039954 ↔ P 82764359585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9196039954 ≠ iter k 82764359585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1948: u = 3235 + 1948*16384 = 31919267, B = 18385497874, arrivals 215/196. -/
theorem cell13_arrivals :
    iter 215 18385497874 = 1 ∧ iter 196 165469480865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18385497874 ↔ P 165469480865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18385497874 ≠ iter k 165469480865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1948: u = 11427 + 1948*32768 = 63843491, B = 36773850898, arrivals 197/197. -/
theorem cell14_arrivals :
    iter 197 36773850898 = 1 ∧ iter 197 330964658081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36773850898 ↔ P 330964658081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 38872559. -/
theorem cell14_meet : iter 40 36773850898 = iter 40 330964658081 := by
  decide +kernel
/-- Cell 16 at j = 1948: u = 27811 + 1948*131072 = 255356067, B = 147085094674, arrivals 172/207. -/
theorem cell16_arrivals :
    iter 172 147085094674 = 1 ∧ iter 207 1323765852065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147085094674 ↔ P 1323765852065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 147085094674 ≠ iter k 1323765852065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1948: u = 224419 + 1948*262144 = 510880931, B = 294267416338, arrivals 108/265. -/
theorem cell17_arrivals :
    iter 108 294267416338 = 1 ∧ iter 265 2648406747041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294267416338 ↔ P 2648406747041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 294267416338 ≠ iter k 2648406747041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1948: u = 93347 + 1948*524288 = 1021406371, B = 588330069778, arrivals 193/228. -/
theorem cell18_arrivals :
    iter 193 588330069778 = 1 ∧ iter 228 5294970628001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588330069778 ↔ P 5294970628001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 588330069778 ≠ iter k 5294970628001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1948: u = 409824419 + 1948*452984832 = 882824277155, B = 508506783641362, arrivals 198/182. -/
theorem cell28_arrivals :
    iter 198 508506783641362 = 1 ∧ iter 182 4576561052772257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508506783641362 ↔ P 4576561052772257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 508506783641362 = iter 197 4576561052772257 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1948: [6, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 143679250 ≠ iter k 1293113249 ∧
    iter k 9196039954 ≠ iter k 82764359585 ∧
    iter k 18385497874 ≠ iter k 165469480865 ∧
    iter k 147085094674 ≠ iter k 1323765852065 ∧
    iter k 294267416338 ≠ iter k 2648406747041 ∧
    iter k 588330069778 ≠ iter k 5294970628001 :=
  ⟨cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1948
