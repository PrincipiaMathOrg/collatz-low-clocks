set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 667.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 667, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 667 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 667.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ667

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










/-- Cell 0 at j = 667: u = 0 + 667*2 = 1334, B = 768466, arrivals 99/126. -/
theorem cell0_arrivals :
    iter 99 768466 = 1 ∧ iter 126 6916193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768466 ↔ P 6916193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 768466 ≠ iter k 6916193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 667: u = 1 + 667*4 = 2669, B = 1537426, arrivals 70/127. -/
theorem cell1_arrivals :
    iter 70 1537426 = 1 ∧ iter 127 13836833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1537426 ↔ P 13836833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1537426 ≠ iter k 13836833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 667: u = 7 + 667*8 = 5343, B = 3077650, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 3077650 = 1 ∧ iter 139 27698849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3077650 ↔ P 27698849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 46271. -/
theorem cell2_meet : iter 33 3077650 = iter 33 27698849 := by
  decide +kernel
/-- Cell 3 at j = 667: u = 11 + 667*16 = 10683, B = 6153490, arrivals 72/83. -/
theorem cell3_arrivals :
    iter 72 6153490 = 1 ∧ iter 83 55381409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6153490 ↔ P 55381409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6153490 ≠ iter k 55381409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 667: u = 19 + 667*32 = 21363, B = 12305170, arrivals 57/84. -/
theorem cell4_arrivals :
    iter 57 12305170 = 1 ∧ iter 84 110746529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12305170 ↔ P 110746529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12305170 ≠ iter k 110746529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 667: u = 3 + 667*64 = 42691, B = 24590098, arrivals 123/188. -/
theorem cell5_arrivals :
    iter 123 24590098 = 1 ∧ iter 188 221310881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24590098 ↔ P 221310881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24590098 ≠ iter k 221310881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 667: u = 99 + 667*128 = 85475, B = 49233682, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 49233682 = 1 ∧ iter 124 443103137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49233682 ↔ P 443103137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 2371232. -/
theorem cell6_meet : iter 44 49233682 = iter 44 443103137 := by
  decide +kernel
/-- Cell 7 at j = 667: u = 35 + 667*256 = 170787, B = 98373394, arrivals 217/217. -/
theorem cell7_arrivals :
    iter 217 98373394 = 1 ∧ iter 217 885360545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98373394 ↔ P 885360545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 67, value 900497. -/
theorem cell7_meet : iter 67 98373394 = iter 67 885360545 := by
  decide +kernel
/-- Cell 8 at j = 667: u = 419 + 667*512 = 341923, B = 196947730, arrivals 61/129. -/
theorem cell8_arrivals :
    iter 61 196947730 = 1 ∧ iter 129 1772529569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196947730 ↔ P 1772529569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 196947730 = iter 128 1772529569 := by
  decide +kernel
/-- Cell 9 at j = 667: u = 675 + 667*1024 = 683683, B = 393801490, arrivals 127/89. -/
theorem cell9_arrivals :
    iter 127 393801490 = 1 ∧ iter 89 3544213409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393801490 ↔ P 3544213409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 393801490 = iter 126 3544213409 := by
  decide +kernel
/-- Cell 10 at j = 667: u = 163 + 667*2048 = 1366179, B = 786919186, arrivals 136/147. -/
theorem cell10_arrivals :
    iter 136 786919186 = 1 ∧ iter 147 7082272673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786919186 ↔ P 7082272673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 786919186 ≠ iter k 7082272673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 667: u = 1187 + 667*4096 = 2733219, B = 1574334226, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 1574334226 = 1 ∧ iter 148 14169008033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1574334226 ↔ P 14169008033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 1404155. -/
theorem cell11_meet : iter 45 1574334226 = iter 45 14169008033 := by
  decide +kernel
/-- Cell 12 at j = 667: u = 7331 + 667*8192 = 5471395, B = 3151523602, arrivals 130/122. -/
theorem cell12_arrivals :
    iter 130 3151523602 = 1 ∧ iter 122 28363712417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3151523602 ↔ P 28363712417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 2. -/
theorem cell12_meet : iter 129 3151523602 = iter 129 28363712417 := by
  decide +kernel
/-- Cell 13 at j = 667: u = 3235 + 667*16384 = 10931363, B = 6296465170, arrivals 177/134. -/
theorem cell13_arrivals :
    iter 177 6296465170 = 1 ∧ iter 134 56668186529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6296465170 ↔ P 56668186529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6296465170 ≠ iter k 56668186529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 667: u = 11427 + 667*32768 = 21867683, B = 12595785490, arrivals 135/135. -/
theorem cell14_arrivals :
    iter 135 12595785490 = 1 ∧ iter 135 113362069409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12595785490 ↔ P 113362069409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 69, value 28824599. -/
theorem cell14_meet : iter 69 12595785490 = iter 69 113362069409 := by
  decide +kernel
/-- Cell 16 at j = 667: u = 27811 + 667*131072 = 87452835, B = 50372833042, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 50372833042 = 1 ∧ iter 180 453355497377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50372833042 ↔ P 453355497377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 99726725. -/
theorem cell16_meet : iter 28 50372833042 = iter 28 453355497377 := by
  decide +kernel
/-- Cell 17 at j = 667: u = 224419 + 667*262144 = 175074467, B = 100842893074, arrivals 124/154. -/
theorem cell17_arrivals :
    iter 124 100842893074 = 1 ∧ iter 154 907586037665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100842893074 ↔ P 907586037665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 153, value 2. -/
theorem cell17_meet : iter 153 100842893074 = iter 153 907586037665 := by
  decide +kernel
/-- Cell 18 at j = 667: u = 93347 + 667*524288 = 349793443, B = 201481023250, arrivals 136/209. -/
theorem cell18_arrivals :
    iter 136 201481023250 = 1 ∧ iter 209 1813329209249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201481023250 ↔ P 1813329209249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 201481023250 ≠ iter k 1813329209249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 667: u = 409824419 + 667*452984832 = 302550707363, B = 174269207441170, arrivals 260/160. -/
theorem cell28_arrivals :
    iter 260 174269207441170 = 1 ∧ iter 160 1568422866970529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174269207441170 ↔ P 1568422866970529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 174269207441170 = iter 259 1568422866970529 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 667: [0, 1, 3, 4, 5, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 768466 ≠ iter k 6916193 ∧
    iter k 1537426 ≠ iter k 13836833 ∧
    iter k 6153490 ≠ iter k 55381409 ∧
    iter k 12305170 ≠ iter k 110746529 ∧
    iter k 24590098 ≠ iter k 221310881 ∧
    iter k 786919186 ≠ iter k 7082272673 ∧
    iter k 6296465170 ≠ iter k 56668186529 ∧
    iter k 201481023250 ≠ iter k 1813329209249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ667
