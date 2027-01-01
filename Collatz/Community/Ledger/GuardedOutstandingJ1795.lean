set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1795.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1795, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1795 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1795.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1795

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










/-- Cell 0 at j = 1795: u = 0 + 1795*2 = 3590, B = 2067922, arrivals 110/167. -/
theorem cell0_arrivals :
    iter 110 2067922 = 1 ∧ iter 167 18611297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2067922 ↔ P 18611297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2067922 ≠ iter k 18611297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1795: u = 1 + 1795*4 = 7181, B = 4136338, arrivals 138/138. -/
theorem cell1_arrivals :
    iter 138 4136338 = 1 ∧ iter 138 37227041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4136338 ↔ P 37227041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 29117. -/
theorem cell1_meet : iter 23 4136338 = iter 23 37227041 := by
  decide +kernel
/-- Cell 2 at j = 1795: u = 7 + 1795*8 = 14367, B = 8275474, arrivals 112/131. -/
theorem cell2_arrivals :
    iter 112 8275474 = 1 ∧ iter 131 74479265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8275474 ↔ P 74479265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8275474 ≠ iter k 74479265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1795: u = 11 + 1795*16 = 28731, B = 16549138, arrivals 132/113. -/
theorem cell3_arrivals :
    iter 132 16549138 = 1 ∧ iter 113 148942241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16549138 ↔ P 148942241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16549138 ≠ iter k 148942241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1795: u = 19 + 1795*32 = 57459, B = 33096466, arrivals 141/79. -/
theorem cell4_arrivals :
    iter 141 33096466 = 1 ∧ iter 79 297868193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33096466 ↔ P 297868193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 33096466 = iter 140 297868193 := by
  decide +kernel
/-- Cell 5 at j = 1795: u = 3 + 1795*64 = 114883, B = 66172690, arrivals 199/115. -/
theorem cell5_arrivals :
    iter 199 66172690 = 1 ∧ iter 115 595554209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66172690 ↔ P 595554209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 66172690 = iter 198 595554209 := by
  decide +kernel
/-- Cell 6 at j = 1795: u = 99 + 1795*128 = 229859, B = 132398866, arrivals 143/135. -/
theorem cell6_arrivals :
    iter 143 132398866 = 1 ∧ iter 135 1191589793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132398866 ↔ P 1191589793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 132398866 = iter 142 1191589793 := by
  decide +kernel
/-- Cell 7 at j = 1795: u = 35 + 1795*256 = 459555, B = 264703762, arrivals 82/144. -/
theorem cell7_arrivals :
    iter 82 264703762 = 1 ∧ iter 144 2382333857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264703762 ↔ P 2382333857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 143, value 2. -/
theorem cell7_meet : iter 143 264703762 = iter 143 2382333857 := by
  decide +kernel
/-- Cell 8 at j = 1795: u = 419 + 1795*512 = 919459, B = 529608466, arrivals 137/156. -/
theorem cell8_arrivals :
    iter 137 529608466 = 1 ∧ iter 156 4766476193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529608466 ↔ P 4766476193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 529608466 ≠ iter k 4766476193 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1795: u = 675 + 1795*1024 = 1838755, B = 1059122962, arrivals 119/157. -/
theorem cell9_arrivals :
    iter 119 1059122962 = 1 ∧ iter 157 9532106657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059122962 ↔ P 9532106657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 156, value 2. -/
theorem cell9_meet : iter 156 1059122962 = iter 156 9532106657 := by
  decide +kernel
/-- Cell 10 at j = 1795: u = 163 + 1795*2048 = 3676323, B = 2117562130, arrivals 74/166. -/
theorem cell10_arrivals :
    iter 74 2117562130 = 1 ∧ iter 166 19058059169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2117562130 ↔ P 19058059169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2117562130 = iter 165 19058059169 := by
  decide +kernel
/-- Cell 11 at j = 1795: u = 1187 + 1795*4096 = 7353507, B = 4235620114, arrivals 121/167. -/
theorem cell11_arrivals :
    iter 121 4235620114 = 1 ∧ iter 167 38120581025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4235620114 ↔ P 38120581025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4235620114 = iter 166 38120581025 := by
  decide +kernel
/-- Cell 12 at j = 1795: u = 7331 + 1795*8192 = 14711971, B = 8474095378, arrivals 141/149. -/
theorem cell12_arrivals :
    iter 141 8474095378 = 1 ∧ iter 149 76266858401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8474095378 ↔ P 76266858401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 8474095378 = iter 148 76266858401 := by
  decide +kernel
/-- Cell 13 at j = 1795: u = 3235 + 1795*16384 = 29412515, B = 16941608722, arrivals 180/180. -/
theorem cell13_arrivals :
    iter 180 16941608722 = 1 ∧ iter 180 152474478497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16941608722 ↔ P 152474478497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 11846. -/
theorem cell13_meet : iter 152 16941608722 = iter 152 152474478497 := by
  decide +kernel
/-- Cell 14 at j = 1795: u = 11427 + 1795*32768 = 58829987, B = 33886072594, arrivals 124/151. -/
theorem cell14_arrivals :
    iter 124 33886072594 = 1 ∧ iter 151 304974653345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33886072594 ↔ P 304974653345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33886072594 ≠ iter k 304974653345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1795: u = 27811 + 1795*131072 = 235302051, B = 135533981458, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 135533981458 = 1 ∧ iter 126 1219805833121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135533981458 ↔ P 1219805833121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 23960. -/
theorem cell16_meet : iter 89 135533981458 = iter 89 1219805833121 := by
  decide +kernel
/-- Cell 17 at j = 1795: u = 224419 + 1795*262144 = 470772899, B = 271165189906, arrivals 211/127. -/
theorem cell17_arrivals :
    iter 211 271165189906 = 1 ∧ iter 127 2440486709153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271165189906 ↔ P 2440486709153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 271165189906 = iter 210 2440486709153 := by
  decide +kernel
/-- Cell 18 at j = 1795: u = 93347 + 1795*524288 = 941190307, B = 542125616914, arrivals 185/288. -/
theorem cell18_arrivals :
    iter 185 542125616914 = 1 ∧ iter 288 4879130552225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542125616914 ↔ P 4879130552225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 542125616914 ≠ iter k 4879130552225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1795: u = 409824419 + 1795*452984832 = 813517597859, B = 468586136366866, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 468586136366866 = 1 ∧ iter 198 4217275227301793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468586136366866 ↔ P 4217275227301793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 126, value 18913430. -/
theorem cell28_meet : iter 126 468586136366866 = iter 126 4217275227301793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1795: [0, 2, 3, 8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2067922 ≠ iter k 18611297 ∧
    iter k 8275474 ≠ iter k 74479265 ∧
    iter k 16549138 ≠ iter k 148942241 ∧
    iter k 529608466 ≠ iter k 4766476193 ∧
    iter k 33886072594 ≠ iter k 304974653345 ∧
    iter k 542125616914 ≠ iter k 4879130552225 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1795
