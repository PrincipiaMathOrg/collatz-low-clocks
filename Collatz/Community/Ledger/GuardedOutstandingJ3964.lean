set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3964.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3964, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3964 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3964.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3964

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










/-- Cell 0 at j = 3964: u = 0 + 3964*2 = 7928, B = 4566610, arrivals 146/165. -/
theorem cell0_arrivals :
    iter 146 4566610 = 1 ∧ iter 165 41099489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4566610 ↔ P 41099489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4566610 ≠ iter k 41099489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3964: u = 1 + 3964*4 = 15857, B = 9133714, arrivals 90/185. -/
theorem cell1_arrivals :
    iter 90 9133714 = 1 ∧ iter 185 82203425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9133714 ↔ P 82203425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9133714 ≠ iter k 82203425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3964: u = 7 + 3964*8 = 31719, B = 18270226, arrivals 94/91. -/
theorem cell2_arrivals :
    iter 94 18270226 = 1 ∧ iter 91 164432033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18270226 ↔ P 164432033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18270226 ≠ iter k 164432033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3964: u = 11 + 3964*16 = 63435, B = 36538642, arrivals 176/168. -/
theorem cell3_arrivals :
    iter 176 36538642 = 1 ∧ iter 168 328847777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36538642 ↔ P 328847777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 36538642 = iter 175 328847777 := by
  decide +kernel
/-- Cell 4 at j = 3964: u = 19 + 3964*32 = 126867, B = 73075474, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 73075474 = 1 ∧ iter 112 657679265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73075474 ↔ P 657679265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 73325. -/
theorem cell4_meet : iter 48 73075474 = iter 48 657679265 := by
  decide +kernel
/-- Cell 5 at j = 3964: u = 3 + 3964*64 = 253699, B = 146130706, arrivals 162/189. -/
theorem cell5_arrivals :
    iter 162 146130706 = 1 ∧ iter 189 1315176353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146130706 ↔ P 1315176353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146130706 ≠ iter k 1315176353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3964: u = 99 + 3964*128 = 507491, B = 292314898, arrivals 95/114. -/
theorem cell6_arrivals :
    iter 95 292314898 = 1 ∧ iter 114 2630834081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292314898 ↔ P 2630834081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 292314898 ≠ iter k 2630834081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3964: u = 35 + 3964*256 = 1014819, B = 584535826, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 584535826 = 1 ∧ iter 153 5260822433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584535826 ↔ P 5260822433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58519586. -/
theorem cell7_meet : iter 16 584535826 = iter 16 5260822433 := by
  decide +kernel
/-- Cell 8 at j = 3964: u = 419 + 3964*512 = 2029987, B = 1169272594, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1169272594 = 1 ∧ iter 116 10523453345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169272594 ↔ P 10523453345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 13889360. -/
theorem cell8_meet : iter 27 1169272594 = iter 27 10523453345 := by
  decide +kernel
/-- Cell 9 at j = 3964: u = 675 + 3964*1024 = 4059811, B = 2338451218, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2338451218 = 1 ∧ iter 193 21046060961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2338451218 ↔ P 21046060961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 823970. -/
theorem cell9_meet : iter 40 2338451218 = iter 40 21046060961 := by
  decide +kernel
/-- Cell 10 at j = 3964: u = 163 + 3964*2048 = 8118435, B = 4676218642, arrivals 156/381. -/
theorem cell10_arrivals :
    iter 156 4676218642 = 1 ∧ iter 381 42085967777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4676218642 ↔ P 42085967777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4676218642 ≠ iter k 42085967777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3964: u = 1187 + 3964*4096 = 16237731, B = 9352933138, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9352933138 = 1 ∧ iter 195 84176398241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9352933138 ↔ P 84176398241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 111100052. -/
theorem cell11_meet : iter 27 9352933138 = iter 27 84176398241 := by
  decide +kernel
/-- Cell 12 at j = 3964: u = 7331 + 3964*8192 = 32480419, B = 18708721426, arrivals 158/261. -/
theorem cell12_arrivals :
    iter 158 18708721426 = 1 ∧ iter 261 168378492833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18708721426 ↔ P 168378492833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18708721426 ≠ iter k 168378492833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3964: u = 3235 + 3964*16384 = 64949411, B = 37410860818, arrivals 186/251. -/
theorem cell13_arrivals :
    iter 186 37410860818 = 1 ∧ iter 251 336697747361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37410860818 ↔ P 336697747361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37410860818 ≠ iter k 336697747361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3964: u = 11427 + 3964*32768 = 129903779, B = 74824576786, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 74824576786 = 1 ∧ iter 225 673421191073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74824576786 ↔ P 673421191073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 374968244. -/
theorem cell14_meet : iter 33 74824576786 = iter 33 673421191073 := by
  decide +kernel
/-- Cell 16 at j = 3964: u = 27811 + 3964*131072 = 519597219, B = 299287998226, arrivals 181/89. -/
theorem cell16_arrivals :
    iter 181 299287998226 = 1 ∧ iter 89 2693591984033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299287998226 ↔ P 2693591984033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 299287998226 = iter 180 2693591984033 := by
  decide +kernel
/-- Cell 17 at j = 3964: u = 224419 + 3964*262144 = 1039363235, B = 598673223442, arrivals 125/350. -/
theorem cell17_arrivals :
    iter 125 598673223442 = 1 ∧ iter 350 5388059010977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598673223442 ↔ P 5388059010977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 598673223442 ≠ iter k 5388059010977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3964: u = 93347 + 3964*524288 = 2078370979, B = 1197141683986, arrivals 389/389. -/
theorem cell18_arrivals :
    iter 389 1197141683986 = 1 ∧ iter 389 10774275155873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197141683986 ↔ P 10774275155873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 19284419. -/
theorem cell18_meet : iter 92 1197141683986 = iter 92 10774275155873 := by
  decide +kernel
/-- Cell 28 at j = 3964: u = 409824419 + 3964*452984832 = 1796041698467, B = 1034520018317074, arrivals 234/196. -/
theorem cell28_arrivals :
    iter 234 1034520018317074 = 1 ∧ iter 196 9310680164853665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034520018317074 ↔ P 9310680164853665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1034520018317074 = iter 233 9310680164853665 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3964: [0, 1, 2, 5, 6, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4566610 ≠ iter k 41099489 ∧
    iter k 9133714 ≠ iter k 82203425 ∧
    iter k 18270226 ≠ iter k 164432033 ∧
    iter k 146130706 ≠ iter k 1315176353 ∧
    iter k 292314898 ≠ iter k 2630834081 ∧
    iter k 4676218642 ≠ iter k 42085967777 ∧
    iter k 18708721426 ≠ iter k 168378492833 ∧
    iter k 37410860818 ≠ iter k 336697747361 ∧
    iter k 598673223442 ≠ iter k 5388059010977 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3964
