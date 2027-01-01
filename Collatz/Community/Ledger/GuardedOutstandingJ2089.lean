set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2089.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2089, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2089 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2089.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2089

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










/-- Cell 0 at j = 2089: u = 0 + 2089*2 = 4178, B = 2406610, arrivals 96/115. -/
theorem cell0_arrivals :
    iter 96 2406610 = 1 ∧ iter 115 21659489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2406610 ↔ P 21659489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2406610 ≠ iter k 21659489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2089: u = 1 + 2089*4 = 8357, B = 4813714, arrivals 116/127. -/
theorem cell1_arrivals :
    iter 116 4813714 = 1 ∧ iter 127 43323425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4813714 ↔ P 43323425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4813714 ≠ iter k 43323425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2089: u = 7 + 2089*8 = 16719, B = 9630226, arrivals 193/174. -/
theorem cell2_arrivals :
    iter 193 9630226 = 1 ∧ iter 174 86672033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9630226 ↔ P 86672033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9630226 ≠ iter k 86672033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2089: u = 11 + 2089*16 = 33435, B = 19258642, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 19258642 = 1 ∧ iter 164 173327777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19258642 ↔ P 173327777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 2316260. -/
theorem cell3_meet : iter 30 19258642 = iter 30 173327777 := by
  decide +kernel
/-- Cell 4 at j = 2089: u = 19 + 2089*32 = 66867, B = 38515474, arrivals 176/100. -/
theorem cell4_arrivals :
    iter 176 38515474 = 1 ∧ iter 100 346639265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38515474 ↔ P 346639265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 175, value 2. -/
theorem cell4_meet : iter 175 38515474 = iter 175 346639265 := by
  decide +kernel
/-- Cell 5 at j = 2089: u = 3 + 2089*64 = 133699, B = 77010706, arrivals 85/139. -/
theorem cell5_arrivals :
    iter 85 77010706 = 1 ∧ iter 139 693096353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77010706 ↔ P 693096353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 77010706 = iter 138 693096353 := by
  decide +kernel
/-- Cell 6 at j = 2089: u = 99 + 2089*128 = 267491, B = 154074898, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 154074898 = 1 ∧ iter 132 1386674081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154074898 ↔ P 1386674081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 3440. -/
theorem cell6_meet : iter 63 154074898 = iter 63 1386674081 := by
  decide +kernel
/-- Cell 7 at j = 2089: u = 35 + 2089*256 = 534819, B = 308055826, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 308055826 = 1 ∧ iter 160 2772502433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308055826 ↔ P 2772502433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 46260551. -/
theorem cell7_meet : iter 17 308055826 = iter 17 2772502433 := by
  decide +kernel
/-- Cell 8 at j = 2089: u = 419 + 2089*512 = 1069987, B = 616312594, arrivals 72/72. -/
theorem cell8_arrivals :
    iter 72 616312594 = 1 ∧ iter 72 5546813345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616312594 ↔ P 5546813345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 34706729. -/
theorem cell8_meet : iter 20 616312594 = iter 20 5546813345 := by
  decide +kernel
/-- Cell 9 at j = 2089: u = 675 + 2089*1024 = 2139811, B = 1232531218, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1232531218 = 1 ∧ iter 135 11092780961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232531218 ↔ P 11092780961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 34704083. -/
theorem cell9_meet : iter 21 1232531218 = iter 21 11092780961 := by
  decide +kernel
/-- Cell 10 at j = 2089: u = 163 + 2089*2048 = 4278435, B = 2464378642, arrivals 144/128. -/
theorem cell10_arrivals :
    iter 144 2464378642 = 1 ∧ iter 128 22179407777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2464378642 ↔ P 22179407777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2464378642 = iter 143 22179407777 := by
  decide +kernel
/-- Cell 11 at j = 2089: u = 1187 + 2089*4096 = 8557731, B = 4929253138, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 4929253138 = 1 ∧ iter 183 44363278241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4929253138 ↔ P 44363278241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 131743766. -/
theorem cell11_meet : iter 29 4929253138 = iter 29 44363278241 := by
  decide +kernel
/-- Cell 12 at j = 2089: u = 7331 + 2089*8192 = 17120419, B = 9861361426, arrivals 173/130. -/
theorem cell12_arrivals :
    iter 173 9861361426 = 1 ∧ iter 130 88752252833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9861361426 ↔ P 88752252833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9861361426 ≠ iter k 88752252833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2089: u = 3235 + 2089*16384 = 34229411, B = 19716140818, arrivals 242/212. -/
theorem cell13_arrivals :
    iter 242 19716140818 = 1 ∧ iter 212 177445267361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19716140818 ↔ P 177445267361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 241, value 2. -/
theorem cell13_meet : iter 241 19716140818 = iter 241 177445267361 := by
  decide +kernel
/-- Cell 14 at j = 2089: u = 11427 + 2089*32768 = 68463779, B = 39435136786, arrivals 140/213. -/
theorem cell14_arrivals :
    iter 140 39435136786 = 1 ∧ iter 213 354916231073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39435136786 ↔ P 354916231073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39435136786 ≠ iter k 354916231073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2089: u = 27811 + 2089*131072 = 273837219, B = 157730238226, arrivals 188/131. -/
theorem cell16_arrivals :
    iter 188 157730238226 = 1 ∧ iter 131 1419572144033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157730238226 ↔ P 1419572144033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 157730238226 ≠ iter k 1419572144033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2089: u = 224419 + 2089*262144 = 547843235, B = 315557703442, arrivals 170/208. -/
theorem cell17_arrivals :
    iter 170 315557703442 = 1 ∧ iter 208 2840019330977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315557703442 ↔ P 2840019330977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 315557703442 = iter 207 2840019330977 := by
  decide +kernel
/-- Cell 18 at j = 2089: u = 93347 + 2089*524288 = 1095330979, B = 630910643986, arrivals 152/171. -/
theorem cell18_arrivals :
    iter 152 630910643986 = 1 ∧ iter 171 5678195795873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630910643986 ↔ P 5678195795873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 630910643986 ≠ iter k 5678195795873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2089: u = 409824419 + 2089*452984832 = 946695138467, B = 545296399757074, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 545296399757074 = 1 ∧ iter 241 4907667597813665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545296399757074 ↔ P 4907667597813665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 170790168215. -/
theorem cell28_meet : iter 37 545296399757074 = iter 37 4907667597813665 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2089: [0, 1, 2, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2406610 ≠ iter k 21659489 ∧
    iter k 4813714 ≠ iter k 43323425 ∧
    iter k 9630226 ≠ iter k 86672033 ∧
    iter k 9861361426 ≠ iter k 88752252833 ∧
    iter k 39435136786 ≠ iter k 354916231073 ∧
    iter k 157730238226 ≠ iter k 1419572144033 ∧
    iter k 630910643986 ≠ iter k 5678195795873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2089
