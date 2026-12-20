set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 703.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 703, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 703 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 703.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ703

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










/-- Cell 0 at j = 703: u = 0 + 703*2 = 1406, B = 809938, arrivals 172/218. -/
theorem cell0_arrivals :
    iter 172 809938 = 1 ∧ iter 218 7289441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809938 ↔ P 7289441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 217, value 2. -/
theorem cell0_meet : iter 217 809938 = iter 217 7289441 := by
  decide +kernel
/-- Cell 1 at j = 703: u = 1 + 703*4 = 2813, B = 1620370, arrivals 62/62. -/
theorem cell1_arrivals :
    iter 62 1620370 = 1 ∧ iter 62 14583329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1620370 ↔ P 14583329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 857. -/
theorem cell1_meet : iter 41 1620370 = iter 41 14583329 := by
  decide +kernel
/-- Cell 2 at j = 703: u = 7 + 703*8 = 5631, B = 3243538, arrivals 117/79. -/
theorem cell2_arrivals :
    iter 117 3243538 = 1 ∧ iter 79 29191841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3243538 ↔ P 29191841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 3243538 = iter 116 29191841 := by
  decide +kernel
/-- Cell 3 at j = 703: u = 11 + 703*16 = 11259, B = 6485266, arrivals 80/83. -/
theorem cell3_arrivals :
    iter 80 6485266 = 1 ∧ iter 83 58367393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6485266 ↔ P 58367393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6485266 ≠ iter k 58367393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 703: u = 19 + 703*32 = 22515, B = 12968722, arrivals 73/65. -/
theorem cell4_arrivals :
    iter 73 12968722 = 1 ∧ iter 65 116718497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12968722 ↔ P 116718497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 2. -/
theorem cell4_meet : iter 72 12968722 = iter 72 116718497 := by
  decide +kernel
/-- Cell 5 at j = 703: u = 3 + 703*64 = 44995, B = 25917202, arrivals 82/150. -/
theorem cell5_arrivals :
    iter 82 25917202 = 1 ∧ iter 150 233254817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25917202 ↔ P 233254817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 25917202 = iter 149 233254817 := by
  decide +kernel
/-- Cell 6 at j = 703: u = 99 + 703*128 = 90083, B = 51887890, arrivals 102/83. -/
theorem cell6_arrivals :
    iter 102 51887890 = 1 ∧ iter 83 466991009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51887890 ↔ P 466991009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51887890 ≠ iter k 466991009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 703: u = 35 + 703*256 = 180003, B = 103681810, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 103681810 = 1 ∧ iter 133 933136289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103681810 ↔ P 933136289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 23354750. -/
theorem cell7_meet : iter 18 103681810 = iter 18 933136289 := by
  decide +kernel
/-- Cell 8 at j = 703: u = 419 + 703*512 = 360355, B = 207564562, arrivals 88/169. -/
theorem cell8_arrivals :
    iter 88 207564562 = 1 ∧ iter 169 1868081057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207564562 ↔ P 1868081057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 207564562 ≠ iter k 1868081057 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 703: u = 675 + 703*1024 = 720547, B = 415035154, arrivals 254/154. -/
theorem cell9_arrivals :
    iter 254 415035154 = 1 ∧ iter 154 3735316385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415035154 ↔ P 3735316385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 253, value 2. -/
theorem cell9_meet : iter 253 415035154 = iter 253 3735316385 := by
  decide +kernel
/-- Cell 10 at j = 703: u = 163 + 703*2048 = 1439907, B = 829386514, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 829386514 = 1 ∧ iter 136 7464478625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829386514 ↔ P 7464478625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 52013. -/
theorem cell10_meet : iter 52 829386514 = iter 52 7464478625 := by
  decide +kernel
/-- Cell 11 at j = 703: u = 1187 + 703*4096 = 2880675, B = 1659268882, arrivals 140/99. -/
theorem cell11_arrivals :
    iter 140 1659268882 = 1 ∧ iter 99 14933419937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1659268882 ↔ P 14933419937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1659268882 ≠ iter k 14933419937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 703: u = 7331 + 703*8192 = 5766307, B = 3321392914, arrivals 89/127. -/
theorem cell12_arrivals :
    iter 89 3321392914 = 1 ∧ iter 127 29892536225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3321392914 ↔ P 29892536225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 2. -/
theorem cell12_meet : iter 126 3321392914 = iter 126 29892536225 := by
  decide +kernel
/-- Cell 13 at j = 703: u = 3235 + 703*16384 = 11521187, B = 6636203794, arrivals 147/231. -/
theorem cell13_arrivals :
    iter 147 6636203794 = 1 ∧ iter 231 59725834145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6636203794 ↔ P 59725834145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 230, value 2. -/
theorem cell13_meet : iter 230 6636203794 = iter 230 59725834145 := by
  decide +kernel
/-- Cell 14 at j = 703: u = 11427 + 703*32768 = 23047331, B = 13275262738, arrivals 232/213. -/
theorem cell14_arrivals :
    iter 232 13275262738 = 1 ∧ iter 213 119477364641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13275262738 ↔ P 119477364641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13275262738 ≠ iter k 119477364641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 703: u = 27811 + 703*131072 = 92171427, B = 53090742034, arrivals 234/142. -/
theorem cell16_arrivals :
    iter 234 53090742034 = 1 ∧ iter 142 477816678305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53090742034 ↔ P 477816678305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 53090742034 = iter 233 477816678305 := by
  decide +kernel
/-- Cell 17 at j = 703: u = 224419 + 703*262144 = 184511651, B = 106278711058, arrivals 132/132. -/
theorem cell17_arrivals :
    iter 132 106278711058 = 1 ∧ iter 132 956508399521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106278711058 ↔ P 956508399521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 83, value 44534. -/
theorem cell17_meet : iter 83 106278711058 = iter 83 956508399521 := by
  decide +kernel
/-- Cell 18 at j = 703: u = 93347 + 703*524288 = 368667811, B = 212352659218, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 212352659218 = 1 ∧ iter 147 1911173932961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212352659218 ↔ P 1911173932961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 128. -/
theorem cell18_meet : iter 140 212352659218 = iter 140 1911173932961 := by
  decide +kernel
/-- Cell 28 at j = 703: u = 409824419 + 703*452984832 = 318858161315, B = 183662300917522, arrivals 141/141. -/
theorem cell28_arrivals :
    iter 141 183662300917522 = 1 ∧ iter 141 1652960708257697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183662300917522 ↔ P 1652960708257697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 21571558571. -/
theorem cell28_meet : iter 40 183662300917522 = iter 40 1652960708257697 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 703: [3, 6, 8, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6485266 ≠ iter k 58367393 ∧
    iter k 51887890 ≠ iter k 466991009 ∧
    iter k 207564562 ≠ iter k 1868081057 ∧
    iter k 1659268882 ≠ iter k 14933419937 ∧
    iter k 13275262738 ≠ iter k 119477364641 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ703
