set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2323.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2323, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2323 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2323.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2323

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










/-- Cell 0 at j = 2323: u = 0 + 2323*2 = 4646, B = 2676178, arrivals 66/93. -/
theorem cell0_arrivals :
    iter 66 2676178 = 1 ∧ iter 93 24085601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2676178 ↔ P 24085601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2676178 ≠ iter k 24085601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2323: u = 1 + 2323*4 = 9293, B = 5352850, arrivals 97/97. -/
theorem cell1_arrivals :
    iter 97 5352850 = 1 ∧ iter 97 48175649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5352850 ↔ P 48175649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 1287596. -/
theorem cell1_meet : iter 29 5352850 = iter 29 48175649 := by
  decide +kernel
/-- Cell 2 at j = 2323: u = 7 + 2323*8 = 18591, B = 10708498, arrivals 95/190. -/
theorem cell2_arrivals :
    iter 95 10708498 = 1 ∧ iter 190 96376481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10708498 ↔ P 96376481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10708498 ≠ iter k 96376481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2323: u = 11 + 2323*16 = 37179, B = 21415186, arrivals 115/107. -/
theorem cell3_arrivals :
    iter 115 21415186 = 1 ∧ iter 107 192736673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21415186 ↔ P 192736673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 21415186 = iter 114 192736673 := by
  decide +kernel
/-- Cell 4 at j = 2323: u = 19 + 2323*32 = 74355, B = 42828562, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 42828562 = 1 ∧ iter 89 385457057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42828562 ↔ P 385457057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 321941. -/
theorem cell4_meet : iter 34 42828562 = iter 34 385457057 := by
  decide +kernel
/-- Cell 5 at j = 2323: u = 3 + 2323*64 = 148675, B = 85636882, arrivals 101/304. -/
theorem cell5_arrivals :
    iter 101 85636882 = 1 ∧ iter 304 770731937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85636882 ↔ P 770731937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85636882 ≠ iter k 770731937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2323: u = 99 + 2323*128 = 297443, B = 171327250, arrivals 175/137. -/
theorem cell6_arrivals :
    iter 175 171327250 = 1 ∧ iter 137 1541945249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171327250 ↔ P 1541945249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 171327250 = iter 174 1541945249 := by
  decide +kernel
/-- Cell 7 at j = 2323: u = 35 + 2323*256 = 594723, B = 342560530, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 342560530 = 1 ∧ iter 168 3083044769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342560530 ↔ P 3083044769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 115744727. -/
theorem cell7_meet : iter 19 342560530 = iter 19 3083044769 := by
  decide +kernel
/-- Cell 8 at j = 2323: u = 419 + 2323*512 = 1189795, B = 685322002, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 685322002 = 1 ∧ iter 120 6167898017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685322002 ↔ P 6167898017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 173. -/
theorem cell8_meet : iter 98 685322002 = iter 98 6167898017 := by
  decide +kernel
/-- Cell 9 at j = 2323: u = 675 + 2323*1024 = 2379427, B = 1370550034, arrivals 178/113. -/
theorem cell9_arrivals :
    iter 178 1370550034 = 1 ∧ iter 113 12334950305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1370550034 ↔ P 12334950305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1370550034 ≠ iter k 12334950305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2323: u = 163 + 2323*2048 = 4757667, B = 2740416274, arrivals 152/160. -/
theorem cell10_arrivals :
    iter 152 2740416274 = 1 ∧ iter 160 24663746465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2740416274 ↔ P 24663746465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2740416274 = iter 159 24663746465 := by
  decide +kernel
/-- Cell 11 at j = 2323: u = 1187 + 2323*4096 = 9516195, B = 5481328402, arrivals 153/161. -/
theorem cell11_arrivals :
    iter 153 5481328402 = 1 ∧ iter 161 49331955617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5481328402 ↔ P 49331955617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5481328402 = iter 160 49331955617 := by
  decide +kernel
/-- Cell 12 at j = 2323: u = 7331 + 2323*8192 = 19037347, B = 10965511954, arrivals 200/181. -/
theorem cell12_arrivals :
    iter 200 10965511954 = 1 ∧ iter 181 98689607585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10965511954 ↔ P 98689607585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10965511954 ≠ iter k 98689607585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2323: u = 3235 + 2323*16384 = 38063267, B = 21924441874, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 21924441874 = 1 ∧ iter 174 197319976865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21924441874 ↔ P 197319976865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 16724198. -/
theorem cell13_meet : iter 69 21924441874 = iter 69 197319976865 := by
  decide +kernel
/-- Cell 14 at j = 2323: u = 11427 + 2323*32768 = 76131491, B = 43851738898, arrivals 183/126. -/
theorem cell14_arrivals :
    iter 183 43851738898 = 1 ∧ iter 126 394665650081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43851738898 ↔ P 394665650081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43851738898 ≠ iter k 394665650081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2323: u = 27811 + 2323*131072 = 304508067, B = 175396646674, arrivals 250/185. -/
theorem cell16_arrivals :
    iter 250 175396646674 = 1 ∧ iter 185 1578569820065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175396646674 ↔ P 1578569820065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 175396646674 ≠ iter k 1578569820065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2323: u = 224419 + 2323*262144 = 609184931, B = 350890520338, arrivals 129/186. -/
theorem cell17_arrivals :
    iter 129 350890520338 = 1 ∧ iter 186 3158014683041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350890520338 ↔ P 3158014683041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 350890520338 ≠ iter k 3158014683041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2323: u = 93347 + 2323*524288 = 1218014371, B = 701576277778, arrivals 187/179. -/
theorem cell18_arrivals :
    iter 187 701576277778 = 1 ∧ iter 179 6314186500001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701576277778 ↔ P 6314186500001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 701576277778 = iter 186 6314186500001 := by
  decide +kernel
/-- Cell 28 at j = 2323: u = 409824419 + 2323*452984832 = 1052693589155, B = 606351507353362, arrivals 127/200. -/
theorem cell28_arrivals :
    iter 127 606351507353362 = 1 ∧ iter 200 5457163566180257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606351507353362 ↔ P 5457163566180257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 606351507353362 ≠ iter k 5457163566180257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2323: [0, 2, 5, 9, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2676178 ≠ iter k 24085601 ∧
    iter k 10708498 ≠ iter k 96376481 ∧
    iter k 85636882 ≠ iter k 770731937 ∧
    iter k 1370550034 ≠ iter k 12334950305 ∧
    iter k 10965511954 ≠ iter k 98689607585 ∧
    iter k 43851738898 ≠ iter k 394665650081 ∧
    iter k 175396646674 ≠ iter k 1578569820065 ∧
    iter k 350890520338 ≠ iter k 3158014683041 ∧
    iter k 606351507353362 ≠ iter k 5457163566180257 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2323
