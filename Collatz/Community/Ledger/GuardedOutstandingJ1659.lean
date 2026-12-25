set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1659.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1659, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1659 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1659.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1659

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










/-- Cell 0 at j = 1659: u = 0 + 1659*2 = 3318, B = 1911250, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 1911250 = 1 ∧ iter 94 17201249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1911250 ↔ P 17201249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 45407. -/
theorem cell0_meet : iter 26 1911250 = iter 26 17201249 := by
  decide +kernel
/-- Cell 1 at j = 1659: u = 1 + 1659*4 = 6637, B = 3822994, arrivals 57/60. -/
theorem cell1_arrivals :
    iter 57 3822994 = 1 ∧ iter 60 34406945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3822994 ↔ P 34406945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3822994 ≠ iter k 34406945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1659: u = 7 + 1659*8 = 13279, B = 7648786, arrivals 172/123. -/
theorem cell2_arrivals :
    iter 172 7648786 = 1 ∧ iter 123 68839073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7648786 ↔ P 68839073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7648786 ≠ iter k 68839073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1659: u = 11 + 1659*16 = 26555, B = 15295762, arrivals 135/246. -/
theorem cell3_arrivals :
    iter 135 15295762 = 1 ∧ iter 246 137661857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15295762 ↔ P 137661857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15295762 ≠ iter k 137661857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1659: u = 19 + 1659*32 = 53107, B = 30589714, arrivals 98/201. -/
theorem cell4_arrivals :
    iter 98 30589714 = 1 ∧ iter 201 275307425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30589714 ↔ P 275307425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30589714 ≠ iter k 275307425 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1659: u = 3 + 1659*64 = 106179, B = 61159186, arrivals 75/164. -/
theorem cell5_arrivals :
    iter 75 61159186 = 1 ∧ iter 164 550432673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61159186 ↔ P 550432673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61159186 ≠ iter k 550432673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1659: u = 99 + 1659*128 = 212451, B = 122371858, arrivals 249/249. -/
theorem cell6_arrivals :
    iter 249 122371858 = 1 ∧ iter 249 1101346721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122371858 ↔ P 1101346721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 1235. -/
theorem cell6_meet : iter 164 122371858 = iter 164 1101346721 := by
  decide +kernel
/-- Cell 7 at j = 1659: u = 35 + 1659*256 = 424739, B = 244649746, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 244649746 = 1 ∧ iter 139 2201847713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244649746 ↔ P 2201847713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 185990681. -/
theorem cell7_meet : iter 21 244649746 = iter 21 2201847713 := by
  decide +kernel
/-- Cell 8 at j = 1659: u = 419 + 1659*512 = 849827, B = 489500434, arrivals 167/140. -/
theorem cell8_arrivals :
    iter 167 489500434 = 1 ∧ iter 140 4405503905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489500434 ↔ P 4405503905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 489500434 ≠ iter k 4405503905 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1659: u = 675 + 1659*1024 = 1699491, B = 978906898, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 978906898 = 1 ∧ iter 95 8810162081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978906898 ↔ P 8810162081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 491114. -/
theorem cell9_meet : iter 49 978906898 = iter 49 8810162081 := by
  decide +kernel
/-- Cell 10 at j = 1659: u = 163 + 1659*2048 = 3397795, B = 1957130002, arrivals 150/150. -/
theorem cell10_arrivals :
    iter 150 1957130002 = 1 ∧ iter 150 17614170017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1957130002 ↔ P 17614170017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 26966. -/
theorem cell10_meet : iter 116 1957130002 = iter 116 17614170017 := by
  decide +kernel
/-- Cell 11 at j = 1659: u = 1187 + 1659*4096 = 6796451, B = 3914755858, arrivals 235/235. -/
theorem cell11_arrivals :
    iter 235 3914755858 = 1 ∧ iter 235 35232802721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3914755858 ↔ P 35232802721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 1340768234. -/
theorem cell11_meet : iter 38 3914755858 = iter 38 35232802721 := by
  decide +kernel
/-- Cell 12 at j = 1659: u = 7331 + 1659*8192 = 13597859, B = 7832366866, arrivals 182/182. -/
theorem cell12_arrivals :
    iter 182 7832366866 = 1 ∧ iter 182 70491301793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7832366866 ↔ P 70491301793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 16784678. -/
theorem cell12_meet : iter 58 7832366866 = iter 58 70491301793 := by
  decide +kernel
/-- Cell 13 at j = 1659: u = 3235 + 1659*16384 = 27184291, B = 15658151698, arrivals 134/248. -/
theorem cell13_arrivals :
    iter 134 15658151698 = 1 ∧ iter 248 140923365281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15658151698 ↔ P 140923365281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 247, value 2. -/
theorem cell13_meet : iter 247 15658151698 = iter 247 140923365281 := by
  decide +kernel
/-- Cell 14 at j = 1659: u = 11427 + 1659*32768 = 54373539, B = 31319158546, arrivals 230/238. -/
theorem cell14_arrivals :
    iter 230 31319158546 = 1 ∧ iter 238 281872426913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31319158546 ↔ P 281872426913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 31319158546 = iter 237 281872426913 := by
  decide +kernel
/-- Cell 16 at j = 1659: u = 27811 + 1659*131072 = 217476259, B = 125266325266, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 125266325266 = 1 ∧ iter 175 1127396927393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125266325266 ↔ P 1127396927393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 247998764. -/
theorem cell16_meet : iter 28 125266325266 = iter 28 1127396927393 := by
  decide +kernel
/-- Cell 17 at j = 1659: u = 224419 + 1659*262144 = 435121315, B = 250629877522, arrivals 184/184. -/
theorem cell17_arrivals :
    iter 184 250629877522 = 1 ∧ iter 184 2255668897697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250629877522 ↔ P 2255668897697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 5748455. -/
theorem cell17_meet : iter 101 250629877522 = iter 101 2255668897697 := by
  decide +kernel
/-- Cell 18 at j = 1659: u = 93347 + 1659*524288 = 869887139, B = 501054992146, arrivals 112/242. -/
theorem cell18_arrivals :
    iter 112 501054992146 = 1 ∧ iter 242 4509494929313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501054992146 ↔ P 4509494929313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 241, value 2. -/
theorem cell18_meet : iter 241 501054992146 = iter 241 4509494929313 := by
  decide +kernel
/-- Cell 28 at j = 1659: u = 409824419 + 1659*452984832 = 751911660707, B = 433101116567314, arrivals 258/258. -/
theorem cell28_arrivals :
    iter 258 433101116567314 = 1 ∧ iter 258 3897910049105825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433101116567314 ↔ P 3897910049105825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 15277847438. -/
theorem cell28_meet : iter 56 433101116567314 = iter 56 3897910049105825 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1659: [1, 2, 3, 4, 5, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3822994 ≠ iter k 34406945 ∧
    iter k 7648786 ≠ iter k 68839073 ∧
    iter k 15295762 ≠ iter k 137661857 ∧
    iter k 30589714 ≠ iter k 275307425 ∧
    iter k 61159186 ≠ iter k 550432673 ∧
    iter k 489500434 ≠ iter k 4405503905 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ1659
