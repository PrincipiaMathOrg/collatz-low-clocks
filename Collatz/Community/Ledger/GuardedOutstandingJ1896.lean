set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1896.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1896, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1896 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1896.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1896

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










/-- Cell 0 at j = 1896: u = 0 + 1896*2 = 3792, B = 2184274, arrivals 64/99. -/
theorem cell0_arrivals :
    iter 64 2184274 = 1 ∧ iter 99 19658465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2184274 ↔ P 19658465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2184274 ≠ iter k 19658465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1896: u = 1 + 1896*4 = 7585, B = 4369042, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4369042 = 1 ∧ iter 92 39321377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4369042 ↔ P 39321377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 1667. -/
theorem cell1_meet : iter 70 4369042 = iter 70 39321377 := by
  decide +kernel
/-- Cell 2 at j = 1896: u = 7 + 1896*8 = 15175, B = 8740882, arrivals 66/115. -/
theorem cell2_arrivals :
    iter 66 8740882 = 1 ∧ iter 115 78667937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8740882 ↔ P 78667937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8740882 ≠ iter k 78667937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1896: u = 11 + 1896*16 = 30347, B = 17479954, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 17479954 = 1 ∧ iter 140 157319585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17479954 ↔ P 157319585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 587. -/
theorem cell3_meet : iter 64 17479954 = iter 64 157319585 := by
  decide +kernel
/-- Cell 4 at j = 1896: u = 19 + 1896*32 = 60691, B = 34958098, arrivals 187/141. -/
theorem cell4_arrivals :
    iter 187 34958098 = 1 ∧ iter 141 314622881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34958098 ↔ P 314622881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 34958098 = iter 186 314622881 := by
  decide +kernel
/-- Cell 5 at j = 1896: u = 3 + 1896*64 = 121347, B = 69895954, arrivals 134/104. -/
theorem cell5_arrivals :
    iter 134 69895954 = 1 ∧ iter 104 629063585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69895954 ↔ P 629063585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 69895954 = iter 133 629063585 := by
  decide +kernel
/-- Cell 6 at j = 1896: u = 99 + 1896*128 = 242787, B = 139845394, arrivals 105/119. -/
theorem cell6_arrivals :
    iter 105 139845394 = 1 ∧ iter 119 1258608545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139845394 ↔ P 1258608545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 118, value 2. -/
theorem cell6_meet : iter 118 139845394 = iter 118 1258608545 := by
  decide +kernel
/-- Cell 7 at j = 1896: u = 35 + 1896*256 = 485411, B = 279596818, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 279596818 = 1 ∧ iter 106 2516371361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279596818 ↔ P 2516371361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27991253. -/
theorem cell7_meet : iter 16 279596818 = iter 16 2516371361 := by
  decide +kernel
/-- Cell 8 at j = 1896: u = 419 + 1896*512 = 971171, B = 559394578, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 559394578 = 1 ∧ iter 153 5034551201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559394578 ↔ P 5034551201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 42001967. -/
theorem cell8_meet : iter 18 559394578 = iter 18 5034551201 := by
  decide +kernel
/-- Cell 9 at j = 1896: u = 675 + 1896*1024 = 1942179, B = 1118695186, arrivals 192/146. -/
theorem cell9_arrivals :
    iter 192 1118695186 = 1 ∧ iter 146 10068256673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118695186 ↔ P 10068256673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 1118695186 = iter 191 10068256673 := by
  decide +kernel
/-- Cell 10 at j = 1896: u = 163 + 1896*2048 = 3883171, B = 2236706578, arrivals 74/139. -/
theorem cell10_arrivals :
    iter 74 2236706578 = 1 ∧ iter 139 20130359201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2236706578 ↔ P 20130359201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2236706578 ≠ iter k 20130359201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1896: u = 1187 + 1896*4096 = 7767203, B = 4473909010, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 4473909010 = 1 ∧ iter 102 40265181089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4473909010 ↔ P 40265181089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 224714. -/
theorem cell11_meet : iter 65 4473909010 = iter 65 40265181089 := by
  decide +kernel
/-- Cell 12 at j = 1896: u = 7331 + 1896*8192 = 15539363, B = 8950673170, arrivals 130/233. -/
theorem cell12_arrivals :
    iter 130 8950673170 = 1 ∧ iter 233 80556058529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8950673170 ↔ P 80556058529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8950673170 ≠ iter k 80556058529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1896: u = 3235 + 1896*16384 = 31067299, B = 17894764306, arrivals 142/126. -/
theorem cell13_arrivals :
    iter 142 17894764306 = 1 ∧ iter 126 161052878753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17894764306 ↔ P 161052878753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 2. -/
theorem cell13_meet : iter 141 17894764306 = iter 141 161052878753 := by
  decide +kernel
/-- Cell 14 at j = 1896: u = 11427 + 1896*32768 = 62139555, B = 35792383762, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 35792383762 = 1 ∧ iter 127 322131453857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35792383762 ↔ P 322131453857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 102, value 5069. -/
theorem cell14_meet : iter 102 35792383762 = iter 102 322131453857 := by
  decide +kernel
/-- Cell 16 at j = 1896: u = 27811 + 1896*131072 = 248540323, B = 143159226130, arrivals 145/129. -/
theorem cell16_arrivals :
    iter 145 143159226130 = 1 ∧ iter 129 1288433035169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143159226130 ↔ P 1288433035169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 143159226130 = iter 144 1288433035169 := by
  decide +kernel
/-- Cell 17 at j = 1896: u = 224419 + 1896*262144 = 497249443, B = 286415679250, arrivals 162/173. -/
theorem cell17_arrivals :
    iter 162 286415679250 = 1 ∧ iter 173 2577741113249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286415679250 ↔ P 2577741113249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 286415679250 ≠ iter k 2577741113249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1896: u = 93347 + 1896*524288 = 994143395, B = 572626595602, arrivals 166/239. -/
theorem cell18_arrivals :
    iter 166 572626595602 = 1 ∧ iter 239 5153639360417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572626595602 ↔ P 5153639360417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 572626595602 ≠ iter k 5153639360417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1896: u = 409824419 + 1896*452984832 = 859269065891, B = 494938981953298, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 494938981953298 = 1 ∧ iter 198 4454450837579681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494938981953298 ↔ P 4454450837579681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 348790313027. -/
theorem cell28_meet : iter 39 494938981953298 = iter 39 4454450837579681 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1896: [0, 2, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2184274 ≠ iter k 19658465 ∧
    iter k 8740882 ≠ iter k 78667937 ∧
    iter k 2236706578 ≠ iter k 20130359201 ∧
    iter k 8950673170 ≠ iter k 80556058529 ∧
    iter k 286415679250 ≠ iter k 2577741113249 ∧
    iter k 572626595602 ≠ iter k 5153639360417 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1896
