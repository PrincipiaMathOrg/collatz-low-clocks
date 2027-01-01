set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1305.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1305, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1305 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1305.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1305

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










/-- Cell 0 at j = 1305: u = 0 + 1305*2 = 2610, B = 1503442, arrivals 92/203. -/
theorem cell0_arrivals :
    iter 92 1503442 = 1 ∧ iter 203 13530977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1503442 ↔ P 13530977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1503442 ≠ iter k 13530977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1305: u = 1 + 1305*4 = 5221, B = 3007378, arrivals 120/77. -/
theorem cell1_arrivals :
    iter 120 3007378 = 1 ∧ iter 77 27066401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3007378 ↔ P 27066401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3007378 ≠ iter k 27066401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1305: u = 7 + 1305*8 = 10447, B = 6017554, arrivals 94/159. -/
theorem cell2_arrivals :
    iter 94 6017554 = 1 ∧ iter 159 54157985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6017554 ↔ P 54157985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6017554 ≠ iter k 54157985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1305: u = 11 + 1305*16 = 20891, B = 12033298, arrivals 95/79. -/
theorem cell3_arrivals :
    iter 95 12033298 = 1 ∧ iter 79 108299681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12033298 ↔ P 108299681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 12033298 = iter 94 108299681 := by
  decide +kernel
/-- Cell 4 at j = 1305: u = 19 + 1305*32 = 41779, B = 24064786, arrivals 80/123. -/
theorem cell4_arrivals :
    iter 80 24064786 = 1 ∧ iter 123 216583073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24064786 ↔ P 216583073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24064786 ≠ iter k 216583073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1305: u = 3 + 1305*64 = 83523, B = 48109330, arrivals 151/113. -/
theorem cell5_arrivals :
    iter 151 48109330 = 1 ∧ iter 113 432983969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48109330 ↔ P 432983969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 48109330 = iter 150 432983969 := by
  decide +kernel
/-- Cell 6 at j = 1305: u = 99 + 1305*128 = 167139, B = 96272146, arrivals 82/114. -/
theorem cell6_arrivals :
    iter 82 96272146 = 1 ∧ iter 114 866449313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96272146 ↔ P 866449313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 96272146 = iter 113 866449313 := by
  decide +kernel
/-- Cell 7 at j = 1305: u = 35 + 1305*256 = 334115, B = 192450322, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 192450322 = 1 ∧ iter 172 1732052897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192450322 ↔ P 1732052897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 28900145. -/
theorem cell7_meet : iter 17 192450322 = iter 17 1732052897 := by
  decide +kernel
/-- Cell 8 at j = 1305: u = 419 + 1305*512 = 668579, B = 385101586, arrivals 116/127. -/
theorem cell8_arrivals :
    iter 116 385101586 = 1 ∧ iter 127 3465914273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385101586 ↔ P 3465914273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 385101586 ≠ iter k 3465914273 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1305: u = 675 + 1305*1024 = 1336995, B = 770109202, arrivals 128/85. -/
theorem cell9_arrivals :
    iter 128 770109202 = 1 ∧ iter 85 6930982817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770109202 ↔ P 6930982817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 770109202 ≠ iter k 6930982817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1305: u = 163 + 1305*2048 = 2672803, B = 1539534610, arrivals 72/156. -/
theorem cell10_arrivals :
    iter 72 1539534610 = 1 ∧ iter 156 13855811489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1539534610 ↔ P 13855811489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1539534610 = iter 155 13855811489 := by
  decide +kernel
/-- Cell 11 at j = 1305: u = 1187 + 1305*4096 = 5346467, B = 3079565074, arrivals 187/87. -/
theorem cell11_arrivals :
    iter 187 3079565074 = 1 ∧ iter 87 27716085665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3079565074 ↔ P 27716085665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 3079565074 = iter 186 27716085665 := by
  decide +kernel
/-- Cell 12 at j = 1305: u = 7331 + 1305*8192 = 10697891, B = 6161985298, arrivals 120/253. -/
theorem cell12_arrivals :
    iter 120 6161985298 = 1 ∧ iter 253 55457867681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6161985298 ↔ P 55457867681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6161985298 ≠ iter k 55457867681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1305: u = 3235 + 1305*16384 = 21384355, B = 12317388562, arrivals 89/178. -/
theorem cell13_arrivals :
    iter 89 12317388562 = 1 ∧ iter 178 110856497057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12317388562 ↔ P 110856497057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12317388562 ≠ iter k 110856497057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1305: u = 11427 + 1305*32768 = 42773667, B = 24637632274, arrivals 152/122. -/
theorem cell14_arrivals :
    iter 152 24637632274 = 1 ∧ iter 122 221738690465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24637632274 ↔ P 221738690465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 24637632274 = iter 151 221738690465 := by
  decide +kernel
/-- Cell 16 at j = 1305: u = 27811 + 1305*131072 = 171076771, B = 98540220178, arrivals 200/265. -/
theorem cell16_arrivals :
    iter 200 98540220178 = 1 ∧ iter 265 886861981601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98540220178 ↔ P 886861981601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 98540220178 ≠ iter k 886861981601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1305: u = 224419 + 1305*262144 = 342322339, B = 197177667346, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 197177667346 = 1 ∧ iter 182 1774599006113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197177667346 ↔ P 1774599006113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 58621142. -/
theorem cell17_meet : iter 45 197177667346 = iter 45 1774599006113 := by
  decide +kernel
/-- Cell 18 at j = 1305: u = 93347 + 1305*524288 = 684289187, B = 394150571794, arrivals 126/267. -/
theorem cell18_arrivals :
    iter 126 394150571794 = 1 ∧ iter 267 3547355146145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394150571794 ↔ P 3547355146145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 394150571794 ≠ iter k 3547355146145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1305: u = 409824419 + 1305*452984832 = 591555030179, B = 340735697383186, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 340735697383186 = 1 ∧ iter 199 3066621276448673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340735697383186 ↔ P 3066621276448673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 71147003231. -/
theorem cell28_meet : iter 36 340735697383186 = iter 36 3066621276448673 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1305: [0, 1, 2, 4, 8, 9, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1503442 ≠ iter k 13530977 ∧
    iter k 3007378 ≠ iter k 27066401 ∧
    iter k 6017554 ≠ iter k 54157985 ∧
    iter k 24064786 ≠ iter k 216583073 ∧
    iter k 385101586 ≠ iter k 3465914273 ∧
    iter k 770109202 ≠ iter k 6930982817 ∧
    iter k 6161985298 ≠ iter k 55457867681 ∧
    iter k 12317388562 ≠ iter k 110856497057 ∧
    iter k 98540220178 ≠ iter k 886861981601 ∧
    iter k 394150571794 ≠ iter k 3547355146145 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1305
