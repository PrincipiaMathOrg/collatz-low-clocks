set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2224.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2224, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2224 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2224.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2224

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










/-- Cell 0 at j = 2224: u = 0 + 2224*2 = 4448, B = 2562130, arrivals 85/134. -/
theorem cell0_arrivals :
    iter 85 2562130 = 1 ∧ iter 134 23059169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2562130 ↔ P 23059169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2562130 ≠ iter k 23059169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2224: u = 1 + 2224*4 = 8897, B = 5124754, arrivals 86/138. -/
theorem cell1_arrivals :
    iter 86 5124754 = 1 ∧ iter 138 46122785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5124754 ↔ P 46122785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 5124754 = iter 137 46122785 := by
  decide +kernel
/-- Cell 2 at j = 2224: u = 7 + 2224*8 = 17799, B = 10252306, arrivals 125/144. -/
theorem cell2_arrivals :
    iter 125 10252306 = 1 ∧ iter 144 92270753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10252306 ↔ P 92270753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10252306 ≠ iter k 92270753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2224: u = 11 + 2224*16 = 35595, B = 20502802, arrivals 80/126. -/
theorem cell3_arrivals :
    iter 80 20502802 = 1 ∧ iter 126 184525217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20502802 ↔ P 184525217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20502802 = iter 125 184525217 := by
  decide +kernel
/-- Cell 4 at j = 2224: u = 19 + 2224*32 = 71187, B = 41003794, arrivals 89/127. -/
theorem cell4_arrivals :
    iter 89 41003794 = 1 ∧ iter 127 369034145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41003794 ↔ P 369034145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 41003794 = iter 126 369034145 := by
  decide +kernel
/-- Cell 5 at j = 2224: u = 3 + 2224*64 = 142339, B = 81987346, arrivals 109/90. -/
theorem cell5_arrivals :
    iter 109 81987346 = 1 ∧ iter 90 737886113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81987346 ↔ P 737886113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81987346 ≠ iter k 737886113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2224: u = 99 + 2224*128 = 284771, B = 164028178, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 164028178 = 1 ∧ iter 83 1476253601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164028178 ↔ P 1476253601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 15587444. -/
theorem cell6_meet : iter 24 164028178 = iter 24 1476253601 := by
  decide +kernel
/-- Cell 7 at j = 2224: u = 35 + 2224*256 = 569379, B = 327962386, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 327962386 = 1 ∧ iter 160 2951661473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327962386 ↔ P 2951661473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32833271. -/
theorem cell7_meet : iter 16 327962386 = iter 16 2951661473 := by
  decide +kernel
/-- Cell 8 at j = 2224: u = 419 + 2224*512 = 1139107, B = 656125714, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 656125714 = 1 ∧ iter 169 5905131425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656125714 ↔ P 5905131425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 49264994. -/
theorem cell8_meet : iter 18 656125714 = iter 18 5905131425 := by
  decide +kernel
/-- Cell 9 at j = 2224: u = 675 + 2224*1024 = 2278051, B = 1312157458, arrivals 62/105. -/
theorem cell9_arrivals :
    iter 62 1312157458 = 1 ∧ iter 105 11809417121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1312157458 ↔ P 11809417121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1312157458 ≠ iter k 11809417121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2224: u = 163 + 2224*2048 = 4554915, B = 2623631122, arrivals 236/201. -/
theorem cell10_arrivals :
    iter 236 2623631122 = 1 ∧ iter 201 23612680097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2623631122 ↔ P 23612680097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2623631122 ≠ iter k 23612680097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2224: u = 1187 + 2224*4096 = 9110691, B = 5247758098, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 5247758098 = 1 ∧ iter 145 47229822881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5247758098 ↔ P 47229822881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 234290. -/
theorem cell11_meet : iter 62 5247758098 = iter 62 47229822881 := by
  decide +kernel
/-- Cell 12 at j = 2224: u = 7331 + 2224*8192 = 18226339, B = 10498371346, arrivals 149/165. -/
theorem cell12_arrivals :
    iter 149 10498371346 = 1 ∧ iter 165 94485342113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10498371346 ↔ P 94485342113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 10498371346 = iter 164 94485342113 := by
  decide +kernel
/-- Cell 13 at j = 2224: u = 3235 + 2224*16384 = 36441251, B = 20990160658, arrivals 266/266. -/
theorem cell13_arrivals :
    iter 266 20990160658 = 1 ∧ iter 266 188911445921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20990160658 ↔ P 188911445921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 126368066. -/
theorem cell13_meet : iter 47 20990160658 = iter 47 188911445921 := by
  decide +kernel
/-- Cell 14 at j = 2224: u = 11427 + 2224*32768 = 72887459, B = 41983176466, arrivals 175/156. -/
theorem cell14_arrivals :
    iter 175 41983176466 = 1 ∧ iter 156 377848588193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41983176466 ↔ P 377848588193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41983176466 ≠ iter k 377848588193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2224: u = 27811 + 2224*131072 = 291531939, B = 167922396946, arrivals 185/242. -/
theorem cell16_arrivals :
    iter 185 167922396946 = 1 ∧ iter 242 1511301572513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167922396946 ↔ P 1511301572513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 167922396946 ≠ iter k 1511301572513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2224: u = 224419 + 2224*262144 = 583232675, B = 335942020882, arrivals 154/243. -/
theorem cell17_arrivals :
    iter 154 335942020882 = 1 ∧ iter 243 3023478187937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335942020882 ↔ P 3023478187937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 335942020882 ≠ iter k 3023478187937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2224: u = 93347 + 2224*524288 = 1166109859, B = 671679278866, arrivals 144/271. -/
theorem cell18_arrivals :
    iter 144 671679278866 = 1 ∧ iter 271 6045113509793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671679278866 ↔ P 6045113509793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 671679278866 ≠ iter k 6045113509793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2224: u = 409824419 + 2224*452984832 = 1007848090787, B = 580520500293394, arrivals 249/230. -/
theorem cell28_arrivals :
    iter 249 580520500293394 = 1 ∧ iter 230 5224684502640545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580520500293394 ↔ P 5224684502640545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 580520500293394 ≠ iter k 5224684502640545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2224: [0, 2, 5, 9, 10, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2562130 ≠ iter k 23059169 ∧
    iter k 10252306 ≠ iter k 92270753 ∧
    iter k 81987346 ≠ iter k 737886113 ∧
    iter k 1312157458 ≠ iter k 11809417121 ∧
    iter k 2623631122 ≠ iter k 23612680097 ∧
    iter k 41983176466 ≠ iter k 377848588193 ∧
    iter k 167922396946 ≠ iter k 1511301572513 ∧
    iter k 335942020882 ≠ iter k 3023478187937 ∧
    iter k 671679278866 ≠ iter k 6045113509793 ∧
    iter k 580520500293394 ≠ iter k 5224684502640545 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2224
