set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2255.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2255, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2255 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2255.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2255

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










/-- Cell 0 at j = 2255: u = 0 + 2255*2 = 4510, B = 2597842, arrivals 142/85. -/
theorem cell0_arrivals :
    iter 142 2597842 = 1 ∧ iter 85 23380577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2597842 ↔ P 23380577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2597842 ≠ iter k 23380577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2255: u = 1 + 2255*4 = 9021, B = 5196178, arrivals 51/124. -/
theorem cell1_arrivals :
    iter 51 5196178 = 1 ∧ iter 124 46765601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5196178 ↔ P 46765601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5196178 ≠ iter k 46765601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2255: u = 7 + 2255*8 = 18047, B = 10395154, arrivals 144/120. -/
theorem cell2_arrivals :
    iter 144 10395154 = 1 ∧ iter 120 93556385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10395154 ↔ P 93556385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10395154 = iter 143 93556385 := by
  decide +kernel
/-- Cell 3 at j = 2255: u = 11 + 2255*16 = 36091, B = 20788498, arrivals 210/172. -/
theorem cell3_arrivals :
    iter 210 20788498 = 1 ∧ iter 172 187096481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20788498 ↔ P 187096481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 209, value 2. -/
theorem cell3_meet : iter 209 20788498 = iter 209 187096481 := by
  decide +kernel
/-- Cell 4 at j = 2255: u = 19 + 2255*32 = 72179, B = 41575186, arrivals 138/108. -/
theorem cell4_arrivals :
    iter 138 41575186 = 1 ∧ iter 108 374176673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41575186 ↔ P 374176673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 41575186 = iter 137 374176673 := by
  decide +kernel
/-- Cell 5 at j = 2255: u = 3 + 2255*64 = 144323, B = 83130130, arrivals 109/112. -/
theorem cell5_arrivals :
    iter 109 83130130 = 1 ∧ iter 112 748171169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83130130 ↔ P 748171169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83130130 ≠ iter k 748171169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2255: u = 99 + 2255*128 = 288739, B = 166313746, arrivals 113/148. -/
theorem cell6_arrivals :
    iter 113 166313746 = 1 ∧ iter 148 1496823713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166313746 ↔ P 1496823713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166313746 ≠ iter k 1496823713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2255: u = 35 + 2255*256 = 577315, B = 332533522, arrivals 214/214. -/
theorem cell7_arrivals :
    iter 214 332533522 = 1 ∧ iter 214 2992801697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332533522 ↔ P 2992801697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 74904527. -/
theorem cell7_meet : iter 18 332533522 = iter 18 2992801697 := by
  decide +kernel
/-- Cell 8 at j = 2255: u = 419 + 2255*512 = 1154979, B = 665267986, arrivals 112/158. -/
theorem cell8_arrivals :
    iter 112 665267986 = 1 ∧ iter 158 5987411873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665267986 ↔ P 5987411873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 665267986 = iter 157 5987411873 := by
  decide +kernel
/-- Cell 9 at j = 2255: u = 675 + 2255*1024 = 2309795, B = 1330442002, arrivals 197/216. -/
theorem cell9_arrivals :
    iter 197 1330442002 = 1 ∧ iter 216 11973978017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1330442002 ↔ P 11973978017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1330442002 ≠ iter k 11973978017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2255: u = 163 + 2255*2048 = 4618403, B = 2660200210, arrivals 144/114. -/
theorem cell10_arrivals :
    iter 144 2660200210 = 1 ∧ iter 114 23941801889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2660200210 ↔ P 23941801889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2660200210 = iter 143 23941801889 := by
  decide +kernel
/-- Cell 11 at j = 2255: u = 1187 + 2255*4096 = 9237667, B = 5320896274, arrivals 218/115. -/
theorem cell11_arrivals :
    iter 218 5320896274 = 1 ∧ iter 115 47888066465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5320896274 ↔ P 47888066465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5320896274 ≠ iter k 47888066465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2255: u = 7331 + 2255*8192 = 18480291, B = 10644647698, arrivals 130/162. -/
theorem cell12_arrivals :
    iter 130 10644647698 = 1 ∧ iter 162 95801829281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10644647698 ↔ P 95801829281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 10644647698 = iter 161 95801829281 := by
  decide +kernel
/-- Cell 13 at j = 2255: u = 3235 + 2255*16384 = 36949155, B = 21282713362, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 21282713362 = 1 ∧ iter 117 191544420257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21282713362 ↔ P 191544420257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 267239. -/
theorem cell13_meet : iter 67 21282713362 = iter 67 191544420257 := by
  decide +kernel
/-- Cell 14 at j = 2255: u = 11427 + 2255*32768 = 73903267, B = 42568281874, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 42568281874 = 1 ∧ iter 164 383114536865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42568281874 ↔ P 383114536865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 9491699. -/
theorem cell14_meet : iter 47 42568281874 = iter 47 383114536865 := by
  decide +kernel
/-- Cell 16 at j = 2255: u = 27811 + 2255*131072 = 295595171, B = 170262818578, arrivals 223/120. -/
theorem cell16_arrivals :
    iter 223 170262818578 = 1 ∧ iter 120 1532365367201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170262818578 ↔ P 1532365367201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 170262818578 ≠ iter k 1532365367201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2255: u = 224419 + 2255*262144 = 591359139, B = 340622864146, arrivals 124/186. -/
theorem cell17_arrivals :
    iter 124 340622864146 = 1 ∧ iter 186 3065605777313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340622864146 ↔ P 3065605777313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 340622864146 = iter 185 3065605777313 := by
  decide +kernel
/-- Cell 18 at j = 2255: u = 93347 + 2255*524288 = 1182362787, B = 681040965394, arrivals 225/217. -/
theorem cell18_arrivals :
    iter 225 681040965394 = 1 ∧ iter 217 6129368688545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681040965394 ↔ P 6129368688545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 681040965394 = iter 224 6129368688545 := by
  decide +kernel
/-- Cell 28 at j = 2255: u = 409824419 + 2255*452984832 = 1021890620579, B = 588608997453586, arrivals 173/257. -/
theorem cell28_arrivals :
    iter 173 588608997453586 = 1 ∧ iter 257 5297480977082273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588608997453586 ↔ P 5297480977082273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 588608997453586 = iter 256 5297480977082273 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2255: [0, 1, 5, 6, 9, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2597842 ≠ iter k 23380577 ∧
    iter k 5196178 ≠ iter k 46765601 ∧
    iter k 83130130 ≠ iter k 748171169 ∧
    iter k 166313746 ≠ iter k 1496823713 ∧
    iter k 1330442002 ≠ iter k 11973978017 ∧
    iter k 5320896274 ≠ iter k 47888066465 ∧
    iter k 170262818578 ≠ iter k 1532365367201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2255
