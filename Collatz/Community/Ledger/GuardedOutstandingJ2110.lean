set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2110.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2110, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2110 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2110.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2110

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










/-- Cell 0 at j = 2110: u = 0 + 2110*2 = 4220, B = 2430802, arrivals 134/115. -/
theorem cell0_arrivals :
    iter 134 2430802 = 1 ∧ iter 115 21877217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2430802 ↔ P 21877217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2430802 ≠ iter k 21877217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2110: u = 1 + 2110*4 = 8441, B = 4862098, arrivals 116/70. -/
theorem cell1_arrivals :
    iter 116 4862098 = 1 ∧ iter 70 43758881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4862098 ↔ P 43758881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4862098 = iter 115 43758881 := by
  decide +kernel
/-- Cell 2 at j = 2110: u = 7 + 2110*8 = 16887, B = 9726994, arrivals 128/117. -/
theorem cell2_arrivals :
    iter 128 9726994 = 1 ∧ iter 117 87542945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9726994 ↔ P 87542945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9726994 ≠ iter k 87542945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2110: u = 11 + 2110*16 = 33771, B = 19452178, arrivals 118/148. -/
theorem cell3_arrivals :
    iter 118 19452178 = 1 ∧ iter 148 175069601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19452178 ↔ P 175069601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 19452178 = iter 147 175069601 := by
  decide +kernel
/-- Cell 4 at j = 2110: u = 19 + 2110*32 = 67539, B = 38902546, arrivals 65/138. -/
theorem cell4_arrivals :
    iter 65 38902546 = 1 ∧ iter 138 350122913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38902546 ↔ P 350122913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38902546 ≠ iter k 350122913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2110: u = 3 + 2110*64 = 135043, B = 77784850, arrivals 120/139. -/
theorem cell5_arrivals :
    iter 120 77784850 = 1 ∧ iter 139 700063649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77784850 ↔ P 700063649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77784850 ≠ iter k 700063649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2110: u = 99 + 2110*128 = 270179, B = 155623186, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 155623186 = 1 ∧ iter 121 1400608673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155623186 ↔ P 1400608673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 12477989. -/
theorem cell6_meet : iter 29 155623186 = iter 29 1400608673 := by
  decide +kernel
/-- Cell 7 at j = 2110: u = 35 + 2110*256 = 540195, B = 311152402, arrivals 133/68. -/
theorem cell7_arrivals :
    iter 133 311152402 = 1 ∧ iter 68 2800371617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311152402 ↔ P 2800371617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 311152402 ≠ iter k 2800371617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2110: u = 419 + 2110*512 = 1080739, B = 622505746, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 622505746 = 1 ∧ iter 153 5602551713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622505746 ↔ P 5602551713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 70110974. -/
theorem cell8_meet : iter 19 622505746 = iter 19 5602551713 := by
  decide +kernel
/-- Cell 9 at j = 2110: u = 675 + 2110*1024 = 2161315, B = 1244917522, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1244917522 = 1 ∧ iter 162 11204257697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244917522 ↔ P 11204257697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 9993116. -/
theorem cell9_meet : iter 45 1244917522 = iter 45 11204257697 := by
  decide +kernel
/-- Cell 10 at j = 2110: u = 163 + 2110*2048 = 4321443, B = 2489151250, arrivals 144/144. -/
theorem cell10_arrivals :
    iter 144 2489151250 = 1 ∧ iter 144 22402361249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2489151250 ↔ P 22402361249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 20. -/
theorem cell10_meet : iter 138 2489151250 = iter 138 22402361249 := by
  decide +kernel
/-- Cell 11 at j = 2110: u = 1187 + 2110*4096 = 8643747, B = 4978798354, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4978798354 = 1 ∧ iter 156 44809185185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4978798354 ↔ P 44809185185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 33266990. -/
theorem cell11_meet : iter 31 4978798354 = iter 31 44809185185 := by
  decide +kernel
/-- Cell 12 at j = 2110: u = 7331 + 2110*8192 = 17292451, B = 9960451858, arrivals 157/89. -/
theorem cell12_arrivals :
    iter 157 9960451858 = 1 ∧ iter 89 89644066721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9960451858 ↔ P 89644066721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 9960451858 = iter 156 89644066721 := by
  decide +kernel
/-- Cell 13 at j = 2110: u = 3235 + 2110*16384 = 34573475, B = 19914321682, arrivals 158/147. -/
theorem cell13_arrivals :
    iter 158 19914321682 = 1 ∧ iter 147 179228895137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19914321682 ↔ P 179228895137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19914321682 ≠ iter k 179228895137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2110: u = 11427 + 2110*32768 = 69151907, B = 39831498514, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 39831498514 = 1 ∧ iter 148 358483486625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39831498514 ↔ P 358483486625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 142, value 20. -/
theorem cell14_meet : iter 142 39831498514 = iter 142 358483486625 := by
  decide +kernel
/-- Cell 16 at j = 2110: u = 27811 + 2110*131072 = 276589731, B = 159315685138, arrivals 161/150. -/
theorem cell16_arrivals :
    iter 161 159315685138 = 1 ∧ iter 150 1433841166241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159315685138 ↔ P 1433841166241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 159315685138 ≠ iter k 1433841166241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2110: u = 224419 + 2110*262144 = 553348259, B = 318728597266, arrivals 105/262. -/
theorem cell17_arrivals :
    iter 105 318728597266 = 1 ∧ iter 262 2868557375393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318728597266 ↔ P 2868557375393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 318728597266 ≠ iter k 2868557375393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2110: u = 93347 + 2110*524288 = 1106341027, B = 637252431634, arrivals 133/163. -/
theorem cell18_arrivals :
    iter 133 637252431634 = 1 ∧ iter 163 5735271884705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637252431634 ↔ P 5735271884705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 637252431634 = iter 162 5735271884705 := by
  decide +kernel
/-- Cell 28 at j = 2110: u = 409824419 + 2110*452984832 = 956207819939, B = 550775704284946, arrivals 141/206. -/
theorem cell28_arrivals :
    iter 141 550775704284946 = 1 ∧ iter 206 4956981338564513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550775704284946 ↔ P 4956981338564513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 550775704284946 ≠ iter k 4956981338564513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2110: [0, 2, 4, 5, 7, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2430802 ≠ iter k 21877217 ∧
    iter k 9726994 ≠ iter k 87542945 ∧
    iter k 38902546 ≠ iter k 350122913 ∧
    iter k 77784850 ≠ iter k 700063649 ∧
    iter k 311152402 ≠ iter k 2800371617 ∧
    iter k 19914321682 ≠ iter k 179228895137 ∧
    iter k 159315685138 ≠ iter k 1433841166241 ∧
    iter k 318728597266 ≠ iter k 2868557375393 ∧
    iter k 550775704284946 ≠ iter k 4956981338564513 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2110
