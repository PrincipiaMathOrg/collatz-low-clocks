set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 130.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 130, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 130 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 130.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ130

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










/-- Cell 0 at j = 130: u = 0 + 130*2 = 260, B = 149842, arrivals 76/60. -/
theorem cell0_arrivals :
    iter 76 149842 = 1 ∧ iter 60 1348577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149842 ↔ P 1348577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 2. -/
theorem cell0_meet : iter 75 149842 = iter 75 1348577 := by
  decide +kernel
/-- Cell 1 at j = 130: u = 1 + 130*4 = 521, B = 300178, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 300178 = 1 ∧ iter 77 2701601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300178 ↔ P 2701601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 11270. -/
theorem cell1_meet : iter 19 300178 = iter 19 2701601 := by
  decide +kernel
/-- Cell 2 at j = 130: u = 7 + 130*8 = 1047, B = 603154, arrivals 94/132. -/
theorem cell2_arrivals :
    iter 94 603154 = 1 ∧ iter 132 5428385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603154 ↔ P 5428385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 603154 = iter 131 5428385 := by
  decide +kernel
/-- Cell 3 at j = 130: u = 11 + 130*16 = 2091, B = 1204498, arrivals 95/63. -/
theorem cell3_arrivals :
    iter 95 1204498 = 1 ∧ iter 63 10840481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204498 ↔ P 10840481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 1204498 = iter 94 10840481 := by
  decide +kernel
/-- Cell 4 at j = 130: u = 19 + 130*32 = 4179, B = 2407186, arrivals 64/153. -/
theorem cell4_arrivals :
    iter 64 2407186 = 1 ∧ iter 153 21664673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2407186 ↔ P 21664673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2407186 ≠ iter k 21664673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 130: u = 3 + 130*64 = 8323, B = 4794130, arrivals 65/65. -/
theorem cell5_arrivals :
    iter 65 4794130 = 1 ∧ iter 65 43147169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4794130 ↔ P 43147169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 452. -/
theorem cell5_meet : iter 53 4794130 = iter 53 43147169 := by
  decide +kernel
/-- Cell 6 at j = 130: u = 99 + 130*128 = 16739, B = 9641746, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 9641746 = 1 ∧ iter 90 86775713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9641746 ↔ P 86775713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 1640. -/
theorem cell6_meet : iter 68 9641746 = iter 68 86775713 := by
  decide +kernel
/-- Cell 7 at j = 130: u = 35 + 130*256 = 33315, B = 19189522, arrivals 99/137. -/
theorem cell7_arrivals :
    iter 99 19189522 = 1 ∧ iter 137 172705697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19189522 ↔ P 172705697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 19189522 = iter 136 172705697 := by
  decide +kernel
/-- Cell 8 at j = 130: u = 419 + 130*512 = 66979, B = 38579986, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 38579986 = 1 ∧ iter 138 347219873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38579986 ↔ P 347219873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 1175843. -/
theorem cell8_meet : iter 51 38579986 = iter 51 347219873 := by
  decide +kernel
/-- Cell 9 at j = 130: u = 675 + 130*1024 = 133795, B = 77066002, arrivals 74/158. -/
theorem cell9_arrivals :
    iter 74 77066002 = 1 ∧ iter 158 693594017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77066002 ↔ P 693594017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 77066002 = iter 157 693594017 := by
  decide +kernel
/-- Cell 10 at j = 130: u = 163 + 130*2048 = 266403, B = 153448210, arrivals 102/113. -/
theorem cell10_arrivals :
    iter 102 153448210 = 1 ∧ iter 113 1381033889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153448210 ↔ P 1381033889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 153448210 ≠ iter k 1381033889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 130: u = 1187 + 130*4096 = 533667, B = 307392274, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 307392274 = 1 ∧ iter 179 2766530465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307392274 ↔ P 2766530465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 462653. -/
theorem cell11_meet : iter 49 307392274 = iter 49 2766530465 := by
  decide +kernel
/-- Cell 12 at j = 130: u = 7331 + 130*8192 = 1072291, B = 617639698, arrivals 104/142. -/
theorem cell12_arrivals :
    iter 104 617639698 = 1 ∧ iter 142 5558757281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617639698 ↔ P 5558757281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 617639698 = iter 141 5558757281 := by
  decide +kernel
/-- Cell 13 at j = 130: u = 3235 + 130*16384 = 2133155, B = 1228697362, arrivals 116/157. -/
theorem cell13_arrivals :
    iter 116 1228697362 = 1 ∧ iter 157 11058276257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228697362 ↔ P 11058276257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1228697362 ≠ iter k 11058276257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 130: u = 11427 + 130*32768 = 4271267, B = 2460249874, arrivals 163/144. -/
theorem cell14_arrivals :
    iter 163 2460249874 = 1 ∧ iter 144 22142248865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2460249874 ↔ P 22142248865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2460249874 ≠ iter k 22142248865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 130: u = 27811 + 130*131072 = 17067171, B = 9830690578, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 9830690578 = 1 ∧ iter 111 88476215201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9830690578 ↔ P 88476215201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 14596895. -/
theorem cell16_meet : iter 30 9830690578 = iter 30 88476215201 := by
  decide +kernel
/-- Cell 17 at j = 130: u = 224419 + 130*262144 = 34303139, B = 19758608146, arrivals 166/231. -/
theorem cell17_arrivals :
    iter 166 19758608146 = 1 ∧ iter 231 177827473313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19758608146 ↔ P 177827473313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 19758608146 ≠ iter k 177827473313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 130: u = 93347 + 130*524288 = 68250787, B = 39312453394, arrivals 289/178. -/
theorem cell18_arrivals :
    iter 289 39312453394 = 1 ∧ iter 178 353812080545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39312453394 ↔ P 353812080545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 39312453394 ≠ iter k 353812080545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 130: u = 409824419 + 130*452984832 = 59297852579, B = 34155563085586, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 34155563085586 = 1 ∧ iter 237 307400067770273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34155563085586 ↔ P 307400067770273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 3503. -/
theorem cell28_meet : iter 179 34155563085586 = iter 179 307400067770273 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 130: [4, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2407186 ≠ iter k 21664673 ∧
    iter k 153448210 ≠ iter k 1381033889 ∧
    iter k 1228697362 ≠ iter k 11058276257 ∧
    iter k 2460249874 ≠ iter k 22142248865 ∧
    iter k 19758608146 ≠ iter k 177827473313 ∧
    iter k 39312453394 ≠ iter k 353812080545 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ130
