set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2958.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2958, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2958 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2958.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2958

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










/-- Cell 0 at j = 2958: u = 0 + 2958*2 = 5916, B = 3407698, arrivals 144/87. -/
theorem cell0_arrivals :
    iter 144 3407698 = 1 ∧ iter 87 30669281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3407698 ↔ P 30669281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3407698 ≠ iter k 30669281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2958: u = 1 + 2958*4 = 11833, B = 6815890, arrivals 88/202. -/
theorem cell1_arrivals :
    iter 88 6815890 = 1 ∧ iter 202 61343009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6815890 ↔ P 61343009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 201, value 2. -/
theorem cell1_meet : iter 201 6815890 = iter 201 61343009 := by
  decide +kernel
/-- Cell 2 at j = 2958: u = 7 + 2958*8 = 23671, B = 13634578, arrivals 89/165. -/
theorem cell2_arrivals :
    iter 89 13634578 = 1 ∧ iter 165 122711201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13634578 ↔ P 122711201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13634578 = iter 164 122711201 := by
  decide +kernel
/-- Cell 3 at j = 2958: u = 11 + 2958*16 = 47339, B = 27267346, arrivals 120/193. -/
theorem cell3_arrivals :
    iter 120 27267346 = 1 ∧ iter 193 245406113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27267346 ↔ P 245406113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27267346 ≠ iter k 245406113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2958: u = 19 + 2958*32 = 94675, B = 54532882, arrivals 121/213. -/
theorem cell4_arrivals :
    iter 121 54532882 = 1 ∧ iter 213 490795937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54532882 ↔ P 490795937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 212, value 2. -/
theorem cell4_meet : iter 212 54532882 = iter 212 490795937 := by
  decide +kernel
/-- Cell 5 at j = 2958: u = 3 + 2958*64 = 189315, B = 109045522, arrivals 84/214. -/
theorem cell5_arrivals :
    iter 84 109045522 = 1 ∧ iter 214 981409697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109045522 ↔ P 981409697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 109045522 = iter 213 981409697 := by
  decide +kernel
/-- Cell 6 at j = 2958: u = 99 + 2958*128 = 378723, B = 218144530, arrivals 93/169. -/
theorem cell6_arrivals :
    iter 93 218144530 = 1 ∧ iter 169 1963300769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218144530 ↔ P 1963300769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 218144530 = iter 168 1963300769 := by
  decide +kernel
/-- Cell 7 at j = 2958: u = 35 + 2958*256 = 757283, B = 436195090, arrivals 132/208. -/
theorem cell7_arrivals :
    iter 132 436195090 = 1 ∧ iter 208 3925755809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436195090 ↔ P 3925755809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 207, value 2. -/
theorem cell7_meet : iter 207 436195090 = iter 207 3925755809 := by
  decide +kernel
/-- Cell 8 at j = 2958: u = 419 + 2958*512 = 1514915, B = 872591122, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 872591122 = 1 ∧ iter 152 7853320097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872591122 ↔ P 7853320097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 98277347. -/
theorem cell8_meet : iter 19 872591122 = iter 19 7853320097 := by
  decide +kernel
/-- Cell 9 at j = 2958: u = 675 + 2958*1024 = 3029667, B = 1745088274, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1745088274 = 1 ∧ iter 172 15705794465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1745088274 ↔ P 15705794465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 69961259. -/
theorem cell9_meet : iter 30 1745088274 = iter 30 15705794465 := by
  decide +kernel
/-- Cell 10 at j = 2958: u = 163 + 2958*2048 = 6058147, B = 3489492754, arrivals 211/219. -/
theorem cell10_arrivals :
    iter 211 3489492754 = 1 ∧ iter 219 31405434785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3489492754 ↔ P 31405434785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3489492754 = iter 218 31405434785 := by
  decide +kernel
/-- Cell 11 at j = 2958: u = 1187 + 2958*4096 = 12117155, B = 6979481362, arrivals 220/136. -/
theorem cell11_arrivals :
    iter 220 6979481362 = 1 ∧ iter 136 62815332257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6979481362 ↔ P 62815332257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 6979481362 = iter 219 62815332257 := by
  decide +kernel
/-- Cell 12 at j = 2958: u = 7331 + 2958*8192 = 24239267, B = 13961817874, arrivals 99/175. -/
theorem cell12_arrivals :
    iter 99 13961817874 = 1 ∧ iter 175 125656360865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13961817874 ↔ P 125656360865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13961817874 = iter 174 125656360865 := by
  decide +kernel
/-- Cell 13 at j = 2958: u = 3235 + 2958*16384 = 48467107, B = 27917053714, arrivals 168/184. -/
theorem cell13_arrivals :
    iter 168 27917053714 = 1 ∧ iter 184 251253483425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27917053714 ↔ P 251253483425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 27917053714 = iter 183 251253483425 := by
  decide +kernel
/-- Cell 14 at j = 2958: u = 11427 + 2958*32768 = 96939171, B = 55836962578, arrivals 139/223. -/
theorem cell14_arrivals :
    iter 139 55836962578 = 1 ∧ iter 223 502532663201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55836962578 ↔ P 502532663201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 55836962578 = iter 222 502532663201 := by
  decide +kernel
/-- Cell 16 at j = 2958: u = 27811 + 2958*131072 = 387738787, B = 223337541394, arrivals 106/179. -/
theorem cell16_arrivals :
    iter 106 223337541394 = 1 ∧ iter 179 2010037872545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223337541394 ↔ P 2010037872545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 223337541394 ≠ iter k 2010037872545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2958: u = 224419 + 2958*262144 = 775646371, B = 446772309778, arrivals 104/156. -/
theorem cell17_arrivals :
    iter 104 446772309778 = 1 ∧ iter 156 4020950788001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446772309778 ↔ P 4020950788001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 446772309778 = iter 155 4020950788001 := by
  decide +kernel
/-- Cell 18 at j = 2958: u = 93347 + 2958*524288 = 1550937251, B = 893339856658, arrivals 143/157. -/
theorem cell18_arrivals :
    iter 143 893339856658 = 1 ∧ iter 157 8040058709921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893339856658 ↔ P 8040058709921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 893339856658 = iter 156 8040058709921 := by
  decide +kernel
/-- Cell 28 at j = 2958: u = 409824419 + 2958*452984832 = 1340338957475, B = 772035239505682, arrivals 194/167. -/
theorem cell28_arrivals :
    iter 194 772035239505682 = 1 ∧ iter 167 6948317155551137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772035239505682 ↔ P 6948317155551137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 772035239505682 ≠ iter k 6948317155551137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2958: [0, 3, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3407698 ≠ iter k 30669281 ∧
    iter k 27267346 ≠ iter k 245406113 ∧
    iter k 223337541394 ≠ iter k 2010037872545 ∧
    iter k 772035239505682 ≠ iter k 6948317155551137 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2958
