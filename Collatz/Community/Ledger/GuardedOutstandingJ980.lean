set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 980.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 980, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 980 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 980.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ980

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










/-- Cell 0 at j = 980: u = 0 + 980*2 = 1960, B = 1129042, arrivals 60/60. -/
theorem cell0_arrivals :
    iter 60 1129042 = 1 ∧ iter 60 10161377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129042 ↔ P 10161377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 1415. -/
theorem cell0_meet : iter 35 1129042 = iter 35 10161377 := by
  decide +kernel
/-- Cell 1 at j = 980: u = 1 + 980*4 = 3921, B = 2258578, arrivals 99/107. -/
theorem cell1_arrivals :
    iter 99 2258578 = 1 ∧ iter 107 20327201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2258578 ↔ P 20327201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 2258578 = iter 106 20327201 := by
  decide +kernel
/-- Cell 2 at j = 980: u = 7 + 980*8 = 7847, B = 4519954, arrivals 165/287. -/
theorem cell2_arrivals :
    iter 165 4519954 = 1 ∧ iter 287 40679585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4519954 ↔ P 40679585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 286, value 2. -/
theorem cell2_meet : iter 286 4519954 = iter 286 40679585 := by
  decide +kernel
/-- Cell 3 at j = 980: u = 11 + 980*16 = 15691, B = 9038098, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 9038098 = 1 ∧ iter 109 81342881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9038098 ↔ P 81342881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 7166. -/
theorem cell3_meet : iter 42 9038098 = iter 42 81342881 := by
  decide +kernel
/-- Cell 4 at j = 980: u = 19 + 980*32 = 31379, B = 18074386, arrivals 48/110. -/
theorem cell4_arrivals :
    iter 48 18074386 = 1 ∧ iter 110 162669473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18074386 ↔ P 162669473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 18074386 = iter 109 162669473 := by
  decide +kernel
/-- Cell 5 at j = 980: u = 3 + 980*64 = 62723, B = 36128530, arrivals 160/111. -/
theorem cell5_arrivals :
    iter 160 36128530 = 1 ∧ iter 111 325156769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36128530 ↔ P 325156769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36128530 ≠ iter k 325156769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 980: u = 99 + 980*128 = 125539, B = 72310546, arrivals 93/150. -/
theorem cell6_arrivals :
    iter 93 72310546 = 1 ∧ iter 150 650794913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72310546 ↔ P 650794913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 72310546 ≠ iter k 650794913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 980: u = 35 + 980*256 = 250915, B = 144527122, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 144527122 = 1 ∧ iter 124 1300744097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144527122 ↔ P 1300744097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14469032. -/
theorem cell7_meet : iter 16 144527122 = iter 16 1300744097 := by
  decide +kernel
/-- Cell 8 at j = 980: u = 419 + 980*512 = 502179, B = 289255186, arrivals 152/114. -/
theorem cell8_arrivals :
    iter 152 289255186 = 1 ∧ iter 114 2603296673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289255186 ↔ P 2603296673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 289255186 = iter 151 2603296673 := by
  decide +kernel
/-- Cell 9 at j = 980: u = 675 + 980*1024 = 1004195, B = 578416402, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 578416402 = 1 ∧ iter 172 5205747617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578416402 ↔ P 5205747617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 9286049. -/
theorem cell9_meet : iter 44 578416402 = iter 44 5205747617 := by
  decide +kernel
/-- Cell 10 at j = 980: u = 163 + 980*2048 = 2007203, B = 1156149010, arrivals 135/100. -/
theorem cell10_arrivals :
    iter 135 1156149010 = 1 ∧ iter 100 10405341089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156149010 ↔ P 10405341089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1156149010 ≠ iter k 10405341089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 980: u = 1187 + 980*4096 = 4015267, B = 2312793874, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 2312793874 = 1 ∧ iter 109 20815144865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2312793874 ↔ P 20815144865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 458399. -/
theorem cell11_meet : iter 44 2312793874 = iter 44 20815144865 := by
  decide +kernel
/-- Cell 12 at j = 980: u = 7331 + 980*8192 = 8035491, B = 4628442898, arrivals 118/175. -/
theorem cell12_arrivals :
    iter 118 4628442898 = 1 ∧ iter 175 41655986081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4628442898 ↔ P 41655986081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4628442898 ≠ iter k 41655986081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 980: u = 3235 + 980*16384 = 16059555, B = 9250303762, arrivals 119/168. -/
theorem cell13_arrivals :
    iter 119 9250303762 = 1 ∧ iter 168 83252733857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9250303762 ↔ P 83252733857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9250303762 ≠ iter k 83252733857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 980: u = 11427 + 980*32768 = 32124067, B = 18503462674, arrivals 196/242. -/
theorem cell14_arrivals :
    iter 196 18503462674 = 1 ∧ iter 242 166531164065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18503462674 ↔ P 166531164065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 18503462674 = iter 241 166531164065 := by
  decide +kernel
/-- Cell 16 at j = 980: u = 27811 + 980*131072 = 128478371, B = 74003541778, arrivals 179/106. -/
theorem cell16_arrivals :
    iter 179 74003541778 = 1 ∧ iter 106 666031876001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74003541778 ↔ P 666031876001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 74003541778 ≠ iter k 666031876001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 980: u = 224419 + 980*262144 = 257125539, B = 148104310546, arrivals 161/115. -/
theorem cell17_arrivals :
    iter 161 148104310546 = 1 ∧ iter 115 1332938794913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148104310546 ↔ P 1332938794913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 148104310546 = iter 160 1332938794913 := by
  decide +kernel
/-- Cell 18 at j = 980: u = 93347 + 980*524288 = 513895587, B = 296003858194, arrivals 246/124. -/
theorem cell18_arrivals :
    iter 246 296003858194 = 1 ∧ iter 124 2664034723745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296003858194 ↔ P 2664034723745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 296003858194 = iter 245 2664034723745 := by
  decide +kernel
/-- Cell 28 at j = 980: u = 409824419 + 980*452984832 = 444334959779, B = 255936936832786, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 255936936832786 = 1 ∧ iter 167 2303432431495073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255936936832786 ↔ P 2303432431495073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 8134642100. -/
theorem cell28_meet : iter 72 255936936832786 = iter 72 2303432431495073 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 980: [5, 6, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36128530 ≠ iter k 325156769 ∧
    iter k 72310546 ≠ iter k 650794913 ∧
    iter k 1156149010 ≠ iter k 10405341089 ∧
    iter k 4628442898 ≠ iter k 41655986081 ∧
    iter k 9250303762 ≠ iter k 83252733857 ∧
    iter k 74003541778 ≠ iter k 666031876001 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ980
