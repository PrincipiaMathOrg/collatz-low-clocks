set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3927.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3927, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3927 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3927.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3927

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










/-- Cell 0 at j = 3927: u = 0 + 3927*2 = 7854, B = 4523986, arrivals 81/149. -/
theorem cell0_arrivals :
    iter 81 4523986 = 1 ∧ iter 149 40715873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4523986 ↔ P 40715873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4523986 = iter 148 40715873 := by
  decide +kernel
/-- Cell 1 at j = 3927: u = 1 + 3927*4 = 15709, B = 9048466, arrivals 147/166. -/
theorem cell1_arrivals :
    iter 147 9048466 = 1 ∧ iter 166 81436193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9048466 ↔ P 81436193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9048466 ≠ iter k 81436193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3927: u = 7 + 3927*8 = 31423, B = 18099730, arrivals 94/102. -/
theorem cell2_arrivals :
    iter 94 18099730 = 1 ∧ iter 102 162897569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18099730 ↔ P 162897569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 18099730 = iter 101 162897569 := by
  decide +kernel
/-- Cell 3 at j = 3927: u = 11 + 3927*16 = 62843, B = 36197650, arrivals 149/114. -/
theorem cell3_arrivals :
    iter 149 36197650 = 1 ∧ iter 114 325778849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36197650 ↔ P 325778849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36197650 ≠ iter k 325778849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3927: u = 19 + 3927*32 = 125683, B = 72393490, arrivals 112/115. -/
theorem cell4_arrivals :
    iter 112 72393490 = 1 ∧ iter 115 651541409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72393490 ↔ P 651541409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72393490 ≠ iter k 651541409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3927: u = 3 + 3927*64 = 251331, B = 144766738, arrivals 124/113. -/
theorem cell5_arrivals :
    iter 124 144766738 = 1 ∧ iter 113 1302900641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144766738 ↔ P 1302900641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144766738 ≠ iter k 1302900641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3927: u = 99 + 3927*128 = 502755, B = 289586962, arrivals 171/98. -/
theorem cell6_arrivals :
    iter 171 289586962 = 1 ∧ iter 98 2606282657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289586962 ↔ P 2606282657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289586962 ≠ iter k 2606282657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3927: u = 35 + 3927*256 = 1005347, B = 579079954, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 579079954 = 1 ∧ iter 88 5211719585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579079954 ↔ P 5211719585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 1377290. -/
theorem cell7_meet : iter 42 579079954 = iter 42 5211719585 := by
  decide +kernel
/-- Cell 8 at j = 3927: u = 419 + 3927*512 = 2011043, B = 1158360850, arrivals 127/157. -/
theorem cell8_arrivals :
    iter 127 1158360850 = 1 ∧ iter 157 10425247649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158360850 ↔ P 10425247649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1158360850 = iter 156 10425247649 := by
  decide +kernel
/-- Cell 9 at j = 3927: u = 675 + 3927*1024 = 4021923, B = 2316627730, arrivals 117/101. -/
theorem cell9_arrivals :
    iter 117 2316627730 = 1 ∧ iter 101 20849649569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2316627730 ↔ P 20849649569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 116, value 2. -/
theorem cell9_meet : iter 116 2316627730 = iter 116 20849649569 := by
  decide +kernel
/-- Cell 10 at j = 3927: u = 163 + 3927*2048 = 8042659, B = 4632571666, arrivals 183/175. -/
theorem cell10_arrivals :
    iter 183 4632571666 = 1 ∧ iter 175 41693144993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4632571666 ↔ P 41693144993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4632571666 = iter 182 41693144993 := by
  decide +kernel
/-- Cell 11 at j = 3927: u = 1187 + 3927*4096 = 16086179, B = 9265639186, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9265639186 = 1 ∧ iter 176 83390752673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9265639186 ↔ P 83390752673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 19588871. -/
theorem cell11_meet : iter 39 9265639186 = iter 39 83390752673 := by
  decide +kernel
/-- Cell 12 at j = 3927: u = 7331 + 3927*8192 = 32177315, B = 18534133522, arrivals 158/123. -/
theorem cell12_arrivals :
    iter 158 18534133522 = 1 ∧ iter 123 166807201697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18534133522 ↔ P 166807201697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18534133522 ≠ iter k 166807201697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3927: u = 3235 + 3927*16384 = 64343203, B = 37061685010, arrivals 235/159. -/
theorem cell13_arrivals :
    iter 235 37061685010 = 1 ∧ iter 159 333555165089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37061685010 ↔ P 333555165089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 37061685010 = iter 234 333555165089 := by
  decide +kernel
/-- Cell 14 at j = 3927: u = 11427 + 3927*32768 = 128691363, B = 74126225170, arrivals 152/179. -/
theorem cell14_arrivals :
    iter 152 74126225170 = 1 ∧ iter 179 667136026529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74126225170 ↔ P 667136026529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74126225170 ≠ iter k 667136026529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3927: u = 27811 + 3927*131072 = 514747555, B = 296494591762, arrivals 124/181. -/
theorem cell16_arrivals :
    iter 124 296494591762 = 1 ∧ iter 181 2668451325857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296494591762 ↔ P 2668451325857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 296494591762 ≠ iter k 2668451325857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3927: u = 224419 + 3927*262144 = 1029663907, B = 593086410514, arrivals 163/285. -/
theorem cell17_arrivals :
    iter 163 593086410514 = 1 ∧ iter 285 5337777694625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593086410514 ↔ P 5337777694625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 284, value 2. -/
theorem cell17_meet : iter 284 593086410514 = iter 284 5337777694625 := by
  decide +kernel
/-- Cell 18 at j = 3927: u = 93347 + 3927*524288 = 2058972323, B = 1185968058130, arrivals 175/229. -/
theorem cell18_arrivals :
    iter 175 1185968058130 = 1 ∧ iter 229 10673712523169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185968058130 ↔ P 10673712523169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 1185968058130 = iter 228 10673712523169 := by
  decide +kernel
/-- Cell 28 at j = 3927: u = 409824419 + 3927*452984832 = 1779281259683, B = 1024866005577490, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 1024866005577490 = 1 ∧ iter 199 9223794050197409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024866005577490 ↔ P 9223794050197409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 361118590301. -/
theorem cell28_meet : iter 40 1024866005577490 = iter 40 9223794050197409 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3927: [1, 3, 4, 5, 6, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9048466 ≠ iter k 81436193 ∧
    iter k 36197650 ≠ iter k 325778849 ∧
    iter k 72393490 ≠ iter k 651541409 ∧
    iter k 144766738 ≠ iter k 1302900641 ∧
    iter k 289586962 ≠ iter k 2606282657 ∧
    iter k 18534133522 ≠ iter k 166807201697 ∧
    iter k 74126225170 ≠ iter k 667136026529 ∧
    iter k 296494591762 ≠ iter k 2668451325857 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3927
