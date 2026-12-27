set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1895.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1895, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1895 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1895.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1895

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










/-- Cell 0 at j = 1895: u = 0 + 1895*2 = 3790, B = 2183122, arrivals 80/64. -/
theorem cell0_arrivals :
    iter 80 2183122 = 1 ∧ iter 64 19648097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2183122 ↔ P 19648097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 79, value 2. -/
theorem cell0_meet : iter 79 2183122 = iter 79 19648097 := by
  decide +kernel
/-- Cell 1 at j = 1895: u = 1 + 1895*4 = 7581, B = 4366738, arrivals 81/65. -/
theorem cell1_arrivals :
    iter 81 4366738 = 1 ∧ iter 65 39300641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4366738 ↔ P 39300641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 2. -/
theorem cell1_meet : iter 80 4366738 = iter 80 39300641 := by
  decide +kernel
/-- Cell 2 at j = 1895: u = 7 + 1895*8 = 15167, B = 8736274, arrivals 131/112. -/
theorem cell2_arrivals :
    iter 131 8736274 = 1 ∧ iter 112 78626465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8736274 ↔ P 78626465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8736274 ≠ iter k 78626465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1895: u = 11 + 1895*16 = 30331, B = 17470738, arrivals 83/132. -/
theorem cell3_arrivals :
    iter 83 17470738 = 1 ∧ iter 132 157236641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17470738 ↔ P 157236641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17470738 ≠ iter k 157236641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1895: u = 19 + 1895*32 = 60659, B = 34939666, arrivals 95/133. -/
theorem cell4_arrivals :
    iter 95 34939666 = 1 ∧ iter 133 314456993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34939666 ↔ P 314456993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 34939666 = iter 132 314456993 := by
  decide +kernel
/-- Cell 5 at j = 1895: u = 3 + 1895*64 = 121283, B = 69859090, arrivals 104/188. -/
theorem cell5_arrivals :
    iter 104 69859090 = 1 ∧ iter 188 628731809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69859090 ↔ P 628731809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 187, value 2. -/
theorem cell5_meet : iter 187 69859090 = iter 187 628731809 := by
  decide +kernel
/-- Cell 6 at j = 1895: u = 99 + 1895*128 = 242659, B = 139771666, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 139771666 = 1 ∧ iter 97 1257944993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139771666 ↔ P 1257944993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 332435. -/
theorem cell6_meet : iter 42 139771666 = iter 42 1257944993 := by
  decide +kernel
/-- Cell 7 at j = 1895: u = 35 + 1895*256 = 485155, B = 279449362, arrivals 125/106. -/
theorem cell7_arrivals :
    iter 125 279449362 = 1 ∧ iter 106 2515044257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279449362 ↔ P 2515044257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 279449362 ≠ iter k 2515044257 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1895: u = 419 + 1895*512 = 970659, B = 559099666, arrivals 99/118. -/
theorem cell8_arrivals :
    iter 99 559099666 = 1 ∧ iter 118 5031896993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559099666 ↔ P 5031896993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 559099666 ≠ iter k 5031896993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1895: u = 675 + 1895*1024 = 1941155, B = 1118105362, arrivals 122/138. -/
theorem cell9_arrivals :
    iter 122 1118105362 = 1 ∧ iter 138 10062948257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118105362 ↔ P 10062948257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1118105362 = iter 137 10062948257 := by
  decide +kernel
/-- Cell 10 at j = 1895: u = 163 + 1895*2048 = 3881123, B = 2235526930, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 2235526930 = 1 ∧ iter 123 20119742369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2235526930 ↔ P 20119742369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 63, value 449129. -/
theorem cell10_meet : iter 63 2235526930 = iter 63 20119742369 := by
  decide +kernel
/-- Cell 11 at j = 1895: u = 1187 + 1895*4096 = 7763107, B = 4471549714, arrivals 91/148. -/
theorem cell11_arrivals :
    iter 91 4471549714 = 1 ∧ iter 148 40243947425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4471549714 ↔ P 40243947425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4471549714 ≠ iter k 40243947425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1895: u = 7331 + 1895*8192 = 15531171, B = 8945954578, arrivals 122/233. -/
theorem cell12_arrivals :
    iter 122 8945954578 = 1 ∧ iter 233 80513591201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8945954578 ↔ P 80513591201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8945954578 ≠ iter k 80513591201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1895: u = 3235 + 1895*16384 = 31050915, B = 17885327122, arrivals 150/150. -/
theorem cell13_arrivals :
    iter 150 17885327122 = 1 ∧ iter 150 160967944097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17885327122 ↔ P 160967944097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 4201346. -/
theorem cell13_meet : iter 39 17885327122 = iter 39 160967944097 := by
  decide +kernel
/-- Cell 14 at j = 1895: u = 11427 + 1895*32768 = 62106787, B = 35773509394, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 35773509394 = 1 ∧ iter 216 321961584545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35773509394 ↔ P 321961584545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 109, value 28847. -/
theorem cell14_meet : iter 109 35773509394 = iter 109 321961584545 := by
  decide +kernel
/-- Cell 16 at j = 1895: u = 27811 + 1895*131072 = 248409251, B = 143083728658, arrivals 134/134. -/
theorem cell16_arrivals :
    iter 134 143083728658 = 1 ∧ iter 134 1287753557921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143083728658 ↔ P 1287753557921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 28073. -/
theorem cell16_meet : iter 73 143083728658 = iter 73 1287753557921 := by
  decide +kernel
/-- Cell 17 at j = 1895: u = 224419 + 1895*262144 = 496987299, B = 286264684306, arrivals 108/130. -/
theorem cell17_arrivals :
    iter 108 286264684306 = 1 ∧ iter 130 2576382158753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286264684306 ↔ P 2576382158753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 129, value 2. -/
theorem cell17_meet : iter 129 286264684306 = iter 129 2576382158753 := by
  decide +kernel
/-- Cell 18 at j = 1895: u = 93347 + 1895*524288 = 993619107, B = 572324605714, arrivals 193/220. -/
theorem cell18_arrivals :
    iter 193 572324605714 = 1 ∧ iter 220 5150921451425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572324605714 ↔ P 5150921451425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 572324605714 ≠ iter k 5150921451425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1895: u = 409824419 + 1895*452984832 = 858816081059, B = 494678062690066, arrivals 136/141. -/
theorem cell28_arrivals :
    iter 136 494678062690066 = 1 ∧ iter 141 4452102564210593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494678062690066 ↔ P 4452102564210593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 494678062690066 ≠ iter k 4452102564210593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1895: [2, 3, 7, 8, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8736274 ≠ iter k 78626465 ∧
    iter k 17470738 ≠ iter k 157236641 ∧
    iter k 279449362 ≠ iter k 2515044257 ∧
    iter k 559099666 ≠ iter k 5031896993 ∧
    iter k 4471549714 ≠ iter k 40243947425 ∧
    iter k 8945954578 ≠ iter k 80513591201 ∧
    iter k 572324605714 ≠ iter k 5150921451425 ∧
    iter k 494678062690066 ≠ iter k 4452102564210593 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1895
