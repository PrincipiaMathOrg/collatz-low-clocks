set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4065.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4065, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4065 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4065.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4065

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










/-- Cell 0 at j = 4065: u = 0 + 4065*2 = 8130, B = 4682962, arrivals 89/230. -/
theorem cell0_arrivals :
    iter 89 4682962 = 1 ∧ iter 230 42146657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4682962 ↔ P 42146657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4682962 ≠ iter k 42146657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4065: u = 1 + 4065*4 = 16261, B = 9366418, arrivals 128/90. -/
theorem cell1_arrivals :
    iter 128 9366418 = 1 ∧ iter 90 84297761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9366418 ↔ P 84297761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9366418 = iter 127 84297761 := by
  decide +kernel
/-- Cell 2 at j = 4065: u = 7 + 4065*8 = 32527, B = 18735634, arrivals 129/121. -/
theorem cell2_arrivals :
    iter 129 18735634 = 1 ∧ iter 121 168620705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18735634 ↔ P 168620705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 18735634 = iter 128 168620705 := by
  decide +kernel
/-- Cell 3 at j = 4065: u = 11 + 4065*16 = 65051, B = 37469458, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 37469458 = 1 ∧ iter 138 337225121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37469458 ↔ P 337225121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 1626005. -/
theorem cell3_meet : iter 60 37469458 = iter 60 337225121 := by
  decide +kernel
/-- Cell 4 at j = 4065: u = 19 + 4065*32 = 130099, B = 74937106, arrivals 107/139. -/
theorem cell4_arrivals :
    iter 107 74937106 = 1 ∧ iter 139 674433953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74937106 ↔ P 674433953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 74937106 = iter 138 674433953 := by
  decide +kernel
/-- Cell 5 at j = 4065: u = 3 + 4065*64 = 260163, B = 149853970, arrivals 94/140. -/
theorem cell5_arrivals :
    iter 94 149853970 = 1 ∧ iter 140 1348685729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149853970 ↔ P 1348685729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 149853970 = iter 139 1348685729 := by
  decide +kernel
/-- Cell 6 at j = 4065: u = 99 + 4065*128 = 520419, B = 299761426, arrivals 141/160. -/
theorem cell6_arrivals :
    iter 141 299761426 = 1 ∧ iter 160 2697852833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299761426 ↔ P 2697852833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 299761426 ≠ iter k 2697852833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4065: u = 35 + 4065*256 = 1040675, B = 599428882, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 599428882 = 1 ∧ iter 126 5394859937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599428882 ↔ P 5394859937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 90015860. -/
theorem cell7_meet : iter 17 599428882 = iter 17 5394859937 := by
  decide +kernel
/-- Cell 8 at j = 4065: u = 419 + 4065*512 = 2081699, B = 1199058706, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1199058706 = 1 ∧ iter 127 10791528353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199058706 ↔ P 10791528353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 950618. -/
theorem cell8_meet : iter 42 1199058706 = iter 42 10791528353 := by
  decide +kernel
/-- Cell 9 at j = 4065: u = 675 + 4065*1024 = 4163235, B = 2398023442, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2398023442 = 1 ∧ iter 144 21582210977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2398023442 ↔ P 21582210977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 151921271. -/
theorem cell9_meet : iter 23 2398023442 = iter 23 21582210977 := by
  decide +kernel
/-- Cell 10 at j = 4065: u = 163 + 4065*2048 = 8325283, B = 4795363090, arrivals 102/102. -/
theorem cell10_arrivals :
    iter 102 4795363090 = 1 ∧ iter 102 43158267809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4795363090 ↔ P 43158267809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 253739. -/
theorem cell10_meet : iter 57 4795363090 = iter 57 43158267809 := by
  decide +kernel
/-- Cell 11 at j = 4065: u = 1187 + 4065*4096 = 16651427, B = 9591222034, arrivals 146/103. -/
theorem cell11_arrivals :
    iter 146 9591222034 = 1 ∧ iter 103 86320998305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9591222034 ↔ P 86320998305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9591222034 ≠ iter k 86320998305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4065: u = 7331 + 4065*8192 = 33307811, B = 19185299218, arrivals 131/169. -/
theorem cell12_arrivals :
    iter 131 19185299218 = 1 ∧ iter 169 172667692961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19185299218 ↔ P 172667692961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 19185299218 = iter 168 172667692961 := by
  decide +kernel
/-- Cell 13 at j = 4065: u = 3235 + 4065*16384 = 66604195, B = 38364016402, arrivals 224/105. -/
theorem cell13_arrivals :
    iter 224 38364016402 = 1 ∧ iter 105 345276147617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38364016402 ↔ P 345276147617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38364016402 ≠ iter k 345276147617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4065: u = 11427 + 4065*32768 = 133213347, B = 76730887954, arrivals 233/133. -/
theorem cell14_arrivals :
    iter 233 76730887954 = 1 ∧ iter 133 690577991585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76730887954 ↔ P 690577991585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 76730887954 = iter 232 690577991585 := by
  decide +kernel
/-- Cell 16 at j = 4065: u = 27811 + 4065*131072 = 532835491, B = 306913242898, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 306913242898 = 1 ∧ iter 162 2762219186081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306913242898 ↔ P 2762219186081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 170892632. -/
theorem cell16_meet : iter 33 306913242898 = iter 33 2762219186081 := by
  decide +kernel
/-- Cell 17 at j = 4065: u = 224419 + 4065*262144 = 1065839779, B = 613923712786, arrivals 106/106. -/
theorem cell17_arrivals :
    iter 106 613923712786 = 1 ∧ iter 106 5525313415073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613923712786 ↔ P 5525313415073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 37, value 64094888. -/
theorem cell17_meet : iter 37 613923712786 = iter 37 5525313415073 := by
  decide +kernel
/-- Cell 18 at j = 4065: u = 93347 + 4065*524288 = 2131324067, B = 1227642662674, arrivals 164/313. -/
theorem cell18_arrivals :
    iter 164 1227642662674 = 1 ∧ iter 313 11048783964065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227642662674 ↔ P 11048783964065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1227642662674 ≠ iter k 11048783964065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4065: u = 409824419 + 4065*452984832 = 1841793166499, B = 1060872863903506, arrivals 112/223. -/
theorem cell28_arrivals :
    iter 112 1060872863903506 = 1 ∧ iter 223 9547855775131553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060872863903506 ↔ P 9547855775131553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1060872863903506 ≠ iter k 9547855775131553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4065: [0, 6, 11, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4682962 ≠ iter k 42146657 ∧
    iter k 299761426 ≠ iter k 2697852833 ∧
    iter k 9591222034 ≠ iter k 86320998305 ∧
    iter k 38364016402 ≠ iter k 345276147617 ∧
    iter k 1227642662674 ≠ iter k 11048783964065 ∧
    iter k 1060872863903506 ≠ iter k 9547855775131553 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4065
