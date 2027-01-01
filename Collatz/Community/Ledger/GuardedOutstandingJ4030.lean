set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4030.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4030, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4030 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4030.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4030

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










/-- Cell 0 at j = 4030: u = 0 + 4030*2 = 8060, B = 4642642, arrivals 70/211. -/
theorem cell0_arrivals :
    iter 70 4642642 = 1 ∧ iter 211 41783777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4642642 ↔ P 41783777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4642642 ≠ iter k 41783777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4030: u = 1 + 4030*4 = 16121, B = 9285778, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 9285778 = 1 ∧ iter 109 83572001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9285778 ↔ P 83572001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 955172. -/
theorem cell1_meet : iter 54 9285778 = iter 54 83572001 := by
  decide +kernel
/-- Cell 2 at j = 4030: u = 7 + 4030*8 = 32247, B = 18574354, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 18574354 = 1 ∧ iter 110 167169185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18574354 ↔ P 167169185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 7085. -/
theorem cell2_meet : iter 70 18574354 = iter 70 167169185 := by
  decide +kernel
/-- Cell 3 at j = 4030: u = 11 + 4030*16 = 64491, B = 37146898, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 37146898 = 1 ∧ iter 111 334322081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37146898 ↔ P 334322081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37146898 ≠ iter k 334322081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4030: u = 19 + 4030*32 = 128979, B = 74291986, arrivals 74/112. -/
theorem cell4_arrivals :
    iter 74 74291986 = 1 ∧ iter 112 668627873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74291986 ↔ P 668627873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 74291986 = iter 111 668627873 := by
  decide +kernel
/-- Cell 5 at j = 4030: u = 3 + 4030*64 = 257923, B = 148563730, arrivals 151/216. -/
theorem cell5_arrivals :
    iter 151 148563730 = 1 ∧ iter 216 1337073569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148563730 ↔ P 1337073569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148563730 ≠ iter k 1337073569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4030: u = 99 + 4030*128 = 515939, B = 297180946, arrivals 144/152. -/
theorem cell6_arrivals :
    iter 144 297180946 = 1 ∧ iter 152 2674628513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297180946 ↔ P 2674628513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 297180946 = iter 151 2674628513 := by
  decide +kernel
/-- Cell 7 at j = 4030: u = 35 + 4030*256 = 1031715, B = 594267922, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 594267922 = 1 ∧ iter 115 5348411297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594267922 ↔ P 5348411297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 44, value 117785. -/
theorem cell7_meet : iter 44 594267922 = iter 44 5348411297 := by
  decide +kernel
/-- Cell 8 at j = 4030: u = 419 + 4030*512 = 2063779, B = 1188736786, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1188736786 = 1 ∧ iter 146 10698631073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188736786 ↔ P 10698631073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 133883894. -/
theorem cell8_meet : iter 19 1188736786 = iter 19 10698631073 := by
  decide +kernel
/-- Cell 9 at j = 4030: u = 675 + 4030*1024 = 4127395, B = 2377379602, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2377379602 = 1 ∧ iter 117 21396416417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2377379602 ↔ P 21396416417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 8935319. -/
theorem cell9_meet : iter 35 2377379602 = iter 35 21396416417 := by
  decide +kernel
/-- Cell 10 at j = 4030: u = 163 + 4030*2048 = 8253603, B = 4754075410, arrivals 80/167. -/
theorem cell10_arrivals :
    iter 80 4754075410 = 1 ∧ iter 167 42786678689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4754075410 ↔ P 42786678689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4754075410 ≠ iter k 42786678689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4030: u = 1187 + 4030*4096 = 16508067, B = 9508646674, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9508646674 = 1 ∧ iter 119 85577820065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9508646674 ↔ P 85577820065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 56474858. -/
theorem cell11_meet : iter 28 9508646674 = iter 28 85577820065 := by
  decide +kernel
/-- Cell 12 at j = 4030: u = 7331 + 4030*8192 = 33021091, B = 19020148498, arrivals 120/150. -/
theorem cell12_arrivals :
    iter 120 19020148498 = 1 ∧ iter 150 171181336481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19020148498 ↔ P 171181336481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 19020148498 = iter 149 171181336481 := by
  decide +kernel
/-- Cell 13 at j = 4030: u = 3235 + 4030*16384 = 66030755, B = 38033714962, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 38033714962 = 1 ∧ iter 121 342303434657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38033714962 ↔ P 342303434657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 1208864. -/
theorem cell13_meet : iter 72 38033714962 = iter 72 342303434657 := by
  decide +kernel
/-- Cell 14 at j = 4030: u = 11427 + 4030*32768 = 132066467, B = 76070285074, arrivals 225/122. -/
theorem cell14_arrivals :
    iter 225 76070285074 = 1 ∧ iter 122 684632565665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76070285074 ↔ P 684632565665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76070285074 ≠ iter k 684632565665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4030: u = 27811 + 4030*131072 = 528247971, B = 304270831378, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 304270831378 = 1 ∧ iter 124 2738437482401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304270831378 ↔ P 2738437482401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 33922523. -/
theorem cell16_meet : iter 48 304270831378 = iter 48 2738437482401 := by
  decide +kernel
/-- Cell 17 at j = 4030: u = 224419 + 4030*262144 = 1056664739, B = 608638889746, arrivals 236/236. -/
theorem cell17_arrivals :
    iter 236 608638889746 = 1 ∧ iter 236 5477750007713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608638889746 ↔ P 5477750007713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 43193. -/
theorem cell17_meet : iter 187 608638889746 = iter 187 5477750007713 := by
  decide +kernel
/-- Cell 18 at j = 4030: u = 93347 + 4030*524288 = 2112973987, B = 1217073016594, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 1217073016594 = 1 ∧ iter 126 10953657149345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217073016594 ↔ P 10953657149345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 75554. -/
theorem cell18_meet : iter 81 1217073016594 = iter 81 10953657149345 := by
  decide +kernel
/-- Cell 28 at j = 4030: u = 409824419 + 4030*452984832 = 1825938697379, B = 1051740689690386, arrivals 299/318. -/
theorem cell28_arrivals :
    iter 299 1051740689690386 = 1 ∧ iter 318 9465666207213473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051740689690386 ↔ P 9465666207213473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1051740689690386 ≠ iter k 9465666207213473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4030: [0, 3, 5, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4642642 ≠ iter k 41783777 ∧
    iter k 37146898 ≠ iter k 334322081 ∧
    iter k 148563730 ≠ iter k 1337073569 ∧
    iter k 4754075410 ≠ iter k 42786678689 ∧
    iter k 76070285074 ≠ iter k 684632565665 ∧
    iter k 1051740689690386 ≠ iter k 9465666207213473 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4030
