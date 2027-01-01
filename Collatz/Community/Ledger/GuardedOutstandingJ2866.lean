set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2866.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2866, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2866 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2866.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2866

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










/-- Cell 0 at j = 2866: u = 0 + 2866*2 = 5732, B = 3301714, arrivals 117/98. -/
theorem cell0_arrivals :
    iter 117 3301714 = 1 ∧ iter 98 29715425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3301714 ↔ P 29715425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3301714 ≠ iter k 29715425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2866: u = 1 + 2866*4 = 11465, B = 6603922, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 6603922 = 1 ∧ iter 156 59435297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6603922 ↔ P 59435297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 371891. -/
theorem cell1_meet : iter 20 6603922 = iter 20 59435297 := by
  decide +kernel
/-- Cell 2 at j = 2866: u = 7 + 2866*8 = 22935, B = 13210642, arrivals 184/100. -/
theorem cell2_arrivals :
    iter 184 13210642 = 1 ∧ iter 100 118895777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13210642 ↔ P 118895777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 13210642 = iter 183 118895777 := by
  decide +kernel
/-- Cell 3 at j = 2866: u = 11 + 2866*16 = 45867, B = 26419474, arrivals 185/112. -/
theorem cell3_arrivals :
    iter 185 26419474 = 1 ∧ iter 112 237775265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26419474 ↔ P 237775265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26419474 ≠ iter k 237775265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2866: u = 19 + 2866*32 = 91731, B = 52837138, arrivals 102/197. -/
theorem cell4_arrivals :
    iter 102 52837138 = 1 ∧ iter 197 475534241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52837138 ↔ P 475534241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52837138 ≠ iter k 475534241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2866: u = 3 + 2866*64 = 183427, B = 105654034, arrivals 141/206. -/
theorem cell5_arrivals :
    iter 141 105654034 = 1 ∧ iter 206 950886305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105654034 ↔ P 950886305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105654034 ≠ iter k 950886305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2866: u = 99 + 2866*128 = 366947, B = 211361554, arrivals 161/226. -/
theorem cell6_arrivals :
    iter 161 211361554 = 1 ∧ iter 226 1902253985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211361554 ↔ P 1902253985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 211361554 ≠ iter k 1902253985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2866: u = 35 + 2866*256 = 733731, B = 422629138, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 422629138 = 1 ∧ iter 162 3803662241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422629138 ↔ P 3803662241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 41, value 670124. -/
theorem cell7_meet : iter 41 422629138 = iter 41 3803662241 := by
  decide +kernel
/-- Cell 8 at j = 2866: u = 419 + 2866*512 = 1467811, B = 845459218, arrivals 228/228. -/
theorem cell8_arrivals :
    iter 228 845459218 = 1 ∧ iter 228 7609132961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845459218 ↔ P 7609132961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 142832342. -/
theorem cell8_meet : iter 20 845459218 = iter 20 7609132961 := by
  decide +kernel
/-- Cell 9 at j = 2866: u = 675 + 2866*1024 = 2935459, B = 1690824466, arrivals 107/191. -/
theorem cell9_arrivals :
    iter 107 1690824466 = 1 ∧ iter 191 15217420193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1690824466 ↔ P 15217420193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1690824466 = iter 190 15217420193 := by
  decide +kernel
/-- Cell 10 at j = 2866: u = 163 + 2866*2048 = 5869731, B = 3380965138, arrivals 108/138. -/
theorem cell10_arrivals :
    iter 108 3380965138 = 1 ∧ iter 138 30428686241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3380965138 ↔ P 30428686241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3380965138 = iter 137 30428686241 := by
  decide +kernel
/-- Cell 11 at j = 2866: u = 1187 + 2866*4096 = 11740323, B = 6762426130, arrivals 109/212. -/
theorem cell11_arrivals :
    iter 109 6762426130 = 1 ∧ iter 212 60861835169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6762426130 ↔ P 60861835169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6762426130 ≠ iter k 60861835169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2866: u = 7331 + 2866*8192 = 23485603, B = 13527707410, arrivals 140/213. -/
theorem cell12_arrivals :
    iter 140 13527707410 = 1 ∧ iter 213 121749366689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13527707410 ↔ P 121749366689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13527707410 ≠ iter k 121749366689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2866: u = 3235 + 2866*16384 = 46959779, B = 27048832786, arrivals 111/214. -/
theorem cell13_arrivals :
    iter 111 27048832786 = 1 ∧ iter 214 243439495073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27048832786 ↔ P 243439495073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27048832786 ≠ iter k 243439495073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2866: u = 11427 + 2866*32768 = 93924515, B = 54100520722, arrivals 215/112. -/
theorem cell14_arrivals :
    iter 215 54100520722 = 1 ∧ iter 112 486904686497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54100520722 ↔ P 486904686497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54100520722 ≠ iter k 486904686497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2866: u = 27811 + 2866*131072 = 375680163, B = 216391773970, arrivals 114/209. -/
theorem cell16_arrivals :
    iter 114 216391773970 = 1 ∧ iter 209 1947525965729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216391773970 ↔ P 1947525965729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 216391773970 ≠ iter k 1947525965729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2866: u = 224419 + 2866*262144 = 751529123, B = 432880774930, arrivals 145/99. -/
theorem cell17_arrivals :
    iter 145 432880774930 = 1 ∧ iter 99 3895926974369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432880774930 ↔ P 3895926974369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 432880774930 = iter 144 3895926974369 := by
  decide +kernel
/-- Cell 18 at j = 2866: u = 93347 + 2866*524288 = 1502702755, B = 865556786962, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 865556786962 = 1 ∧ iter 162 7790011082657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865556786962 ↔ P 7790011082657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 86947283. -/
theorem cell18_meet : iter 64 865556786962 = iter 64 7790011082657 := by
  decide +kernel
/-- Cell 28 at j = 2866: u = 409824419 + 2866*452984832 = 1298664352931, B = 748030667288338, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 748030667288338 = 1 ∧ iter 170 6732276005595041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748030667288338 ↔ P 6732276005595041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 98840157617. -/
theorem cell28_meet : iter 43 748030667288338 = iter 43 6732276005595041 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2866: [0, 3, 4, 5, 6, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3301714 ≠ iter k 29715425 ∧
    iter k 26419474 ≠ iter k 237775265 ∧
    iter k 52837138 ≠ iter k 475534241 ∧
    iter k 105654034 ≠ iter k 950886305 ∧
    iter k 211361554 ≠ iter k 1902253985 ∧
    iter k 6762426130 ≠ iter k 60861835169 ∧
    iter k 13527707410 ≠ iter k 121749366689 ∧
    iter k 27048832786 ≠ iter k 243439495073 ∧
    iter k 54100520722 ≠ iter k 486904686497 ∧
    iter k 216391773970 ≠ iter k 1947525965729 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2866
