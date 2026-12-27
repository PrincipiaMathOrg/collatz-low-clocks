set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 291.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 291, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 291 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 291.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ291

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










/-- Cell 0 at j = 291: u = 0 + 291*2 = 582, B = 335314, arrivals 90/166. -/
theorem cell0_arrivals :
    iter 90 335314 = 1 ∧ iter 166 3017825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335314 ↔ P 3017825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 335314 = iter 165 3017825 := by
  decide +kernel
/-- Cell 1 at j = 291: u = 1 + 291*4 = 1165, B = 671122, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 671122 = 1 ∧ iter 64 6040097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671122 ↔ P 6040097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 10631. -/
theorem cell1_meet : iter 25 671122 = iter 25 6040097 := by
  decide +kernel
/-- Cell 2 at j = 291: u = 7 + 291*8 = 2335, B = 1345042, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 1345042 = 1 ∧ iter 92 12105377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1345042 ↔ P 12105377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 7688. -/
theorem cell2_meet : iter 55 1345042 = iter 55 12105377 := by
  decide +kernel
/-- Cell 3 at j = 291: u = 11 + 291*16 = 4667, B = 2688274, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 2688274 = 1 ∧ iter 93 24194465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2688274 ↔ P 24194465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 36416. -/
theorem cell3_meet : iter 49 2688274 = iter 49 24194465 := by
  decide +kernel
/-- Cell 4 at j = 291: u = 19 + 291*32 = 9331, B = 5374738, arrivals 94/132. -/
theorem cell4_arrivals :
    iter 94 5374738 = 1 ∧ iter 132 48372641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5374738 ↔ P 48372641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 5374738 = iter 131 48372641 := by
  decide +kernel
/-- Cell 5 at j = 291: u = 3 + 291*64 = 18627, B = 10729234, arrivals 125/98. -/
theorem cell5_arrivals :
    iter 125 10729234 = 1 ∧ iter 98 96563105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10729234 ↔ P 96563105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10729234 ≠ iter k 96563105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 291: u = 99 + 291*128 = 37347, B = 21511954, arrivals 126/153. -/
theorem cell6_arrivals :
    iter 126 21511954 = 1 ∧ iter 153 193607585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21511954 ↔ P 193607585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21511954 ≠ iter k 193607585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 291: u = 35 + 291*256 = 74531, B = 42929938, arrivals 97/173. -/
theorem cell7_arrivals :
    iter 97 42929938 = 1 ∧ iter 173 386369441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42929938 ↔ P 386369441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 172, value 2. -/
theorem cell7_meet : iter 172 42929938 = iter 172 386369441 := by
  decide +kernel
/-- Cell 8 at j = 291: u = 419 + 291*512 = 149411, B = 86060818, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 86060818 = 1 ∧ iter 174 774547361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86060818 ↔ P 774547361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 71, value 147710. -/
theorem cell8_meet : iter 71 86060818 = iter 71 774547361 := by
  decide +kernel
/-- Cell 9 at j = 291: u = 675 + 291*1024 = 298659, B = 172027666, arrivals 99/221. -/
theorem cell9_arrivals :
    iter 99 172027666 = 1 ∧ iter 221 1548248993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172027666 ↔ P 1548248993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 220, value 2. -/
theorem cell9_meet : iter 220 172027666 = iter 220 1548248993 := by
  decide +kernel
/-- Cell 10 at j = 291: u = 163 + 291*2048 = 596131, B = 343371538, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 343371538 = 1 ∧ iter 100 3090343841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343371538 ↔ P 3090343841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 28712. -/
theorem cell10_meet : iter 50 343371538 = iter 50 3090343841 := by
  decide +kernel
/-- Cell 11 at j = 291: u = 1187 + 291*4096 = 1193123, B = 687238930, arrivals 150/234. -/
theorem cell11_arrivals :
    iter 150 687238930 = 1 ∧ iter 234 6185150369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687238930 ↔ P 6185150369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 233, value 2. -/
theorem cell11_meet : iter 233 687238930 = iter 233 6185150369 := by
  decide +kernel
/-- Cell 12 at j = 291: u = 7331 + 291*8192 = 2391203, B = 1377333010, arrivals 159/140. -/
theorem cell12_arrivals :
    iter 159 1377333010 = 1 ∧ iter 140 12395997089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1377333010 ↔ P 12395997089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1377333010 ≠ iter k 12395997089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 291: u = 3235 + 291*16384 = 4770979, B = 2748083986, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 2748083986 = 1 ∧ iter 125 24732755873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2748083986 ↔ P 24732755873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 4653119. -/
theorem cell13_meet : iter 52 2748083986 = iter 52 24732755873 := by
  decide +kernel
/-- Cell 14 at j = 291: u = 11427 + 291*32768 = 9546915, B = 5499023122, arrivals 80/153. -/
theorem cell14_arrivals :
    iter 80 5499023122 = 1 ∧ iter 153 49491208097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5499023122 ↔ P 49491208097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5499023122 ≠ iter k 49491208097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 291: u = 27811 + 291*131072 = 38169763, B = 21985783570, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 21985783570 = 1 ∧ iter 109 197872052129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21985783570 ↔ P 197872052129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 65290259. -/
theorem cell16_meet : iter 29 21985783570 = iter 29 197872052129 := by
  decide +kernel
/-- Cell 17 at j = 291: u = 224419 + 291*262144 = 76508323, B = 44068794130, arrivals 159/183. -/
theorem cell17_arrivals :
    iter 159 44068794130 = 1 ∧ iter 183 396619147169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44068794130 ↔ P 396619147169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 44068794130 = iter 182 396619147169 := by
  decide +kernel
/-- Cell 18 at j = 291: u = 93347 + 291*524288 = 152661155, B = 87932825362, arrivals 157/211. -/
theorem cell18_arrivals :
    iter 157 87932825362 = 1 ∧ iter 211 791395428257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87932825362 ↔ P 791395428257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 87932825362 = iter 210 791395428257 := by
  decide +kernel
/-- Cell 28 at j = 291: u = 409824419 + 291*452984832 = 132228410531, B = 76163564465938, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 76163564465938 = 1 ∧ iter 254 685472080193441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76163564465938 ↔ P 685472080193441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 118, value 359849. -/
theorem cell28_meet : iter 118 76163564465938 = iter 118 685472080193441 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 291: [5, 6, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10729234 ≠ iter k 96563105 ∧
    iter k 21511954 ≠ iter k 193607585 ∧
    iter k 1377333010 ≠ iter k 12395997089 ∧
    iter k 5499023122 ≠ iter k 49491208097 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ291
