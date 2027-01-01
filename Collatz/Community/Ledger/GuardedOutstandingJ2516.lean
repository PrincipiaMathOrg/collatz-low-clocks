set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2516.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2516, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2516 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2516.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2516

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










/-- Cell 0 at j = 2516: u = 0 + 2516*2 = 5032, B = 2898514, arrivals 196/101. -/
theorem cell0_arrivals :
    iter 196 2898514 = 1 ∧ iter 101 26086625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2898514 ↔ P 26086625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2898514 ≠ iter k 26086625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2516: u = 1 + 2516*4 = 10065, B = 5797522, arrivals 140/83. -/
theorem cell1_arrivals :
    iter 140 5797522 = 1 ∧ iter 83 52177697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5797522 ↔ P 52177697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5797522 ≠ iter k 52177697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2516: u = 7 + 2516*8 = 20135, B = 11597842, arrivals 141/103. -/
theorem cell2_arrivals :
    iter 141 11597842 = 1 ∧ iter 103 104380577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11597842 ↔ P 104380577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 11597842 = iter 140 104380577 := by
  decide +kernel
/-- Cell 3 at j = 2516: u = 11 + 2516*16 = 40267, B = 23193874, arrivals 104/180. -/
theorem cell3_arrivals :
    iter 104 23193874 = 1 ∧ iter 180 208744865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23193874 ↔ P 208744865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 23193874 = iter 179 208744865 := by
  decide +kernel
/-- Cell 4 at j = 2516: u = 19 + 2516*32 = 80531, B = 46385938, arrivals 86/143. -/
theorem cell4_arrivals :
    iter 86 46385938 = 1 ∧ iter 143 417473441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46385938 ↔ P 417473441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46385938 ≠ iter k 417473441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2516: u = 3 + 2516*64 = 161027, B = 92751634, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 92751634 = 1 ∧ iter 125 834764705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92751634 ↔ P 834764705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 103, value 533. -/
theorem cell5_meet : iter 103 92751634 = iter 103 834764705 := by
  decide +kernel
/-- Cell 6 at j = 2516: u = 99 + 2516*128 = 322147, B = 185556754, arrivals 80/164. -/
theorem cell6_arrivals :
    iter 80 185556754 = 1 ∧ iter 164 1670010785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185556754 ↔ P 1670010785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 185556754 = iter 163 1670010785 := by
  decide +kernel
/-- Cell 7 at j = 2516: u = 35 + 2516*256 = 644131, B = 371019538, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 371019538 = 1 ∧ iter 127 3339175841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371019538 ↔ P 3339175841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37143848. -/
theorem cell7_meet : iter 16 371019538 = iter 16 3339175841 := by
  decide +kernel
/-- Cell 8 at j = 2516: u = 419 + 2516*512 = 1288611, B = 742240018, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 742240018 = 1 ∧ iter 166 6680160161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742240018 ↔ P 6680160161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 882677. -/
theorem cell8_meet : iter 43 742240018 = iter 43 6680160161 := by
  decide +kernel
/-- Cell 9 at j = 2516: u = 675 + 2516*1024 = 2577059, B = 1484386066, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1484386066 = 1 ∧ iter 129 13359474593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1484386066 ↔ P 13359474593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 11310284. -/
theorem cell9_meet : iter 53 1484386066 = iter 53 13359474593 := by
  decide +kernel
/-- Cell 10 at j = 2516: u = 163 + 2516*2048 = 5152931, B = 2968088338, arrivals 214/130. -/
theorem cell10_arrivals :
    iter 214 2968088338 = 1 ∧ iter 130 26712795041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2968088338 ↔ P 26712795041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 2968088338 = iter 213 26712795041 := by
  decide +kernel
/-- Cell 11 at j = 2516: u = 1187 + 2516*4096 = 10306723, B = 5936672530, arrivals 215/112. -/
theorem cell11_arrivals :
    iter 215 5936672530 = 1 ∧ iter 112 53430052769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5936672530 ↔ P 53430052769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5936672530 ≠ iter k 53430052769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2516: u = 7331 + 2516*8192 = 20618403, B = 11876200210, arrivals 132/208. -/
theorem cell12_arrivals :
    iter 132 11876200210 = 1 ∧ iter 208 106885801889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11876200210 ↔ P 106885801889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11876200210 = iter 207 106885801889 := by
  decide +kernel
/-- Cell 13 at j = 2516: u = 3235 + 2516*16384 = 41225379, B = 23745818386, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 23745818386 = 1 ∧ iter 133 213712365473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23745818386 ↔ P 213712365473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 38. -/
theorem cell13_meet : iter 118 23745818386 = iter 118 213712365473 := by
  decide +kernel
/-- Cell 14 at j = 2516: u = 11427 + 2516*32768 = 82455715, B = 47494491922, arrivals 145/134. -/
theorem cell14_arrivals :
    iter 145 47494491922 = 1 ∧ iter 134 427450427297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47494491922 ↔ P 427450427297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47494491922 ≠ iter k 427450427297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2516: u = 27811 + 2516*131072 = 329804963, B = 189967658770, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 189967658770 = 1 ∧ iter 136 1709708928929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189967658770 ↔ P 1709708928929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 8966. -/
theorem cell16_meet : iter 102 189967658770 = iter 102 1709708928929 := by
  decide +kernel
/-- Cell 17 at j = 2516: u = 224419 + 2516*262144 = 659778723, B = 380032544530, arrivals 175/194. -/
theorem cell17_arrivals :
    iter 175 380032544530 = 1 ∧ iter 194 3420292900769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380032544530 ↔ P 3420292900769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 380032544530 ≠ iter k 3420292900769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2516: u = 93347 + 2516*524288 = 1319201955, B = 759860326162, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 759860326162 = 1 ∧ iter 138 6838742935457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759860326162 ↔ P 6838742935457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 116, value 533. -/
theorem cell18_meet : iter 116 759860326162 = iter 116 6838742935457 := by
  decide +kernel
/-- Cell 28 at j = 2516: u = 409824419 + 2516*452984832 = 1140119661731, B = 656708925157138, arrivals 246/143. -/
theorem cell28_arrivals :
    iter 246 656708925157138 = 1 ∧ iter 143 5910380326414241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656708925157138 ↔ P 5910380326414241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 656708925157138 ≠ iter k 5910380326414241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2516: [0, 1, 4, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2898514 ≠ iter k 26086625 ∧
    iter k 5797522 ≠ iter k 52177697 ∧
    iter k 46385938 ≠ iter k 417473441 ∧
    iter k 5936672530 ≠ iter k 53430052769 ∧
    iter k 47494491922 ≠ iter k 427450427297 ∧
    iter k 380032544530 ≠ iter k 3420292900769 ∧
    iter k 656708925157138 ≠ iter k 5910380326414241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2516
