set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2257.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2257, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2257 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2257.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2257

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










/-- Cell 0 at j = 2257: u = 0 + 2257*2 = 4514, B = 2600146, arrivals 104/85. -/
theorem cell0_arrivals :
    iter 104 2600146 = 1 ∧ iter 85 23401313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2600146 ↔ P 23401313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2600146 ≠ iter k 23401313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2257: u = 1 + 2257*4 = 9029, B = 5200786, arrivals 105/181. -/
theorem cell1_arrivals :
    iter 105 5200786 = 1 ∧ iter 181 46807073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5200786 ↔ P 46807073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 180, value 2. -/
theorem cell1_meet : iter 180 5200786 = iter 180 46807073 := by
  decide +kernel
/-- Cell 2 at j = 2257: u = 7 + 2257*8 = 18063, B = 10404370, arrivals 71/152. -/
theorem cell2_arrivals :
    iter 71 10404370 = 1 ∧ iter 152 93639329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10404370 ↔ P 93639329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10404370 ≠ iter k 93639329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2257: u = 11 + 2257*16 = 36123, B = 20806930, arrivals 137/137. -/
theorem cell3_arrivals :
    iter 137 20806930 = 1 ∧ iter 137 187262369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20806930 ↔ P 187262369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 140924. -/
theorem cell3_meet : iter 50 20806930 = iter 50 187262369 := by
  decide +kernel
/-- Cell 4 at j = 2257: u = 19 + 2257*32 = 72243, B = 41612050, arrivals 138/108. -/
theorem cell4_arrivals :
    iter 138 41612050 = 1 ∧ iter 108 374508449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41612050 ↔ P 374508449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 41612050 = iter 137 374508449 := by
  decide +kernel
/-- Cell 5 at j = 2257: u = 3 + 2257*64 = 144451, B = 83203858, arrivals 147/109. -/
theorem cell5_arrivals :
    iter 147 83203858 = 1 ∧ iter 109 748834721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83203858 ↔ P 748834721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 83203858 = iter 146 748834721 := by
  decide +kernel
/-- Cell 6 at j = 2257: u = 99 + 2257*128 = 288995, B = 166461202, arrivals 297/297. -/
theorem cell6_arrivals :
    iter 297 166461202 = 1 ∧ iter 297 1498150817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166461202 ↔ P 1498150817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 240245777. -/
theorem cell6_meet : iter 28 166461202 = iter 28 1498150817 := by
  decide +kernel
/-- Cell 7 at j = 2257: u = 35 + 2257*256 = 577827, B = 332828434, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 332828434 = 1 ∧ iter 92 2995455905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332828434 ↔ P 2995455905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 49980638. -/
theorem cell7_meet : iter 17 332828434 = iter 17 2995455905 := by
  decide +kernel
/-- Cell 8 at j = 2257: u = 419 + 2257*512 = 1156003, B = 665857810, arrivals 234/142. -/
theorem cell8_arrivals :
    iter 234 665857810 = 1 ∧ iter 142 5992720289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665857810 ↔ P 5992720289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 233, value 2. -/
theorem cell8_meet : iter 233 665857810 = iter 233 5992720289 := by
  decide +kernel
/-- Cell 9 at j = 2257: u = 675 + 2257*1024 = 2311843, B = 1331621650, arrivals 94/143. -/
theorem cell9_arrivals :
    iter 94 1331621650 = 1 ∧ iter 143 11984594849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1331621650 ↔ P 11984594849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1331621650 ≠ iter k 11984594849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2257: u = 163 + 2257*2048 = 4622499, B = 2662559506, arrivals 128/217. -/
theorem cell10_arrivals :
    iter 128 2662559506 = 1 ∧ iter 217 23963035553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2662559506 ↔ P 23963035553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2662559506 ≠ iter k 23963035553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2257: u = 1187 + 2257*4096 = 9245859, B = 5325614866, arrivals 161/129. -/
theorem cell11_arrivals :
    iter 161 5325614866 = 1 ∧ iter 129 47930533793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5325614866 ↔ P 47930533793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5325614866 = iter 160 47930533793 := by
  decide +kernel
/-- Cell 12 at j = 2257: u = 7331 + 2257*8192 = 18496675, B = 10654084882, arrivals 135/162. -/
theorem cell12_arrivals :
    iter 135 10654084882 = 1 ∧ iter 162 95886763937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10654084882 ↔ P 95886763937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10654084882 ≠ iter k 95886763937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2257: u = 3235 + 2257*16384 = 36981923, B = 21301587730, arrivals 239/239. -/
theorem cell13_arrivals :
    iter 239 21301587730 = 1 ∧ iter 239 191714289569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21301587730 ↔ P 191714289569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 125. -/
theorem cell13_meet : iter 170 21301587730 = iter 170 191714289569 := by
  decide +kernel
/-- Cell 14 at j = 2257: u = 11427 + 2257*32768 = 73968803, B = 42606030610, arrivals 137/259. -/
theorem cell14_arrivals :
    iter 137 42606030610 = 1 ∧ iter 259 383454275489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42606030610 ↔ P 383454275489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 258, value 2. -/
theorem cell14_meet : iter 258 42606030610 = iter 258 383454275489 := by
  decide +kernel
/-- Cell 16 at j = 2257: u = 27811 + 2257*131072 = 295857315, B = 170413813522, arrivals 250/250. -/
theorem cell16_arrivals :
    iter 250 170413813522 = 1 ∧ iter 250 1533724321697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170413813522 ↔ P 1533724321697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 60046481. -/
theorem cell16_meet : iter 40 170413813522 = iter 40 1533724321697 := by
  decide +kernel
/-- Cell 17 at j = 2257: u = 224419 + 2257*262144 = 591883427, B = 340924854034, arrivals 151/151. -/
theorem cell17_arrivals :
    iter 151 340924854034 = 1 ∧ iter 151 3068323686305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340924854034 ↔ P 3068323686305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 26694938. -/
theorem cell17_meet : iter 39 340924854034 = iter 39 3068323686305 := by
  decide +kernel
/-- Cell 18 at j = 2257: u = 93347 + 2257*524288 = 1183411363, B = 681644945170, arrivals 233/233. -/
theorem cell18_arrivals :
    iter 233 681644945170 = 1 ∧ iter 233 6134804506529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681644945170 ↔ P 6134804506529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 320243051. -/
theorem cell18_meet : iter 38 681644945170 = iter 38 6134804506529 := by
  decide +kernel
/-- Cell 28 at j = 2257: u = 409824419 + 2257*452984832 = 1022796590243, B = 589130835980050, arrivals 173/141. -/
theorem cell28_arrivals :
    iter 173 589130835980050 = 1 ∧ iter 141 5302177523820449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589130835980050 ↔ P 5302177523820449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 172, value 2. -/
theorem cell28_meet : iter 172 589130835980050 = iter 172 5302177523820449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2257: [0, 2, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2600146 ≠ iter k 23401313 ∧
    iter k 10404370 ≠ iter k 93639329 ∧
    iter k 1331621650 ≠ iter k 11984594849 ∧
    iter k 2662559506 ≠ iter k 23963035553 ∧
    iter k 10654084882 ≠ iter k 95886763937 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2257
