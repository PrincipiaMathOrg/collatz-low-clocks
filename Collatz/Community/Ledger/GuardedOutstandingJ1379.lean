set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1379.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1379, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1379 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1379.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1379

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










/-- Cell 0 at j = 1379: u = 0 + 1379*2 = 2758, B = 1588690, arrivals 100/70. -/
theorem cell0_arrivals :
    iter 100 1588690 = 1 ∧ iter 70 14298209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1588690 ↔ P 14298209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 1588690 = iter 99 14298209 := by
  decide +kernel
/-- Cell 1 at j = 1379: u = 1 + 1379*4 = 5517, B = 3177874, arrivals 193/71. -/
theorem cell1_arrivals :
    iter 193 3177874 = 1 ∧ iter 71 28600865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3177874 ↔ P 28600865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 3177874 = iter 192 28600865 := by
  decide +kernel
/-- Cell 2 at j = 1379: u = 7 + 1379*8 = 11039, B = 6358546, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 6358546 = 1 ∧ iter 99 57226913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6358546 ↔ P 57226913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 14357. -/
theorem cell2_meet : iter 50 6358546 = iter 50 57226913 := by
  decide +kernel
/-- Cell 3 at j = 1379: u = 11 + 1379*16 = 22075, B = 12715282, arrivals 73/103. -/
theorem cell3_arrivals :
    iter 73 12715282 = 1 ∧ iter 103 114437537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12715282 ↔ P 114437537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 12715282 = iter 102 114437537 := by
  decide +kernel
/-- Cell 4 at j = 1379: u = 19 + 1379*32 = 44147, B = 25428754, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 25428754 = 1 ∧ iter 120 228858785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25428754 ↔ P 228858785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 9083. -/
theorem cell4_meet : iter 59 25428754 = iter 59 228858785 := by
  decide +kernel
/-- Cell 5 at j = 1379: u = 3 + 1379*64 = 88259, B = 50837266, arrivals 94/159. -/
theorem cell5_arrivals :
    iter 94 50837266 = 1 ∧ iter 159 457535393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50837266 ↔ P 457535393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50837266 ≠ iter k 457535393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1379: u = 99 + 1379*128 = 176611, B = 101728018, arrivals 122/76. -/
theorem cell6_arrivals :
    iter 122 101728018 = 1 ∧ iter 76 915552161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101728018 ↔ P 915552161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 101728018 = iter 121 915552161 := by
  decide +kernel
/-- Cell 7 at j = 1379: u = 35 + 1379*256 = 353059, B = 203362066, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 203362066 = 1 ∧ iter 123 1830258593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203362066 ↔ P 1830258593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 9171974. -/
theorem cell7_meet : iter 33 203362066 = iter 33 1830258593 := by
  decide +kernel
/-- Cell 8 at j = 1379: u = 419 + 1379*512 = 706467, B = 406925074, arrivals 105/127. -/
theorem cell8_arrivals :
    iter 105 406925074 = 1 ∧ iter 127 3662325665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406925074 ↔ P 3662325665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 406925074 = iter 126 3662325665 := by
  decide +kernel
/-- Cell 9 at j = 1379: u = 675 + 1379*1024 = 1412771, B = 813756178, arrivals 109/136. -/
theorem cell9_arrivals :
    iter 109 813756178 = 1 ∧ iter 136 7323805601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813756178 ↔ P 7323805601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 813756178 ≠ iter k 7323805601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1379: u = 163 + 1379*2048 = 2824355, B = 1626828562, arrivals 183/175. -/
theorem cell10_arrivals :
    iter 183 1626828562 = 1 ∧ iter 175 14641457057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1626828562 ↔ P 14641457057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1626828562 = iter 182 14641457057 := by
  decide +kernel
/-- Cell 11 at j = 1379: u = 1187 + 1379*4096 = 5649571, B = 3254152978, arrivals 192/165. -/
theorem cell11_arrivals :
    iter 192 3254152978 = 1 ∧ iter 165 29287376801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3254152978 ↔ P 29287376801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3254152978 ≠ iter k 29287376801 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1379: u = 7331 + 1379*8192 = 11304099, B = 6511161106, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 6511161106 = 1 ∧ iter 131 58600449953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6511161106 ↔ P 58600449953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 97, value 88499. -/
theorem cell12_meet : iter 97 6511161106 = iter 97 58600449953 := by
  decide +kernel
/-- Cell 13 at j = 1379: u = 3235 + 1379*16384 = 22596771, B = 13015740178, arrivals 224/194. -/
theorem cell13_arrivals :
    iter 224 13015740178 = 1 ∧ iter 194 117141661601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13015740178 ↔ P 117141661601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 13015740178 = iter 223 117141661601 := by
  decide +kernel
/-- Cell 14 at j = 1379: u = 11427 + 1379*32768 = 45198499, B = 26034335506, arrivals 195/187. -/
theorem cell14_arrivals :
    iter 195 26034335506 = 1 ∧ iter 187 234309019553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26034335506 ↔ P 234309019553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 26034335506 = iter 194 234309019553 := by
  decide +kernel
/-- Cell 16 at j = 1379: u = 27811 + 1379*131072 = 180776099, B = 104127033106, arrivals 311/311. -/
theorem cell16_arrivals :
    iter 311 104127033106 = 1 ∧ iter 311 937143297953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104127033106 ↔ P 937143297953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 309221678. -/
theorem cell16_meet : iter 29 104127033106 = iter 29 937143297953 := by
  decide +kernel
/-- Cell 17 at j = 1379: u = 224419 + 1379*262144 = 361720995, B = 208351293202, arrivals 209/198. -/
theorem cell17_arrivals :
    iter 209 208351293202 = 1 ∧ iter 198 1875161638817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208351293202 ↔ P 1875161638817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 208351293202 ≠ iter k 1875161638817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1379: u = 93347 + 1379*524288 = 723086499, B = 416497823506, arrivals 172/199. -/
theorem cell18_arrivals :
    iter 172 416497823506 = 1 ∧ iter 199 3748480411553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416497823506 ↔ P 3748480411553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 416497823506 ≠ iter k 3748480411553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1379: u = 409824419 + 1379*452984832 = 625075907747, B = 360043722862354, arrivals 280/280. -/
theorem cell28_arrivals :
    iter 280 360043722862354 = 1 ∧ iter 280 3240393505761185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360043722862354 ↔ P 3240393505761185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 103, value 688164383. -/
theorem cell28_meet : iter 103 360043722862354 = iter 103 3240393505761185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1379: [5, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 50837266 ≠ iter k 457535393 ∧
    iter k 813756178 ≠ iter k 7323805601 ∧
    iter k 3254152978 ≠ iter k 29287376801 ∧
    iter k 208351293202 ≠ iter k 1875161638817 ∧
    iter k 416497823506 ≠ iter k 3748480411553 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1379
