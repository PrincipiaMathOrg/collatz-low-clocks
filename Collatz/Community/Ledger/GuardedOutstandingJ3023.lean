set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3023.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3023, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3023 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3023.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3023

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










/-- Cell 0 at j = 3023: u = 0 + 3023*2 = 6046, B = 3482578, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 3482578 = 1 ∧ iter 125 31343201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3482578 ↔ P 31343201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 78536. -/
theorem cell0_meet : iter 34 3482578 = iter 34 31343201 := by
  decide +kernel
/-- Cell 1 at j = 3023: u = 1 + 3023*4 = 12093, B = 6965650, arrivals 88/275. -/
theorem cell1_arrivals :
    iter 88 6965650 = 1 ∧ iter 275 62690849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6965650 ↔ P 62690849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6965650 ≠ iter k 62690849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3023: u = 7 + 3023*8 = 24191, B = 13934098, arrivals 127/165. -/
theorem cell2_arrivals :
    iter 127 13934098 = 1 ∧ iter 165 125406881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13934098 ↔ P 125406881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13934098 = iter 164 125406881 := by
  decide +kernel
/-- Cell 3 at j = 3023: u = 11 + 3023*16 = 48379, B = 27866386, arrivals 90/71. -/
theorem cell3_arrivals :
    iter 90 27866386 = 1 ∧ iter 71 250797473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27866386 ↔ P 250797473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27866386 ≠ iter k 250797473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3023: u = 19 + 3023*32 = 96755, B = 55730962, arrivals 129/110. -/
theorem cell4_arrivals :
    iter 129 55730962 = 1 ∧ iter 110 501578657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55730962 ↔ P 501578657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55730962 ≠ iter k 501578657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3023: u = 3 + 3023*64 = 193475, B = 111441682, arrivals 122/111. -/
theorem cell5_arrivals :
    iter 122 111441682 = 1 ∧ iter 111 1002975137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111441682 ↔ P 1002975137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111441682 ≠ iter k 1002975137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3023: u = 99 + 3023*128 = 387043, B = 222936850, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 222936850 = 1 ∧ iter 93 2006431649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222936850 ↔ P 2006431649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 418952. -/
theorem cell6_meet : iter 36 222936850 = iter 36 2006431649 := by
  decide +kernel
/-- Cell 7 at j = 3023: u = 35 + 3023*256 = 773923, B = 445779730, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 445779730 = 1 ∧ iter 113 4012017569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445779730 ↔ P 4012017569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 100413695. -/
theorem cell7_meet : iter 18 445779730 = iter 18 4012017569 := by
  decide +kernel
/-- Cell 8 at j = 3023: u = 419 + 3023*512 = 1548195, B = 891760402, arrivals 114/171. -/
theorem cell8_arrivals :
    iter 114 891760402 = 1 ∧ iter 171 8025843617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891760402 ↔ P 8025843617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 891760402 ≠ iter k 8025843617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3023: u = 675 + 3023*1024 = 3096227, B = 1783426834, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1783426834 = 1 ∧ iter 191 16050841505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1783426834 ↔ P 16050841505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 120653327. -/
theorem cell9_meet : iter 34 1783426834 = iter 34 16050841505 := by
  decide +kernel
/-- Cell 10 at j = 3023: u = 163 + 3023*2048 = 6191267, B = 3566169874, arrivals 146/227. -/
theorem cell10_arrivals :
    iter 146 3566169874 = 1 ∧ iter 227 32095528865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3566169874 ↔ P 32095528865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3566169874 ≠ iter k 32095528865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3023: u = 1187 + 3023*4096 = 12383395, B = 7132835602, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7132835602 = 1 ∧ iter 117 64195520417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7132835602 ↔ P 64195520417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 87, value 1682. -/
theorem cell11_meet : iter 87 7132835602 = iter 87 64195520417 := by
  decide +kernel
/-- Cell 12 at j = 3023: u = 7331 + 3023*8192 = 24771747, B = 14268526354, arrivals 194/175. -/
theorem cell12_arrivals :
    iter 194 14268526354 = 1 ∧ iter 175 128416737185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14268526354 ↔ P 128416737185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14268526354 ≠ iter k 128416737185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3023: u = 3235 + 3023*16384 = 49532067, B = 28530470674, arrivals 230/149. -/
theorem cell13_arrivals :
    iter 230 28530470674 = 1 ∧ iter 149 256774236065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28530470674 ↔ P 256774236065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28530470674 ≠ iter k 256774236065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3023: u = 11427 + 3023*32768 = 99069091, B = 57063796498, arrivals 120/150. -/
theorem cell14_arrivals :
    iter 120 57063796498 = 1 ∧ iter 150 513574168481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57063796498 ↔ P 513574168481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 57063796498 = iter 149 513574168481 := by
  decide +kernel
/-- Cell 16 at j = 3023: u = 27811 + 3023*131072 = 396258467, B = 228244877074, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 228244877074 = 1 ∧ iter 152 2054203893665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228244877074 ↔ P 2054203893665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 95316923. -/
theorem cell16_meet : iter 35 228244877074 = iter 35 2054203893665 := by
  decide +kernel
/-- Cell 17 at j = 3023: u = 224419 + 3023*262144 = 792685731, B = 456586981138, arrivals 123/291. -/
theorem cell17_arrivals :
    iter 123 456586981138 = 1 ∧ iter 291 4109282830241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456586981138 ↔ P 4109282830241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 290, value 2. -/
theorem cell17_meet : iter 290 456586981138 = iter 290 4109282830241 := by
  decide +kernel
/-- Cell 18 at j = 3023: u = 93347 + 3023*524288 = 1585015971, B = 912969199378, arrivals 124/154. -/
theorem cell18_arrivals :
    iter 124 912969199378 = 1 ∧ iter 154 8216722794401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912969199378 ↔ P 8216722794401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 912969199378 = iter 153 8216722794401 := by
  decide +kernel
/-- Cell 28 at j = 3023: u = 409824419 + 3023*452984832 = 1369782971555, B = 788994991615762, arrivals 213/297. -/
theorem cell28_arrivals :
    iter 213 788994991615762 = 1 ∧ iter 297 7100954924541857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788994991615762 ↔ P 7100954924541857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 788994991615762 = iter 296 7100954924541857 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3023: [1, 3, 4, 5, 8, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6965650 ≠ iter k 62690849 ∧
    iter k 27866386 ≠ iter k 250797473 ∧
    iter k 55730962 ≠ iter k 501578657 ∧
    iter k 111441682 ≠ iter k 1002975137 ∧
    iter k 891760402 ≠ iter k 8025843617 ∧
    iter k 3566169874 ≠ iter k 32095528865 ∧
    iter k 14268526354 ≠ iter k 128416737185 ∧
    iter k 28530470674 ≠ iter k 256774236065 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3023
