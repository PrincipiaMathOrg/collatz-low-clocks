set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1902.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1902, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1902 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1902.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1902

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










/-- Cell 0 at j = 1902: u = 0 + 1902*2 = 3804, B = 2191186, arrivals 110/64. -/
theorem cell0_arrivals :
    iter 110 2191186 = 1 ∧ iter 64 19720673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2191186 ↔ P 19720673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2191186 = iter 109 19720673 := by
  decide +kernel
/-- Cell 1 at j = 1902: u = 1 + 1902*4 = 7609, B = 4382866, arrivals 146/46. -/
theorem cell1_arrivals :
    iter 146 4382866 = 1 ∧ iter 46 39445793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4382866 ↔ P 39445793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4382866 = iter 145 39445793 := by
  decide +kernel
/-- Cell 2 at j = 1902: u = 7 + 1902*8 = 15223, B = 8768530, arrivals 120/147. -/
theorem cell2_arrivals :
    iter 120 8768530 = 1 ∧ iter 147 78916769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8768530 ↔ P 78916769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8768530 ≠ iter k 78916769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1902: u = 11 + 1902*16 = 30443, B = 17535250, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 17535250 = 1 ∧ iter 102 157817249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17535250 ↔ P 157817249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 118766. -/
theorem cell3_meet : iter 50 17535250 = iter 50 157817249 := by
  decide +kernel
/-- Cell 4 at j = 1902: u = 19 + 1902*32 = 60883, B = 35068690, arrivals 206/103. -/
theorem cell4_arrivals :
    iter 206 35068690 = 1 ∧ iter 103 315618209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35068690 ↔ P 315618209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35068690 ≠ iter k 315618209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1902: u = 3 + 1902*64 = 121731, B = 70117138, arrivals 107/234. -/
theorem cell5_arrivals :
    iter 107 70117138 = 1 ∧ iter 234 631054241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70117138 ↔ P 631054241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70117138 ≠ iter k 631054241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1902: u = 99 + 1902*128 = 243555, B = 140287762, arrivals 208/208. -/
theorem cell6_arrivals :
    iter 208 140287762 = 1 ∧ iter 208 1262589857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140287762 ↔ P 1262589857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 47567. -/
theorem cell6_meet : iter 67 140287762 = iter 67 1262589857 := by
  decide +kernel
/-- Cell 7 at j = 1902: u = 35 + 1902*256 = 486947, B = 280481554, arrivals 109/71. -/
theorem cell7_arrivals :
    iter 109 280481554 = 1 ∧ iter 71 2524333985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280481554 ↔ P 2524333985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 108, value 2. -/
theorem cell7_meet : iter 108 280481554 = iter 108 2524333985 := by
  decide +kernel
/-- Cell 8 at j = 1902: u = 419 + 1902*512 = 974243, B = 561164050, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 561164050 = 1 ∧ iter 107 5050476449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561164050 ↔ P 5050476449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 63202241. -/
theorem cell8_meet : iter 19 561164050 = iter 19 5050476449 := by
  decide +kernel
/-- Cell 9 at j = 1902: u = 675 + 1902*1024 = 1948323, B = 1122234130, arrivals 122/173. -/
theorem cell9_arrivals :
    iter 122 1122234130 = 1 ∧ iter 173 10100107169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122234130 ↔ P 10100107169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1122234130 ≠ iter k 10100107169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1902: u = 163 + 1902*2048 = 3895459, B = 2243784466, arrivals 120/239. -/
theorem cell10_arrivals :
    iter 120 2243784466 = 1 ∧ iter 239 20194060193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2243784466 ↔ P 20194060193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2243784466 ≠ iter k 20194060193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1902: u = 1187 + 1902*4096 = 7791779, B = 4488064786, arrivals 156/113. -/
theorem cell11_arrivals :
    iter 156 4488064786 = 1 ∧ iter 113 40392583073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4488064786 ↔ P 40392583073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4488064786 ≠ iter k 40392583073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1902: u = 7331 + 1902*8192 = 15588515, B = 8978984722, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 8978984722 = 1 ∧ iter 157 80810862497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8978984722 ↔ P 80810862497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 62, value 133625. -/
theorem cell12_meet : iter 62 8978984722 = iter 62 80810862497 := by
  decide +kernel
/-- Cell 13 at j = 1902: u = 3235 + 1902*16384 = 31165603, B = 17951387410, arrivals 158/126. -/
theorem cell13_arrivals :
    iter 158 17951387410 = 1 ∧ iter 126 161562486689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17951387410 ↔ P 161562486689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 17951387410 = iter 157 161562486689 := by
  decide +kernel
/-- Cell 14 at j = 1902: u = 11427 + 1902*32768 = 62336163, B = 35905629970, arrivals 124/211. -/
theorem cell14_arrivals :
    iter 124 35905629970 = 1 ∧ iter 211 323150669729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35905629970 ↔ P 323150669729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35905629970 ≠ iter k 323150669729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1902: u = 27811 + 1902*131072 = 249326755, B = 143612210962, arrivals 213/213. -/
theorem cell16_arrivals :
    iter 213 143612210962 = 1 ∧ iter 213 1292509898657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143612210962 ↔ P 1292509898657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 95294. -/
theorem cell16_meet : iter 160 143612210962 = iter 160 1292509898657 := by
  decide +kernel
/-- Cell 17 at j = 1902: u = 224419 + 1902*262144 = 498822307, B = 287321648914, arrivals 154/246. -/
theorem cell17_arrivals :
    iter 154 287321648914 = 1 ∧ iter 246 2585894840225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287321648914 ↔ P 2585894840225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 245, value 2. -/
theorem cell17_meet : iter 245 287321648914 = iter 245 2585894840225 := by
  decide +kernel
/-- Cell 18 at j = 1902: u = 93347 + 1902*524288 = 997289123, B = 574438534930, arrivals 163/185. -/
theorem cell18_arrivals :
    iter 163 574438534930 = 1 ∧ iter 185 5169946814369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574438534930 ↔ P 5169946814369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 574438534930 = iter 184 5169946814369 := by
  decide +kernel
/-- Cell 28 at j = 1902: u = 409824419 + 1902*452984832 = 861986974883, B = 496504497532690, arrivals 263/263. -/
theorem cell28_arrivals :
    iter 263 496504497532690 = 1 ∧ iter 263 4468540477794209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496504497532690 ↔ P 4468540477794209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 7013683289. -/
theorem cell28_meet : iter 70 496504497532690 = iter 70 4468540477794209 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1902: [2, 4, 5, 9, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8768530 ≠ iter k 78916769 ∧
    iter k 35068690 ≠ iter k 315618209 ∧
    iter k 70117138 ≠ iter k 631054241 ∧
    iter k 1122234130 ≠ iter k 10100107169 ∧
    iter k 2243784466 ≠ iter k 20194060193 ∧
    iter k 4488064786 ≠ iter k 40392583073 ∧
    iter k 35905629970 ≠ iter k 323150669729 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1902
