set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2412.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2412, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2412 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2412.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2412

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










/-- Cell 0 at j = 2412: u = 0 + 2412*2 = 4824, B = 2778706, arrivals 123/107. -/
theorem cell0_arrivals :
    iter 123 2778706 = 1 ∧ iter 107 25008353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2778706 ↔ P 25008353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2778706 = iter 122 25008353 := by
  decide +kernel
/-- Cell 1 at j = 2412: u = 1 + 2412*4 = 9649, B = 5557906, arrivals 75/151. -/
theorem cell1_arrivals :
    iter 75 5557906 = 1 ∧ iter 151 50021153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5557906 ↔ P 50021153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 5557906 = iter 150 50021153 := by
  decide +kernel
/-- Cell 2 at j = 2412: u = 7 + 2412*8 = 19303, B = 11118610, arrivals 141/152. -/
theorem cell2_arrivals :
    iter 141 11118610 = 1 ∧ iter 152 100067489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11118610 ↔ P 100067489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11118610 ≠ iter k 100067489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2412: u = 11 + 2412*16 = 38603, B = 22235410, arrivals 134/142. -/
theorem cell3_arrivals :
    iter 134 22235410 = 1 ∧ iter 142 200118689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22235410 ↔ P 200118689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22235410 = iter 141 200118689 := by
  decide +kernel
/-- Cell 4 at j = 2412: u = 19 + 2412*32 = 77203, B = 44469010, arrivals 143/62. -/
theorem cell4_arrivals :
    iter 143 44469010 = 1 ∧ iter 62 400221089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44469010 ↔ P 400221089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44469010 ≠ iter k 400221089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2412: u = 3 + 2412*64 = 154371, B = 88917778, arrivals 212/82. -/
theorem cell5_arrivals :
    iter 212 88917778 = 1 ∧ iter 82 800260001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88917778 ↔ P 800260001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 88917778 = iter 211 800260001 := by
  decide +kernel
/-- Cell 6 at j = 2412: u = 99 + 2412*128 = 308835, B = 177889042, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 177889042 = 1 ∧ iter 145 1601001377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177889042 ↔ P 1601001377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 33809258. -/
theorem cell6_meet : iter 23 177889042 = iter 23 1601001377 := by
  decide +kernel
/-- Cell 7 at j = 2412: u = 35 + 2412*256 = 617507, B = 355684114, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 355684114 = 1 ∧ iter 114 3201157025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355684114 ↔ P 3201157025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35608574. -/
theorem cell7_meet : iter 16 355684114 = iter 16 3201157025 := by
  decide +kernel
/-- Cell 8 at j = 2412: u = 419 + 2412*512 = 1235363, B = 711569170, arrivals 85/147. -/
theorem cell8_arrivals :
    iter 85 711569170 = 1 ∧ iter 147 6404122529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711569170 ↔ P 6404122529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 711569170 = iter 146 6404122529 := by
  decide +kernel
/-- Cell 9 at j = 2412: u = 675 + 2412*1024 = 2470563, B = 1423044370, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1423044370 = 1 ∧ iter 148 12807399329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1423044370 ↔ P 12807399329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 38033597. -/
theorem cell9_meet : iter 29 1423044370 = iter 29 12807399329 := by
  decide +kernel
/-- Cell 10 at j = 2412: u = 163 + 2412*2048 = 4939939, B = 2845404946, arrivals 214/217. -/
theorem cell10_arrivals :
    iter 214 2845404946 = 1 ∧ iter 217 25608644513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2845404946 ↔ P 25608644513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2845404946 ≠ iter k 25608644513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2412: u = 1187 + 2412*4096 = 9880739, B = 5691305746, arrivals 88/150. -/
theorem cell11_arrivals :
    iter 88 5691305746 = 1 ∧ iter 150 51221751713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5691305746 ↔ P 51221751713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 5691305746 = iter 149 51221751713 := by
  decide +kernel
/-- Cell 12 at j = 2412: u = 7331 + 2412*8192 = 19766435, B = 11385466642, arrivals 162/216. -/
theorem cell12_arrivals :
    iter 162 11385466642 = 1 ∧ iter 216 102469199777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11385466642 ↔ P 102469199777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 11385466642 = iter 215 102469199777 := by
  decide +kernel
/-- Cell 13 at j = 2412: u = 3235 + 2412*16384 = 39521443, B = 22764351250, arrivals 190/220. -/
theorem cell13_arrivals :
    iter 190 22764351250 = 1 ∧ iter 220 204879161249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22764351250 ↔ P 204879161249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 22764351250 = iter 219 204879161249 := by
  decide +kernel
/-- Cell 14 at j = 2412: u = 11427 + 2412*32768 = 79047843, B = 45531557650, arrivals 191/121. -/
theorem cell14_arrivals :
    iter 191 45531557650 = 1 ∧ iter 121 409784018849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45531557650 ↔ P 409784018849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 45531557650 = iter 190 409784018849 := by
  decide +kernel
/-- Cell 16 at j = 2412: u = 27811 + 2412*131072 = 316173475, B = 182115921682, arrivals 212/109. -/
theorem cell16_arrivals :
    iter 212 182115921682 = 1 ∧ iter 109 1639043295137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182115921682 ↔ P 1639043295137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 182115921682 ≠ iter k 1639043295137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2412: u = 224419 + 2412*262144 = 632515747, B = 364329070354, arrivals 156/178. -/
theorem cell17_arrivals :
    iter 156 364329070354 = 1 ∧ iter 178 3278961633185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364329070354 ↔ P 3278961633185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 364329070354 = iter 177 3278961633185 := by
  decide +kernel
/-- Cell 18 at j = 2412: u = 93347 + 2412*524288 = 1264676003, B = 728453377810, arrivals 168/157. -/
theorem cell18_arrivals :
    iter 168 728453377810 = 1 ∧ iter 157 6556080400289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728453377810 ↔ P 6556080400289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 728453377810 ≠ iter k 6556080400289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2412: u = 409824419 + 2412*452984832 = 1093009239203, B = 629573321781010, arrivals 238/227. -/
theorem cell28_arrivals :
    iter 238 629573321781010 = 1 ∧ iter 227 5666159896029089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629573321781010 ↔ P 5666159896029089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 629573321781010 ≠ iter k 5666159896029089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2412: [2, 4, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11118610 ≠ iter k 100067489 ∧
    iter k 44469010 ≠ iter k 400221089 ∧
    iter k 2845404946 ≠ iter k 25608644513 ∧
    iter k 182115921682 ≠ iter k 1639043295137 ∧
    iter k 728453377810 ≠ iter k 6556080400289 ∧
    iter k 629573321781010 ≠ iter k 5666159896029089 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2412
