set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1980.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1980, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1980 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1980.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1980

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










/-- Cell 0 at j = 1980: u = 0 + 1980*2 = 3960, B = 2281042, arrivals 61/126. -/
theorem cell0_arrivals :
    iter 61 2281042 = 1 ∧ iter 126 20529377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2281042 ↔ P 20529377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2281042 ≠ iter k 20529377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1980: u = 1 + 1980*4 = 7921, B = 4562578, arrivals 119/92. -/
theorem cell1_arrivals :
    iter 119 4562578 = 1 ∧ iter 92 41063201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4562578 ↔ P 41063201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4562578 ≠ iter k 41063201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1980: u = 7 + 1980*8 = 15847, B = 9127954, arrivals 185/174. -/
theorem cell2_arrivals :
    iter 185 9127954 = 1 ∧ iter 174 82151585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9127954 ↔ P 82151585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9127954 ≠ iter k 82151585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1980: u = 11 + 1980*16 = 31691, B = 18254098, arrivals 110/129. -/
theorem cell3_arrivals :
    iter 110 18254098 = 1 ∧ iter 129 164286881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18254098 ↔ P 164286881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18254098 ≠ iter k 164286881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1980: u = 19 + 1980*32 = 63379, B = 36506386, arrivals 114/114. -/
theorem cell4_arrivals :
    iter 114 36506386 = 1 ∧ iter 114 328557473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36506386 ↔ P 328557473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 3469169. -/
theorem cell4_meet : iter 24 36506386 = iter 24 328557473 := by
  decide +kernel
/-- Cell 5 at j = 1980: u = 3 + 1980*64 = 126723, B = 72992530, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 72992530 = 1 ∧ iter 96 656932769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72992530 ↔ P 656932769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 1463150. -/
theorem cell5_meet : iter 31 72992530 = iter 31 656932769 := by
  decide +kernel
/-- Cell 6 at j = 1980: u = 99 + 1980*128 = 253539, B = 146038546, arrivals 151/86. -/
theorem cell6_arrivals :
    iter 151 146038546 = 1 ∧ iter 86 1314346913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146038546 ↔ P 1314346913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146038546 ≠ iter k 1314346913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1980: u = 35 + 1980*256 = 506915, B = 291983122, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 291983122 = 1 ∧ iter 152 2627848097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291983122 ↔ P 2627848097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29231282. -/
theorem cell7_meet : iter 16 291983122 = iter 16 2627848097 := by
  decide +kernel
/-- Cell 8 at j = 1980: u = 419 + 1980*512 = 1014179, B = 584167186, arrivals 118/172. -/
theorem cell8_arrivals :
    iter 118 584167186 = 1 ∧ iter 172 5257504673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584167186 ↔ P 5257504673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 171, value 2. -/
theorem cell8_meet : iter 171 584167186 = iter 171 5257504673 := by
  decide +kernel
/-- Cell 9 at j = 1980: u = 675 + 1980*1024 = 2028195, B = 1168240402, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1168240402 = 1 ∧ iter 119 10514163617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168240402 ↔ P 10514163617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 17624. -/
theorem cell9_meet : iter 81 1168240402 = iter 81 10514163617 := by
  decide +kernel
/-- Cell 10 at j = 1980: u = 163 + 1980*2048 = 4055203, B = 2335797010, arrivals 136/101. -/
theorem cell10_arrivals :
    iter 136 2335797010 = 1 ∧ iter 101 21022173089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2335797010 ↔ P 21022173089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2335797010 ≠ iter k 21022173089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1980: u = 1187 + 1980*4096 = 8111267, B = 4672089874, arrivals 118/183. -/
theorem cell11_arrivals :
    iter 118 4672089874 = 1 ∧ iter 183 42048808865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4672089874 ↔ P 42048808865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4672089874 ≠ iter k 42048808865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1980: u = 7331 + 1980*8192 = 16227491, B = 9347034898, arrivals 184/249. -/
theorem cell12_arrivals :
    iter 184 9347034898 = 1 ∧ iter 249 84123314081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9347034898 ↔ P 84123314081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9347034898 ≠ iter k 84123314081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1980: u = 3235 + 1980*16384 = 32443555, B = 18687487762, arrivals 139/139. -/
theorem cell13_arrivals :
    iter 139 18687487762 = 1 ∧ iter 139 168187389857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18687487762 ↔ P 168187389857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 84378881. -/
theorem cell13_meet : iter 49 18687487762 = iter 49 168187389857 := by
  decide +kernel
/-- Cell 14 at j = 1980: u = 11427 + 1980*32768 = 64892067, B = 37377830674, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 37377830674 = 1 ∧ iter 121 336400476065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37377830674 ↔ P 336400476065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 74. -/
theorem cell14_meet : iter 105 37377830674 = iter 105 336400476065 := by
  decide +kernel
/-- Cell 16 at j = 1980: u = 27811 + 1980*131072 = 259550371, B = 149501013778, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 149501013778 = 1 ∧ iter 161 1345509124001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149501013778 ↔ P 1345509124001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 332975162. -/
theorem cell16_meet : iter 31 149501013778 = iter 31 1345509124001 := by
  decide +kernel
/-- Cell 17 at j = 1980: u = 224419 + 1980*262144 = 519269539, B = 299099254546, arrivals 127/127. -/
theorem cell17_arrivals :
    iter 127 299099254546 = 1 ∧ iter 127 2691893290913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299099254546 ↔ P 2691893290913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 497. -/
theorem cell17_meet : iter 110 299099254546 = iter 110 2691893290913 := by
  decide +kernel
/-- Cell 18 at j = 1980: u = 93347 + 1980*524288 = 1038183587, B = 597993746194, arrivals 331/258. -/
theorem cell18_arrivals :
    iter 331 597993746194 = 1 ∧ iter 258 5381943715745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597993746194 ↔ P 5381943715745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 597993746194 ≠ iter k 5381943715745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1980: u = 409824419 + 1980*452984832 = 897319791779, B = 516856200064786, arrivals 260/263. -/
theorem cell28_arrivals :
    iter 260 516856200064786 = 1 ∧ iter 263 4651705800583073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516856200064786 ↔ P 4651705800583073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 516856200064786 ≠ iter k 4651705800583073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1980: [0, 1, 2, 3, 6, 10, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2281042 ≠ iter k 20529377 ∧
    iter k 4562578 ≠ iter k 41063201 ∧
    iter k 9127954 ≠ iter k 82151585 ∧
    iter k 18254098 ≠ iter k 164286881 ∧
    iter k 146038546 ≠ iter k 1314346913 ∧
    iter k 2335797010 ≠ iter k 21022173089 ∧
    iter k 4672089874 ≠ iter k 42048808865 ∧
    iter k 9347034898 ≠ iter k 84123314081 ∧
    iter k 597993746194 ≠ iter k 5381943715745 ∧
    iter k 516856200064786 ≠ iter k 4651705800583073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1980
