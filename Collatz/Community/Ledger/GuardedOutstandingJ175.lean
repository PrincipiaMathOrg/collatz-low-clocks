set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 175.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 175, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 175 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 175.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ175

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










/-- Cell 0 at j = 175: u = 0 + 175*2 = 350, B = 201682, arrivals 51/113. -/
theorem cell0_arrivals :
    iter 51 201682 = 1 ∧ iter 113 1815137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201682 ↔ P 1815137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 201682 = iter 112 1815137 := by
  decide +kernel
/-- Cell 1 at j = 175: u = 1 + 175*4 = 701, B = 403858, arrivals 49/152. -/
theorem cell1_arrivals :
    iter 49 403858 = 1 ∧ iter 152 3634721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403858 ↔ P 3634721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 403858 ≠ iter k 3634721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 175: u = 7 + 175*8 = 1407, B = 810514, arrivals 126/145. -/
theorem cell2_arrivals :
    iter 126 810514 = 1 ∧ iter 145 7294625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810514 ↔ P 7294625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 810514 ≠ iter k 7294625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 175: u = 11 + 175*16 = 2811, B = 1619218, arrivals 62/70. -/
theorem cell3_arrivals :
    iter 62 1619218 = 1 ∧ iter 70 14572961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1619218 ↔ P 14572961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 2. -/
theorem cell3_meet : iter 69 1619218 = iter 69 14572961 := by
  decide +kernel
/-- Cell 4 at j = 175: u = 19 + 175*32 = 5619, B = 3236626, arrivals 193/82. -/
theorem cell4_arrivals :
    iter 193 3236626 = 1 ∧ iter 82 29129633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3236626 ↔ P 29129633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3236626 ≠ iter k 29129633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 175: u = 3 + 175*64 = 11203, B = 6453010, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 6453010 = 1 ∧ iter 102 58077089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6453010 ↔ P 58077089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 47, value 1048934. -/
theorem cell5_meet : iter 47 6453010 = iter 47 58077089 := by
  decide +kernel
/-- Cell 6 at j = 175: u = 99 + 175*128 = 22499, B = 12959506, arrivals 73/81. -/
theorem cell6_arrivals :
    iter 73 12959506 = 1 ∧ iter 81 116635553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12959506 ↔ P 116635553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 80, value 2. -/
theorem cell6_meet : iter 80 12959506 = iter 80 116635553 := by
  decide +kernel
/-- Cell 7 at j = 175: u = 35 + 175*256 = 44835, B = 25825042, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 25825042 = 1 ∧ iter 150 232425377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25825042 ↔ P 232425377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 5817197. -/
theorem cell7_meet : iter 18 25825042 = iter 18 232425377 := by
  decide +kernel
/-- Cell 8 at j = 175: u = 419 + 175*512 = 90019, B = 51851026, arrivals 151/159. -/
theorem cell8_arrivals :
    iter 151 51851026 = 1 ∧ iter 159 466659233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51851026 ↔ P 466659233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 51851026 = iter 158 466659233 := by
  decide +kernel
/-- Cell 9 at j = 175: u = 675 + 175*1024 = 179875, B = 103608082, arrivals 141/136. -/
theorem cell9_arrivals :
    iter 141 103608082 = 1 ∧ iter 136 932472737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103608082 ↔ P 932472737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 103608082 ≠ iter k 932472737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 175: u = 163 + 175*2048 = 358563, B = 206532370, arrivals 199/123. -/
theorem cell10_arrivals :
    iter 199 206532370 = 1 ∧ iter 123 1858791329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206532370 ↔ P 1858791329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 198, value 2. -/
theorem cell10_meet : iter 198 206532370 = iter 198 1858791329 := by
  decide +kernel
/-- Cell 11 at j = 175: u = 1187 + 175*4096 = 717987, B = 413560594, arrivals 124/143. -/
theorem cell11_arrivals :
    iter 124 413560594 = 1 ∧ iter 143 3722045345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413560594 ↔ P 3722045345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 413560594 ≠ iter k 3722045345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 175: u = 7331 + 175*8192 = 1440931, B = 829976338, arrivals 136/125. -/
theorem cell12_arrivals :
    iter 136 829976338 = 1 ∧ iter 125 7469787041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829976338 ↔ P 7469787041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 829976338 ≠ iter k 7469787041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 175: u = 3235 + 175*16384 = 2870435, B = 1653370642, arrivals 164/202. -/
theorem cell13_arrivals :
    iter 164 1653370642 = 1 ∧ iter 202 14880335777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1653370642 ↔ P 14880335777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 1653370642 = iter 201 14880335777 := by
  decide +kernel
/-- Cell 14 at j = 175: u = 11427 + 175*32768 = 5745827, B = 3309596434, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 3309596434 = 1 ∧ iter 141 29786367905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3309596434 ↔ P 29786367905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 374015. -/
theorem cell14_meet : iter 67 3309596434 = iter 67 29786367905 := by
  decide +kernel
/-- Cell 16 at j = 175: u = 27811 + 175*131072 = 22965411, B = 13228076818, arrivals 140/186. -/
theorem cell16_arrivals :
    iter 140 13228076818 = 1 ∧ iter 186 119052691361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13228076818 ↔ P 119052691361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 13228076818 = iter 185 119052691361 := by
  decide +kernel
/-- Cell 17 at j = 175: u = 224419 + 175*262144 = 46099619, B = 26553380626, arrivals 144/160. -/
theorem cell17_arrivals :
    iter 144 26553380626 = 1 ∧ iter 160 238980425633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26553380626 ↔ P 238980425633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 26553380626 = iter 159 238980425633 := by
  decide +kernel
/-- Cell 18 at j = 175: u = 93347 + 175*524288 = 91843747, B = 52901998354, arrivals 161/161. -/
theorem cell18_arrivals :
    iter 161 52901998354 = 1 ∧ iter 161 476117985185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52901998354 ↔ P 476117985185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 94, value 213050. -/
theorem cell18_meet : iter 94 52901998354 = iter 94 476117985185 := by
  decide +kernel
/-- Cell 28 at j = 175: u = 409824419 + 175*452984832 = 79682170019, B = 45896929931026, arrivals 204/234. -/
theorem cell28_arrivals :
    iter 204 45896929931026 = 1 ∧ iter 234 413072369379233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45896929931026 ↔ P 413072369379233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 45896929931026 = iter 233 413072369379233 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 175: [1, 2, 4, 9, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 403858 ≠ iter k 3634721 ∧
    iter k 810514 ≠ iter k 7294625 ∧
    iter k 3236626 ≠ iter k 29129633 ∧
    iter k 103608082 ≠ iter k 932472737 ∧
    iter k 413560594 ≠ iter k 3722045345 ∧
    iter k 829976338 ≠ iter k 7469787041 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ175
