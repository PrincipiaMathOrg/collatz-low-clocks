set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2242.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2242, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2242 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2242.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2242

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










/-- Cell 0 at j = 2242: u = 0 + 2242*2 = 4484, B = 2582866, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2582866 = 1 ∧ iter 142 23245793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2582866 ↔ P 23245793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 698951. -/
theorem cell0_meet : iter 32 2582866 = iter 32 23245793 := by
  decide +kernel
/-- Cell 1 at j = 2242: u = 1 + 2242*4 = 8969, B = 5166226, arrivals 116/116. -/
theorem cell1_arrivals :
    iter 116 5166226 = 1 ∧ iter 116 46496033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5166226 ↔ P 46496033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 1460. -/
theorem cell1_meet : iter 53 5166226 = iter 53 46496033 := by
  decide +kernel
/-- Cell 2 at j = 2242: u = 7 + 2242*8 = 17943, B = 10335250, arrivals 106/125. -/
theorem cell2_arrivals :
    iter 106 10335250 = 1 ∧ iter 125 93017249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10335250 ↔ P 93017249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10335250 ≠ iter k 93017249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2242: u = 11 + 2242*16 = 35883, B = 20668690, arrivals 145/80. -/
theorem cell3_arrivals :
    iter 145 20668690 = 1 ∧ iter 80 186018209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20668690 ↔ P 186018209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20668690 ≠ iter k 186018209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2242: u = 19 + 2242*32 = 71763, B = 41335570, arrivals 119/108. -/
theorem cell4_arrivals :
    iter 119 41335570 = 1 ∧ iter 108 372020129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41335570 ↔ P 372020129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41335570 ≠ iter k 372020129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2242: u = 3 + 2242*64 = 143491, B = 82650898, arrivals 147/74. -/
theorem cell5_arrivals :
    iter 147 82650898 = 1 ∧ iter 74 743858081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82650898 ↔ P 743858081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82650898 ≠ iter k 743858081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2242: u = 99 + 2242*128 = 287075, B = 165355282, arrivals 83/186. -/
theorem cell6_arrivals :
    iter 83 165355282 = 1 ∧ iter 186 1488197537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165355282 ↔ P 1488197537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 165355282 ≠ iter k 1488197537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2242: u = 35 + 2242*256 = 573987, B = 330616594, arrivals 160/168. -/
theorem cell7_arrivals :
    iter 160 330616594 = 1 ∧ iter 168 2975549345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330616594 ↔ P 2975549345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 330616594 = iter 167 2975549345 := by
  decide +kernel
/-- Cell 8 at j = 2242: u = 419 + 2242*512 = 1148323, B = 661434130, arrivals 158/85. -/
theorem cell8_arrivals :
    iter 158 661434130 = 1 ∧ iter 85 5952907169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661434130 ↔ P 5952907169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 661434130 ≠ iter k 5952907169 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2242: u = 675 + 2242*1024 = 2296483, B = 1322774290, arrivals 113/151. -/
theorem cell9_arrivals :
    iter 113 1322774290 = 1 ∧ iter 151 11904968609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1322774290 ↔ P 11904968609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1322774290 = iter 150 11904968609 := by
  decide +kernel
/-- Cell 10 at j = 2242: u = 163 + 2242*2048 = 4591779, B = 2644864786, arrivals 152/144. -/
theorem cell10_arrivals :
    iter 152 2644864786 = 1 ∧ iter 144 23803783073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2644864786 ↔ P 23803783073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2644864786 = iter 151 23803783073 := by
  decide +kernel
/-- Cell 11 at j = 2242: u = 1187 + 2242*4096 = 9184419, B = 5290225426, arrivals 153/191. -/
theorem cell11_arrivals :
    iter 153 5290225426 = 1 ∧ iter 191 47612028833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5290225426 ↔ P 47612028833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5290225426 = iter 190 47612028833 := by
  decide +kernel
/-- Cell 12 at j = 2242: u = 7331 + 2242*8192 = 18373795, B = 10583306002, arrivals 192/238. -/
theorem cell12_arrivals :
    iter 192 10583306002 = 1 ∧ iter 238 95249754017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10583306002 ↔ P 95249754017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 237, value 2. -/
theorem cell12_meet : iter 237 10583306002 = iter 237 95249754017 := by
  decide +kernel
/-- Cell 13 at j = 2242: u = 3235 + 2242*16384 = 36736163, B = 21160029970, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 21160029970 = 1 ∧ iter 174 190440269729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21160029970 ↔ P 190440269729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 168137. -/
theorem cell13_meet : iter 74 21160029970 = iter 74 190440269729 := by
  decide +kernel
/-- Cell 14 at j = 2242: u = 11427 + 2242*32768 = 73477283, B = 42322915090, arrivals 221/102. -/
theorem cell14_arrivals :
    iter 221 42322915090 = 1 ∧ iter 102 380906235809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42322915090 ↔ P 380906235809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42322915090 ≠ iter k 380906235809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2242: u = 27811 + 2242*131072 = 293891235, B = 169281351442, arrivals 242/223. -/
theorem cell16_arrivals :
    iter 242 169281351442 = 1 ∧ iter 223 1523532162977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169281351442 ↔ P 1523532162977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 169281351442 ≠ iter k 1523532162977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2242: u = 224419 + 2242*262144 = 587951267, B = 338659929874, arrivals 121/300. -/
theorem cell17_arrivals :
    iter 121 338659929874 = 1 ∧ iter 300 3047939368865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338659929874 ↔ P 3047939368865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 338659929874 ≠ iter k 3047939368865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2242: u = 93347 + 2242*524288 = 1175547043, B = 677115096850, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 677115096850 = 1 ∧ iter 168 6094035871649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677115096850 ↔ P 6094035871649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 452940923. -/
theorem cell18_meet : iter 47 677115096850 = iter 47 6094035871649 := by
  decide +kernel
/-- Cell 28 at j = 2242: u = 409824419 + 2242*452984832 = 1016001817763, B = 585217047031570, arrivals 249/230. -/
theorem cell28_arrivals :
    iter 249 585217047031570 = 1 ∧ iter 230 5266953423284129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585217047031570 ↔ P 5266953423284129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 585217047031570 ≠ iter k 5266953423284129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2242: [2, 3, 4, 5, 6, 8, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10335250 ≠ iter k 93017249 ∧
    iter k 20668690 ≠ iter k 186018209 ∧
    iter k 41335570 ≠ iter k 372020129 ∧
    iter k 82650898 ≠ iter k 743858081 ∧
    iter k 165355282 ≠ iter k 1488197537 ∧
    iter k 661434130 ≠ iter k 5952907169 ∧
    iter k 42322915090 ≠ iter k 380906235809 ∧
    iter k 169281351442 ≠ iter k 1523532162977 ∧
    iter k 338659929874 ≠ iter k 3047939368865 ∧
    iter k 585217047031570 ≠ iter k 5266953423284129 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2242
