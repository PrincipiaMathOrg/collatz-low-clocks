set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3024.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3024, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3024 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3024.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3024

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










/-- Cell 0 at j = 3024: u = 0 + 3024*2 = 6048, B = 3483730, arrivals 106/87. -/
theorem cell0_arrivals :
    iter 106 3483730 = 1 ∧ iter 87 31353569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3483730 ↔ P 31353569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3483730 ≠ iter k 31353569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3024: u = 1 + 3024*4 = 12097, B = 6967954, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 6967954 = 1 ∧ iter 110 62711585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6967954 ↔ P 62711585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 530327. -/
theorem cell1_meet : iter 37 6967954 = iter 37 62711585 := by
  decide +kernel
/-- Cell 2 at j = 3024: u = 7 + 3024*8 = 24199, B = 13938706, arrivals 127/146. -/
theorem cell2_arrivals :
    iter 127 13938706 = 1 ∧ iter 146 125448353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13938706 ↔ P 125448353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13938706 ≠ iter k 125448353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3024: u = 11 + 3024*16 = 48395, B = 27875602, arrivals 90/109. -/
theorem cell3_arrivals :
    iter 90 27875602 = 1 ∧ iter 109 250880417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27875602 ↔ P 250880417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27875602 ≠ iter k 250880417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3024: u = 19 + 3024*32 = 96787, B = 55749394, arrivals 121/110. -/
theorem cell4_arrivals :
    iter 121 55749394 = 1 ∧ iter 110 501744545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55749394 ↔ P 501744545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55749394 ≠ iter k 501744545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3024: u = 3 + 3024*64 = 193539, B = 111478546, arrivals 130/111. -/
theorem cell5_arrivals :
    iter 130 111478546 = 1 ∧ iter 111 1003306913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111478546 ↔ P 1003306913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111478546 ≠ iter k 1003306913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3024: u = 99 + 3024*128 = 387171, B = 223010578, arrivals 112/169. -/
theorem cell6_arrivals :
    iter 112 223010578 = 1 ∧ iter 169 2007095201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223010578 ↔ P 2007095201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223010578 ≠ iter k 2007095201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3024: u = 35 + 3024*256 = 774179, B = 445927186, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 445927186 = 1 ∧ iter 113 4013344673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445927186 ↔ P 4013344673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44643071. -/
theorem cell7_meet : iter 16 445927186 = iter 16 4013344673 := by
  decide +kernel
/-- Cell 8 at j = 3024: u = 419 + 3024*512 = 1548707, B = 892055314, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 892055314 = 1 ∧ iter 125 8028497825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892055314 ↔ P 8028497825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 66979694. -/
theorem cell8_meet : iter 18 892055314 = iter 18 8028497825 := by
  decide +kernel
/-- Cell 9 at j = 3024: u = 675 + 3024*1024 = 3097251, B = 1784016658, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1784016658 = 1 ∧ iter 180 16056149921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1784016658 ↔ P 16056149921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 15893759. -/
theorem cell9_meet : iter 29 1784016658 = iter 29 16056149921 := by
  decide +kernel
/-- Cell 10 at j = 3024: u = 163 + 3024*2048 = 6193315, B = 3567349522, arrivals 97/219. -/
theorem cell10_arrivals :
    iter 97 3567349522 = 1 ∧ iter 219 32106145697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3567349522 ↔ P 32106145697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3567349522 = iter 218 32106145697 := by
  decide +kernel
/-- Cell 11 at j = 3024: u = 1187 + 3024*4096 = 12387491, B = 7135194898, arrivals 117/182. -/
theorem cell11_arrivals :
    iter 117 7135194898 = 1 ∧ iter 182 64216754081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7135194898 ↔ P 64216754081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7135194898 ≠ iter k 64216754081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3024: u = 7331 + 3024*8192 = 24779939, B = 14273244946, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 14273244946 = 1 ∧ iter 118 128459204513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14273244946 ↔ P 128459204513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 103, value 38. -/
theorem cell12_meet : iter 103 14273244946 = iter 103 128459204513 := by
  decide +kernel
/-- Cell 13 at j = 3024: u = 3235 + 3024*16384 = 49548451, B = 28539907858, arrivals 195/157. -/
theorem cell13_arrivals :
    iter 195 28539907858 = 1 ∧ iter 157 256859170721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28539907858 ↔ P 256859170721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 28539907858 = iter 194 256859170721 := by
  decide +kernel
/-- Cell 14 at j = 3024: u = 11427 + 3024*32768 = 99101859, B = 57082670866, arrivals 196/185. -/
theorem cell14_arrivals :
    iter 196 57082670866 = 1 ∧ iter 185 513744037793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57082670866 ↔ P 513744037793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57082670866 ≠ iter k 513744037793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3024: u = 27811 + 3024*131072 = 396389539, B = 228320374546, arrivals 141/125. -/
theorem cell16_arrivals :
    iter 141 228320374546 = 1 ∧ iter 125 2054883370913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228320374546 ↔ P 2054883370913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 140, value 2. -/
theorem cell16_meet : iter 140 228320374546 = iter 140 2054883370913 := by
  decide +kernel
/-- Cell 17 at j = 3024: u = 224419 + 3024*262144 = 792947875, B = 456737976082, arrivals 123/180. -/
theorem cell17_arrivals :
    iter 123 456737976082 = 1 ∧ iter 180 4110641784737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456737976082 ↔ P 4110641784737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 456737976082 ≠ iter k 4110641784737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3024: u = 93347 + 3024*524288 = 1585540259, B = 913271189266, arrivals 208/124. -/
theorem cell18_arrivals :
    iter 208 913271189266 = 1 ∧ iter 124 8219440703393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913271189266 ↔ P 8219440703393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 913271189266 = iter 207 8219440703393 := by
  decide +kernel
/-- Cell 28 at j = 3024: u = 409824419 + 3024*452984832 = 1370235956387, B = 789255910878994, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 789255910878994 = 1 ∧ iter 297 7103303197910945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789255910878994 ↔ P 7103303197910945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 9280458947. -/
theorem cell28_meet : iter 56 789255910878994 = iter 56 7103303197910945 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3024: [0, 2, 3, 4, 5, 6, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3483730 ≠ iter k 31353569 ∧
    iter k 13938706 ≠ iter k 125448353 ∧
    iter k 27875602 ≠ iter k 250880417 ∧
    iter k 55749394 ≠ iter k 501744545 ∧
    iter k 111478546 ≠ iter k 1003306913 ∧
    iter k 223010578 ≠ iter k 2007095201 ∧
    iter k 7135194898 ≠ iter k 64216754081 ∧
    iter k 57082670866 ≠ iter k 513744037793 ∧
    iter k 456737976082 ≠ iter k 4110641784737 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3024
