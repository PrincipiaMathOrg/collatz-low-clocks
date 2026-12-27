set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 582.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 582, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 582 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 582.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ582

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










/-- Cell 0 at j = 582: u = 0 + 582*2 = 1164, B = 670546, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 670546 = 1 ∧ iter 91 6034913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670546 ↔ P 6034913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 181460. -/
theorem cell0_meet : iter 32 670546 = iter 32 6034913 := by
  decide +kernel
/-- Cell 1 at j = 582: u = 1 + 582*4 = 2329, B = 1341586, arrivals 168/65. -/
theorem cell1_arrivals :
    iter 168 1341586 = 1 ∧ iter 65 12074273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1341586 ↔ P 12074273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1341586 ≠ iter k 12074273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 582: u = 7 + 582*8 = 4663, B = 2685970, arrivals 66/93. -/
theorem cell2_arrivals :
    iter 66 2685970 = 1 ∧ iter 93 24173729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2685970 ↔ P 24173729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2685970 ≠ iter k 24173729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 582: u = 11 + 582*16 = 9323, B = 5370130, arrivals 70/143. -/
theorem cell3_arrivals :
    iter 70 5370130 = 1 ∧ iter 143 48331169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5370130 ↔ P 48331169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5370130 ≠ iter k 48331169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 582: u = 19 + 582*32 = 18643, B = 10738450, arrivals 106/125. -/
theorem cell4_arrivals :
    iter 106 10738450 = 1 ∧ iter 125 96646049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10738450 ↔ P 96646049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10738450 ≠ iter k 96646049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 582: u = 3 + 582*64 = 37251, B = 21456658, arrivals 99/126. -/
theorem cell5_arrivals :
    iter 99 21456658 = 1 ∧ iter 126 193109921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21456658 ↔ P 193109921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21456658 ≠ iter k 193109921 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 582: u = 99 + 582*128 = 74595, B = 42966802, arrivals 100/154. -/
theorem cell6_arrivals :
    iter 100 42966802 = 1 ∧ iter 154 386701217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42966802 ↔ P 386701217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 42966802 = iter 153 386701217 := by
  decide +kernel
/-- Cell 7 at j = 582: u = 35 + 582*256 = 149027, B = 85839634, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 85839634 = 1 ∧ iter 98 772556705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85839634 ↔ P 772556705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 1010. -/
theorem cell7_meet : iter 56 85839634 = iter 56 772556705 := by
  decide +kernel
/-- Cell 8 at j = 582: u = 419 + 582*512 = 298403, B = 171880210, arrivals 129/121. -/
theorem cell8_arrivals :
    iter 129 171880210 = 1 ∧ iter 121 1546921889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171880210 ↔ P 1546921889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 171880210 = iter 128 1546921889 := by
  decide +kernel
/-- Cell 9 at j = 582: u = 675 + 582*1024 = 596643, B = 343666450, arrivals 149/252. -/
theorem cell9_arrivals :
    iter 149 343666450 = 1 ∧ iter 252 3092998049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343666450 ↔ P 3092998049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 343666450 ≠ iter k 3092998049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 582: u = 163 + 582*2048 = 1192099, B = 686649106, arrivals 158/234. -/
theorem cell10_arrivals :
    iter 158 686649106 = 1 ∧ iter 234 6179841953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686649106 ↔ P 6179841953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 233, value 2. -/
theorem cell10_meet : iter 233 686649106 = iter 233 6179841953 := by
  decide +kernel
/-- Cell 11 at j = 582: u = 1187 + 582*4096 = 2385059, B = 1373794066, arrivals 102/186. -/
theorem cell11_arrivals :
    iter 102 1373794066 = 1 ∧ iter 186 12364146593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1373794066 ↔ P 12364146593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 1373794066 = iter 185 12364146593 := by
  decide +kernel
/-- Cell 12 at j = 582: u = 7331 + 582*8192 = 4775075, B = 2750443282, arrivals 141/160. -/
theorem cell12_arrivals :
    iter 141 2750443282 = 1 ∧ iter 160 24753989537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2750443282 ↔ P 24753989537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2750443282 ≠ iter k 24753989537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 582: u = 3235 + 582*16384 = 9538723, B = 5494304530, arrivals 161/123. -/
theorem cell13_arrivals :
    iter 161 5494304530 = 1 ∧ iter 123 49448740769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5494304530 ↔ P 49448740769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 5494304530 = iter 160 49448740769 := by
  decide +kernel
/-- Cell 14 at j = 582: u = 11427 + 582*32768 = 19082403, B = 10991464210, arrivals 162/162. -/
theorem cell14_arrivals :
    iter 162 10991464210 = 1 ∧ iter 162 98923177889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10991464210 ↔ P 98923177889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 38. -/
theorem cell14_meet : iter 147 10991464210 = iter 147 98923177889 := by
  decide +kernel
/-- Cell 16 at j = 582: u = 27811 + 582*131072 = 76311715, B = 43955547922, arrivals 164/240. -/
theorem cell16_arrivals :
    iter 164 43955547922 = 1 ∧ iter 240 395599931297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43955547922 ↔ P 395599931297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 239, value 2. -/
theorem cell16_meet : iter 239 43955547922 = iter 239 395599931297 := by
  decide +kernel
/-- Cell 17 at j = 582: u = 224419 + 582*262144 = 152792227, B = 88008322834, arrivals 119/165. -/
theorem cell17_arrivals :
    iter 119 88008322834 = 1 ∧ iter 165 792074905505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88008322834 ↔ P 792074905505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 88008322834 = iter 164 792074905505 := by
  decide +kernel
/-- Cell 18 at j = 582: u = 93347 + 582*524288 = 305228963, B = 175811882770, arrivals 166/112. -/
theorem cell18_arrivals :
    iter 166 175811882770 = 1 ∧ iter 112 1582306944929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175811882770 ↔ P 1582306944929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 175811882770 = iter 165 1582306944929 := by
  decide +kernel
/-- Cell 28 at j = 582: u = 409824419 + 582*452984832 = 264046996643, B = 152091070066450, arrivals 255/209. -/
theorem cell28_arrivals :
    iter 255 152091070066450 = 1 ∧ iter 209 1368819630598049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152091070066450 ↔ P 1368819630598049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 152091070066450 = iter 254 1368819630598049 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 582: [1, 2, 3, 4, 5, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1341586 ≠ iter k 12074273 ∧
    iter k 2685970 ≠ iter k 24173729 ∧
    iter k 5370130 ≠ iter k 48331169 ∧
    iter k 10738450 ≠ iter k 96646049 ∧
    iter k 21456658 ≠ iter k 193109921 ∧
    iter k 343666450 ≠ iter k 3092998049 ∧
    iter k 2750443282 ≠ iter k 24753989537 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ582
