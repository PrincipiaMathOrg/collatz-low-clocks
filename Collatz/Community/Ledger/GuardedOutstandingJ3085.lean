set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3085.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3085, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3085 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3085.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3085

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










/-- Cell 0 at j = 3085: u = 0 + 3085*2 = 6170, B = 3554002, arrivals 125/114. -/
theorem cell0_arrivals :
    iter 125 3554002 = 1 ∧ iter 114 31986017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3554002 ↔ P 31986017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3554002 ≠ iter k 31986017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3085: u = 1 + 3085*4 = 12341, B = 7108498, arrivals 126/115. -/
theorem cell1_arrivals :
    iter 126 7108498 = 1 ∧ iter 115 63976481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7108498 ↔ P 63976481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7108498 ≠ iter k 63976481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3085: u = 7 + 3085*8 = 24687, B = 14219794, arrivals 108/184. -/
theorem cell2_arrivals :
    iter 108 14219794 = 1 ∧ iter 184 127978145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14219794 ↔ P 127978145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 14219794 = iter 183 127978145 := by
  decide +kernel
/-- Cell 3 at j = 3085: u = 11 + 3085*16 = 49371, B = 28437778, arrivals 128/185. -/
theorem cell3_arrivals :
    iter 128 28437778 = 1 ∧ iter 185 255940001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28437778 ↔ P 255940001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28437778 ≠ iter k 255940001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3085: u = 19 + 3085*32 = 98739, B = 56873746, arrivals 129/156. -/
theorem cell4_arrivals :
    iter 129 56873746 = 1 ∧ iter 156 511863713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56873746 ↔ P 511863713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56873746 ≠ iter k 511863713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3085: u = 3 + 3085*64 = 197443, B = 113727250, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 113727250 = 1 ∧ iter 195 1023545249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113727250 ↔ P 1023545249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 47. -/
theorem cell5_meet : iter 129 113727250 = iter 129 1023545249 := by
  decide +kernel
/-- Cell 6 at j = 3085: u = 99 + 3085*128 = 394979, B = 227507986, arrivals 120/139. -/
theorem cell6_arrivals :
    iter 120 227507986 = 1 ∧ iter 139 2047571873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227507986 ↔ P 2047571873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 227507986 ≠ iter k 2047571873 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3085: u = 35 + 3085*256 = 789795, B = 454922002, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 454922002 = 1 ∧ iter 89 4094298017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454922002 ↔ P 4094298017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 82, value 128. -/
theorem cell7_meet : iter 82 454922002 = iter 82 4094298017 := by
  decide +kernel
/-- Cell 8 at j = 3085: u = 419 + 3085*512 = 1579939, B = 910044946, arrivals 125/106. -/
theorem cell8_arrivals :
    iter 125 910044946 = 1 ∧ iter 106 8190404513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910044946 ↔ P 8190404513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 910044946 ≠ iter k 8190404513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3085: u = 675 + 3085*1024 = 3159715, B = 1819995922, arrivals 107/161. -/
theorem cell9_arrivals :
    iter 107 1819995922 = 1 ∧ iter 161 16379963297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1819995922 ↔ P 16379963297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 1819995922 = iter 160 16379963297 := by
  decide +kernel
/-- Cell 10 at j = 3085: u = 163 + 3085*2048 = 6318243, B = 3639308050, arrivals 124/200. -/
theorem cell10_arrivals :
    iter 124 3639308050 = 1 ∧ iter 200 32753772449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3639308050 ↔ P 32753772449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3639308050 = iter 199 32753772449 := by
  decide +kernel
/-- Cell 11 at j = 3085: u = 1187 + 3085*4096 = 12637347, B = 7279111954, arrivals 193/201. -/
theorem cell11_arrivals :
    iter 193 7279111954 = 1 ∧ iter 201 65512007585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7279111954 ↔ P 65512007585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7279111954 = iter 200 65512007585 := by
  decide +kernel
/-- Cell 12 at j = 3085: u = 7331 + 3085*8192 = 25279651, B = 14561079058, arrivals 164/178. -/
theorem cell12_arrivals :
    iter 164 14561079058 = 1 ∧ iter 178 131049711521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14561079058 ↔ P 131049711521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 14561079058 = iter 177 131049711521 := by
  decide +kernel
/-- Cell 13 at j = 3085: u = 3235 + 3085*16384 = 50547875, B = 29115576082, arrivals 184/165. -/
theorem cell13_arrivals :
    iter 184 29115576082 = 1 ∧ iter 165 262040184737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29115576082 ↔ P 262040184737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29115576082 ≠ iter k 262040184737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3085: u = 11427 + 3085*32768 = 101100707, B = 58234007314, arrivals 166/204. -/
theorem cell14_arrivals :
    iter 166 58234007314 = 1 ∧ iter 204 524106065825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58234007314 ↔ P 524106065825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 58234007314 = iter 203 524106065825 := by
  decide +kernel
/-- Cell 16 at j = 3085: u = 27811 + 3085*131072 = 404384931, B = 232925720338, arrivals 168/187. -/
theorem cell16_arrivals :
    iter 168 232925720338 = 1 ∧ iter 187 2096331483041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232925720338 ↔ P 2096331483041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232925720338 ≠ iter k 2096331483041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3085: u = 224419 + 3085*262144 = 808938659, B = 465948667666, arrivals 115/183. -/
theorem cell17_arrivals :
    iter 115 465948667666 = 1 ∧ iter 183 4193538008993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465948667666 ↔ P 4193538008993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 465948667666 = iter 182 4193538008993 := by
  decide +kernel
/-- Cell 18 at j = 3085: u = 93347 + 3085*524288 = 1617521827, B = 931692572434, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 931692572434 = 1 ∧ iter 216 8385233151905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931692572434 ↔ P 8385233151905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 45025085. -/
theorem cell18_meet : iter 92 931692572434 = iter 92 8385233151905 := by
  decide +kernel
/-- Cell 28 at j = 3085: u = 409824419 + 3085*452984832 = 1397868031139, B = 805171985936146, arrivals 175/400. -/
theorem cell28_arrivals :
    iter 175 805171985936146 = 1 ∧ iter 400 7246547873425313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805171985936146 ↔ P 7246547873425313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 805171985936146 ≠ iter k 7246547873425313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3085: [0, 1, 3, 4, 6, 8, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3554002 ≠ iter k 31986017 ∧
    iter k 7108498 ≠ iter k 63976481 ∧
    iter k 28437778 ≠ iter k 255940001 ∧
    iter k 56873746 ≠ iter k 511863713 ∧
    iter k 227507986 ≠ iter k 2047571873 ∧
    iter k 910044946 ≠ iter k 8190404513 ∧
    iter k 29115576082 ≠ iter k 262040184737 ∧
    iter k 232925720338 ≠ iter k 2096331483041 ∧
    iter k 805171985936146 ≠ iter k 7246547873425313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3085
