set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3110.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3110, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3110 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3110.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3110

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










/-- Cell 0 at j = 3110: u = 0 + 3110*2 = 6220, B = 3582802, arrivals 163/133. -/
theorem cell0_arrivals :
    iter 163 3582802 = 1 ∧ iter 133 32245217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3582802 ↔ P 32245217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3582802 = iter 162 32245217 := by
  decide +kernel
/-- Cell 1 at j = 3110: u = 1 + 3110*4 = 12441, B = 7166098, arrivals 172/96. -/
theorem cell1_arrivals :
    iter 172 7166098 = 1 ∧ iter 96 64494881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7166098 ↔ P 64494881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7166098 = iter 171 64494881 := by
  decide +kernel
/-- Cell 2 at j = 3110: u = 7 + 3110*8 = 24887, B = 14334994, arrivals 70/184. -/
theorem cell2_arrivals :
    iter 70 14334994 = 1 ∧ iter 184 129014945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14334994 ↔ P 129014945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 14334994 = iter 183 129014945 := by
  decide +kernel
/-- Cell 3 at j = 3110: u = 11 + 3110*16 = 49771, B = 28668178, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 28668178 = 1 ∧ iter 174 258013601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28668178 ↔ P 258013601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 2298638. -/
theorem cell3_meet : iter 29 28668178 = iter 29 258013601 := by
  decide +kernel
/-- Cell 4 at j = 3110: u = 19 + 3110*32 = 99539, B = 57334546, arrivals 213/148. -/
theorem cell4_arrivals :
    iter 213 57334546 = 1 ∧ iter 148 516010913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57334546 ↔ P 516010913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57334546 ≠ iter k 516010913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3110: u = 3 + 3110*64 = 199043, B = 114648850, arrivals 138/100. -/
theorem cell5_arrivals :
    iter 138 114648850 = 1 ∧ iter 100 1031839649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114648850 ↔ P 1031839649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 114648850 = iter 137 1031839649 := by
  decide +kernel
/-- Cell 6 at j = 3110: u = 99 + 3110*128 = 398179, B = 229351186, arrivals 150/242. -/
theorem cell6_arrivals :
    iter 150 229351186 = 1 ∧ iter 242 2064160673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229351186 ↔ P 2064160673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 241, value 2. -/
theorem cell6_meet : iter 241 229351186 = iter 241 2064160673 := by
  decide +kernel
/-- Cell 7 at j = 3110: u = 35 + 3110*256 = 796195, B = 458608402, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 458608402 = 1 ∧ iter 78 4127475617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458608402 ↔ P 4127475617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 63, value 3413. -/
theorem cell7_meet : iter 63 458608402 = iter 63 4127475617 := by
  decide +kernel
/-- Cell 8 at j = 3110: u = 419 + 3110*512 = 1592739, B = 917417746, arrivals 179/133. -/
theorem cell8_arrivals :
    iter 179 917417746 = 1 ∧ iter 133 8256759713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917417746 ↔ P 8256759713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 917417746 = iter 178 8256759713 := by
  decide +kernel
/-- Cell 9 at j = 3110: u = 675 + 3110*1024 = 3185315, B = 1834741522, arrivals 172/180. -/
theorem cell9_arrivals :
    iter 172 1834741522 = 1 ∧ iter 180 16512673697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1834741522 ↔ P 16512673697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1834741522 = iter 179 16512673697 := by
  decide +kernel
/-- Cell 10 at j = 3110: u = 163 + 3110*2048 = 6369443, B = 3668799250, arrivals 143/105. -/
theorem cell10_arrivals :
    iter 143 3668799250 = 1 ∧ iter 105 33019193249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3668799250 ↔ P 33019193249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3668799250 = iter 142 33019193249 := by
  decide +kernel
/-- Cell 11 at j = 3110: u = 1187 + 3110*4096 = 12739747, B = 7338094354, arrivals 144/106. -/
theorem cell11_arrivals :
    iter 144 7338094354 = 1 ∧ iter 106 66042849185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7338094354 ↔ P 66042849185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7338094354 = iter 143 66042849185 := by
  decide +kernel
/-- Cell 12 at j = 3110: u = 7331 + 3110*8192 = 25484451, B = 14679043858, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 14679043858 = 1 ∧ iter 194 132111394721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14679043858 ↔ P 132111394721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 4607192. -/
theorem cell12_meet : iter 121 14679043858 = iter 121 132111394721 := by
  decide +kernel
/-- Cell 13 at j = 3110: u = 3235 + 3110*16384 = 50957475, B = 29351505682, arrivals 146/157. -/
theorem cell13_arrivals :
    iter 146 29351505682 = 1 ∧ iter 157 264163551137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29351505682 ↔ P 264163551137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29351505682 ≠ iter k 264163551137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3110: u = 11427 + 3110*32768 = 101919907, B = 58705866514, arrivals 250/250. -/
theorem cell14_arrivals :
    iter 250 58705866514 = 1 ∧ iter 250 528352798625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58705866514 ↔ P 528352798625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 102, value 224414. -/
theorem cell14_meet : iter 102 58705866514 = iter 102 528352798625 := by
  decide +kernel
/-- Cell 16 at j = 3110: u = 27811 + 3110*131072 = 407661731, B = 234813157138, arrivals 114/168. -/
theorem cell16_arrivals :
    iter 114 234813157138 = 1 ∧ iter 168 2113318414241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234813157138 ↔ P 2113318414241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 234813157138 = iter 167 2113318414241 := by
  decide +kernel
/-- Cell 17 at j = 3110: u = 224419 + 3110*262144 = 815492259, B = 469723541266, arrivals 112/180. -/
theorem cell17_arrivals :
    iter 112 469723541266 = 1 ∧ iter 180 4227511871393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469723541266 ↔ P 4227511871393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 469723541266 = iter 179 4227511871393 := by
  decide +kernel
/-- Cell 18 at j = 3110: u = 93347 + 3110*524288 = 1630629027, B = 939242319634, arrivals 162/273. -/
theorem cell18_arrivals :
    iter 162 939242319634 = 1 ∧ iter 273 8453180876705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939242319634 ↔ P 8453180876705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 939242319634 ≠ iter k 8453180876705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3110: u = 409824419 + 3110*452984832 = 1409192651939, B = 811694967516946, arrivals 297/254. -/
theorem cell28_arrivals :
    iter 297 811694967516946 = 1 ∧ iter 254 7305254707652513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811694967516946 ↔ P 7305254707652513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 811694967516946 ≠ iter k 7305254707652513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3110: [4, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 57334546 ≠ iter k 516010913 ∧
    iter k 29351505682 ≠ iter k 264163551137 ∧
    iter k 939242319634 ≠ iter k 8453180876705 ∧
    iter k 811694967516946 ≠ iter k 7305254707652513 :=
  ⟨cell4_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3110
