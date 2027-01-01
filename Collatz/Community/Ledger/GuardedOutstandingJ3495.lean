set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3495.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3495, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3495 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3495.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3495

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










/-- Cell 0 at j = 3495: u = 0 + 3495*2 = 6990, B = 4026322, arrivals 92/122. -/
theorem cell0_arrivals :
    iter 92 4026322 = 1 ∧ iter 122 36236897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4026322 ↔ P 36236897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 4026322 = iter 121 36236897 := by
  decide +kernel
/-- Cell 1 at j = 3495: u = 1 + 3495*4 = 13981, B = 8053138, arrivals 69/169. -/
theorem cell1_arrivals :
    iter 69 8053138 = 1 ∧ iter 169 72478241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8053138 ↔ P 72478241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8053138 = iter 168 72478241 := by
  decide +kernel
/-- Cell 2 at j = 3495: u = 7 + 3495*8 = 27967, B = 16109074, arrivals 132/70. -/
theorem cell2_arrivals :
    iter 132 16109074 = 1 ∧ iter 70 144981665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16109074 ↔ P 144981665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16109074 = iter 131 144981665 := by
  decide +kernel
/-- Cell 3 at j = 3495: u = 11 + 3495*16 = 55931, B = 32216338, arrivals 71/106. -/
theorem cell3_arrivals :
    iter 71 32216338 = 1 ∧ iter 106 289947041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32216338 ↔ P 289947041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32216338 ≠ iter k 289947041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3495: u = 19 + 3495*32 = 111859, B = 64430866, arrivals 107/83. -/
theorem cell4_arrivals :
    iter 107 64430866 = 1 ∧ iter 83 579877793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64430866 ↔ P 579877793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 64430866 = iter 106 579877793 := by
  decide +kernel
/-- Cell 5 at j = 3495: u = 3 + 3495*64 = 223683, B = 128841490, arrivals 173/146. -/
theorem cell5_arrivals :
    iter 173 128841490 = 1 ∧ iter 146 1159573409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128841490 ↔ P 1159573409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128841490 ≠ iter k 1159573409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3495: u = 99 + 3495*128 = 447459, B = 257736466, arrivals 234/147. -/
theorem cell6_arrivals :
    iter 234 257736466 = 1 ∧ iter 147 2319628193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257736466 ↔ P 2319628193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 257736466 ≠ iter k 2319628193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3495: u = 35 + 3495*256 = 894755, B = 515378962, arrivals 148/121. -/
theorem cell7_arrivals :
    iter 148 515378962 = 1 ∧ iter 121 4638410657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515378962 ↔ P 4638410657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 515378962 ≠ iter k 4638410657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3495: u = 419 + 3495*512 = 1789859, B = 1030958866, arrivals 138/157. -/
theorem cell8_arrivals :
    iter 138 1030958866 = 1 ∧ iter 157 9278629793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030958866 ↔ P 9278629793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1030958866 ≠ iter k 9278629793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3495: u = 675 + 3495*1024 = 3579555, B = 2061823762, arrivals 112/242. -/
theorem cell9_arrivals :
    iter 112 2061823762 = 1 ∧ iter 242 18556413857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2061823762 ↔ P 18556413857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 2061823762 = iter 241 18556413857 := by
  decide +kernel
/-- Cell 10 at j = 3495: u = 163 + 3495*2048 = 7157923, B = 4122963730, arrivals 132/102. -/
theorem cell10_arrivals :
    iter 132 4122963730 = 1 ∧ iter 102 37106673569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4122963730 ↔ P 37106673569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4122963730 = iter 131 37106673569 := by
  decide +kernel
/-- Cell 11 at j = 3495: u = 1187 + 3495*4096 = 14316707, B = 8246423314, arrivals 179/106. -/
theorem cell11_arrivals :
    iter 179 8246423314 = 1 ∧ iter 106 74217809825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8246423314 ↔ P 74217809825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8246423314 ≠ iter k 74217809825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3495: u = 7331 + 3495*8192 = 28638371, B = 16495701778, arrivals 245/142. -/
theorem cell12_arrivals :
    iter 245 16495701778 = 1 ∧ iter 142 148461316001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16495701778 ↔ P 148461316001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16495701778 ≠ iter k 148461316001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3495: u = 3235 + 3495*16384 = 57265315, B = 32984821522, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 32984821522 = 1 ∧ iter 189 296863393697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32984821522 ↔ P 296863393697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 21593. -/
theorem cell13_meet : iter 141 32984821522 = iter 141 296863393697 := by
  decide +kernel
/-- Cell 14 at j = 3495: u = 11427 + 3495*32768 = 114535587, B = 65972498194, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 65972498194 = 1 ∧ iter 128 593752483745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65972498194 ↔ P 593752483745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 214960412. -/
theorem cell14_meet : iter 78 65972498194 = iter 78 593752483745 := by
  decide +kernel
/-- Cell 16 at j = 3495: u = 27811 + 3495*131072 = 458124451, B = 263879683858, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 263879683858 = 1 ∧ iter 157 2374917154721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263879683858 ↔ P 2374917154721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 391816208. -/
theorem cell16_meet : iter 30 263879683858 = iter 30 2374917154721 := by
  decide +kernel
/-- Cell 17 at j = 3495: u = 224419 + 3495*262144 = 916417699, B = 527856594706, arrivals 158/185. -/
theorem cell17_arrivals :
    iter 158 527856594706 = 1 ∧ iter 185 4750709352353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527856594706 ↔ P 4750709352353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 527856594706 ≠ iter k 4750709352353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3495: u = 93347 + 3495*524288 = 1832479907, B = 1055508426514, arrivals 159/186. -/
theorem cell18_arrivals :
    iter 159 1055508426514 = 1 ∧ iter 186 9499575838625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055508426514 ↔ P 9499575838625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1055508426514 ≠ iter k 9499575838625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3495: u = 409824419 + 3495*452984832 = 1583591812259, B = 912148883861266, arrivals 191/229. -/
theorem cell28_arrivals :
    iter 191 912148883861266 = 1 ∧ iter 229 8209339954751393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912148883861266 ↔ P 8209339954751393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 912148883861266 = iter 228 8209339954751393 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3495: [3, 5, 6, 7, 8, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32216338 ≠ iter k 289947041 ∧
    iter k 128841490 ≠ iter k 1159573409 ∧
    iter k 257736466 ≠ iter k 2319628193 ∧
    iter k 515378962 ≠ iter k 4638410657 ∧
    iter k 1030958866 ≠ iter k 9278629793 ∧
    iter k 8246423314 ≠ iter k 74217809825 ∧
    iter k 16495701778 ≠ iter k 148461316001 ∧
    iter k 527856594706 ≠ iter k 4750709352353 ∧
    iter k 1055508426514 ≠ iter k 9499575838625 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3495
