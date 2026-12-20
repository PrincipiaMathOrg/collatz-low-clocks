set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1076.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1076, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1076 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1076.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1076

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










/-- Cell 0 at j = 1076: u = 0 + 1076*2 = 2152, B = 1239634, arrivals 95/106. -/
theorem cell0_arrivals :
    iter 95 1239634 = 1 ∧ iter 106 11156705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239634 ↔ P 11156705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1239634 ≠ iter k 11156705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1076: u = 1 + 1076*4 = 4305, B = 2479762, arrivals 96/77. -/
theorem cell1_arrivals :
    iter 96 2479762 = 1 ∧ iter 77 22317857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2479762 ↔ P 22317857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2479762 ≠ iter k 22317857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1076: u = 7 + 1076*8 = 8615, B = 4962322, arrivals 135/108. -/
theorem cell2_arrivals :
    iter 135 4962322 = 1 ∧ iter 108 44660897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4962322 ↔ P 44660897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4962322 ≠ iter k 44660897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1076: u = 11 + 1076*16 = 17227, B = 9922834, arrivals 98/155. -/
theorem cell3_arrivals :
    iter 98 9922834 = 1 ∧ iter 155 89305505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9922834 ↔ P 89305505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9922834 ≠ iter k 89305505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1076: u = 19 + 1076*32 = 34451, B = 19843858, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 19843858 = 1 ∧ iter 80 178594721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19843858 ↔ P 178594721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 12431. -/
theorem cell4_meet : iter 36 19843858 = iter 36 178594721 := by
  decide +kernel
/-- Cell 5 at j = 1076: u = 3 + 1076*64 = 68867, B = 39667474, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 39667474 = 1 ∧ iter 100 357007265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39667474 ↔ P 357007265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 1262. -/
theorem cell5_meet : iter 72 39667474 = iter 72 357007265 := by
  decide +kernel
/-- Cell 6 at j = 1076: u = 99 + 1076*128 = 137827, B = 79388434, arrivals 101/139. -/
theorem cell6_arrivals :
    iter 101 79388434 = 1 ∧ iter 139 714495905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79388434 ↔ P 714495905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 79388434 = iter 138 714495905 := by
  decide +kernel
/-- Cell 7 at j = 1076: u = 35 + 1076*256 = 275491, B = 158682898, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 158682898 = 1 ∧ iter 102 1428146081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158682898 ↔ P 1428146081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15886208. -/
theorem cell7_meet : iter 16 158682898 = iter 16 1428146081 := by
  decide +kernel
/-- Cell 8 at j = 1076: u = 419 + 1076*512 = 551331, B = 317566738, arrivals 141/103. -/
theorem cell8_arrivals :
    iter 141 317566738 = 1 ∧ iter 103 2858100641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317566738 ↔ P 2858100641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 317566738 = iter 140 2858100641 := by
  decide +kernel
/-- Cell 9 at j = 1076: u = 675 + 1076*1024 = 1102499, B = 635039506, arrivals 169/161. -/
theorem cell9_arrivals :
    iter 169 635039506 = 1 ∧ iter 161 5715355553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635039506 ↔ P 5715355553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 635039506 = iter 168 5715355553 := by
  decide +kernel
/-- Cell 10 at j = 1076: u = 163 + 1076*2048 = 2203811, B = 1269395218, arrivals 105/154. -/
theorem cell10_arrivals :
    iter 105 1269395218 = 1 ∧ iter 154 11424556961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1269395218 ↔ P 11424556961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1269395218 ≠ iter k 11424556961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1076: u = 1187 + 1076*4096 = 4408483, B = 2539286290, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 2539286290 = 1 ∧ iter 87 22853576609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2539286290 ↔ P 22853576609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 26811776. -/
theorem cell11_meet : iter 24 2539286290 = iter 24 22853576609 := by
  decide +kernel
/-- Cell 12 at j = 1076: u = 7331 + 1076*8192 = 8821923, B = 5081427730, arrivals 118/107. -/
theorem cell12_arrivals :
    iter 118 5081427730 = 1 ∧ iter 107 45732849569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5081427730 ↔ P 45732849569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5081427730 ≠ iter k 45732849569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1076: u = 3235 + 1076*16384 = 17632419, B = 10156273426, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 10156273426 = 1 ∧ iter 184 91406460833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10156273426 ↔ P 91406460833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 68787335. -/
theorem cell13_meet : iter 50 10156273426 = iter 50 91406460833 := by
  decide +kernel
/-- Cell 14 at j = 1076: u = 11427 + 1076*32768 = 35269795, B = 20315402002, arrivals 231/220. -/
theorem cell14_arrivals :
    iter 231 20315402002 = 1 ∧ iter 220 182838618017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20315402002 ↔ P 182838618017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20315402002 ≠ iter k 182838618017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1076: u = 27811 + 1076*131072 = 141061283, B = 81251299090, arrivals 111/141. -/
theorem cell16_arrivals :
    iter 111 81251299090 = 1 ∧ iter 141 731261691809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81251299090 ↔ P 731261691809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 140, value 2. -/
theorem cell16_meet : iter 140 81251299090 = iter 140 731261691809 := by
  decide +kernel
/-- Cell 17 at j = 1076: u = 224419 + 1076*262144 = 282291363, B = 162599825170, arrivals 169/188. -/
theorem cell17_arrivals :
    iter 169 162599825170 = 1 ∧ iter 188 1463398426529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162599825170 ↔ P 1463398426529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 162599825170 ≠ iter k 1463398426529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1076: u = 93347 + 1076*524288 = 564227235, B = 324994887442, arrivals 113/224. -/
theorem cell18_arrivals :
    iter 113 324994887442 = 1 ∧ iter 224 2924953986977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324994887442 ↔ P 2924953986977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 324994887442 ≠ iter k 2924953986977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1076: u = 409824419 + 1076*452984832 = 487821503651, B = 280985186103058, arrivals 259/194. -/
theorem cell28_arrivals :
    iter 259 280985186103058 = 1 ∧ iter 194 2528866674927521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280985186103058 ↔ P 2528866674927521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 280985186103058 ≠ iter k 2528866674927521 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1076: [0, 1, 2, 3, 10, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1239634 ≠ iter k 11156705 ∧
    iter k 2479762 ≠ iter k 22317857 ∧
    iter k 4962322 ≠ iter k 44660897 ∧
    iter k 9922834 ≠ iter k 89305505 ∧
    iter k 1269395218 ≠ iter k 11424556961 ∧
    iter k 5081427730 ≠ iter k 45732849569 ∧
    iter k 20315402002 ≠ iter k 182838618017 ∧
    iter k 162599825170 ≠ iter k 1463398426529 ∧
    iter k 324994887442 ≠ iter k 2924953986977 ∧
    iter k 280985186103058 ≠ iter k 2528866674927521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1076
