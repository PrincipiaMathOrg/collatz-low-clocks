set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1470.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1470, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1470 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1470.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1470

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










/-- Cell 0 at j = 1470: u = 0 + 1470*2 = 2940, B = 1693522, arrivals 105/162. -/
theorem cell0_arrivals :
    iter 105 1693522 = 1 ∧ iter 162 15241697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1693522 ↔ P 15241697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1693522 ≠ iter k 15241697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1470: u = 1 + 1470*4 = 5881, B = 3387538, arrivals 106/60. -/
theorem cell1_arrivals :
    iter 106 3387538 = 1 ∧ iter 60 30487841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3387538 ↔ P 30487841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3387538 = iter 105 30487841 := by
  decide +kernel
/-- Cell 2 at j = 1470: u = 7 + 1470*8 = 11767, B = 6777874, arrivals 107/145. -/
theorem cell2_arrivals :
    iter 107 6777874 = 1 ∧ iter 145 61000865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6777874 ↔ P 61000865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 6777874 = iter 144 61000865 := by
  decide +kernel
/-- Cell 3 at j = 1470: u = 11 + 1470*16 = 23531, B = 13553938, arrivals 184/100. -/
theorem cell3_arrivals :
    iter 184 13553938 = 1 ∧ iter 100 121985441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13553938 ↔ P 121985441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 183, value 2. -/
theorem cell3_meet : iter 183 13553938 = iter 183 121985441 := by
  decide +kernel
/-- Cell 4 at j = 1470: u = 19 + 1470*32 = 47059, B = 27106066, arrivals 128/109. -/
theorem cell4_arrivals :
    iter 128 27106066 = 1 ∧ iter 109 243954593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27106066 ↔ P 243954593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27106066 ≠ iter k 243954593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1470: u = 3 + 1470*64 = 94083, B = 54191890, arrivals 140/159. -/
theorem cell5_arrivals :
    iter 140 54191890 = 1 ∧ iter 159 487727009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54191890 ↔ P 487727009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54191890 ≠ iter k 487727009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1470: u = 99 + 1470*128 = 188259, B = 108437266, arrivals 111/130. -/
theorem cell6_arrivals :
    iter 111 108437266 = 1 ∧ iter 130 975935393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108437266 ↔ P 975935393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108437266 ≠ iter k 975935393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1470: u = 35 + 1470*256 = 376355, B = 216780562, arrivals 112/131. -/
theorem cell7_arrivals :
    iter 112 216780562 = 1 ∧ iter 131 1951025057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216780562 ↔ P 1951025057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 216780562 ≠ iter k 1951025057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1470: u = 419 + 1470*512 = 753059, B = 433762066, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 433762066 = 1 ∧ iter 113 3903858593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433762066 ↔ P 3903858593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 48853334. -/
theorem cell8_meet : iter 19 433762066 = iter 19 3903858593 := by
  decide +kernel
/-- Cell 9 at j = 1470: u = 675 + 1470*1024 = 1505955, B = 867430162, arrivals 106/198. -/
theorem cell9_arrivals :
    iter 106 867430162 = 1 ∧ iter 198 7806871457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867430162 ↔ P 7806871457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 197, value 2. -/
theorem cell9_meet : iter 197 867430162 = iter 197 7806871457 := by
  decide +kernel
/-- Cell 10 at j = 1470: u = 163 + 1470*2048 = 3010723, B = 1734176530, arrivals 69/115. -/
theorem cell10_arrivals :
    iter 69 1734176530 = 1 ∧ iter 115 15607588769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1734176530 ↔ P 15607588769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 2. -/
theorem cell10_meet : iter 114 1734176530 = iter 114 15607588769 := by
  decide +kernel
/-- Cell 11 at j = 1470: u = 1187 + 1470*4096 = 6022307, B = 3468848914, arrivals 165/100. -/
theorem cell11_arrivals :
    iter 165 3468848914 = 1 ∧ iter 100 31219640225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3468848914 ↔ P 31219640225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3468848914 ≠ iter k 31219640225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1470: u = 7331 + 1470*8192 = 12049571, B = 6940552978, arrivals 185/117. -/
theorem cell12_arrivals :
    iter 185 6940552978 = 1 ∧ iter 117 62464976801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6940552978 ↔ P 62464976801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 6940552978 = iter 184 62464976801 := by
  decide +kernel
/-- Cell 13 at j = 1470: u = 3235 + 1470*16384 = 24087715, B = 13874523922, arrivals 186/278. -/
theorem cell13_arrivals :
    iter 186 13874523922 = 1 ∧ iter 278 124870715297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13874523922 ↔ P 124870715297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 277, value 2. -/
theorem cell13_meet : iter 277 13874523922 = iter 277 124870715297 := by
  decide +kernel
/-- Cell 14 at j = 1470: u = 11427 + 1470*32768 = 48180387, B = 27751902994, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 27751902994 = 1 ∧ iter 138 249767126945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27751902994 ↔ P 249767126945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 8606. -/
theorem cell14_meet : iter 66 27751902994 = iter 66 249767126945 := by
  decide +kernel
/-- Cell 16 at j = 1470: u = 27811 + 1470*131072 = 192703651, B = 110997303058, arrivals 197/121. -/
theorem cell16_arrivals :
    iter 197 110997303058 = 1 ∧ iter 121 998975727521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110997303058 ↔ P 998975727521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 110997303058 = iter 196 998975727521 := by
  decide +kernel
/-- Cell 17 at j = 1470: u = 224419 + 1470*262144 = 385576099, B = 222091833106, arrivals 160/198. -/
theorem cell17_arrivals :
    iter 160 222091833106 = 1 ∧ iter 198 1998826497953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222091833106 ↔ P 1998826497953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 222091833106 = iter 197 1998826497953 := by
  decide +kernel
/-- Cell 18 at j = 1470: u = 93347 + 1470*524288 = 770796707, B = 443978903314, arrivals 172/180. -/
theorem cell18_arrivals :
    iter 172 443978903314 = 1 ∧ iter 180 3995810129825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443978903314 ↔ P 3995810129825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 443978903314 = iter 179 3995810129825 := by
  decide +kernel
/-- Cell 28 at j = 1470: u = 409824419 + 1470*452984832 = 666297527459, B = 383787375816466, arrivals 250/166. -/
theorem cell28_arrivals :
    iter 250 383787375816466 = 1 ∧ iter 166 3454086382348193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383787375816466 ↔ P 3454086382348193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 249, value 2. -/
theorem cell28_meet : iter 249 383787375816466 = iter 249 3454086382348193 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1470: [0, 4, 5, 6, 7, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1693522 ≠ iter k 15241697 ∧
    iter k 27106066 ≠ iter k 243954593 ∧
    iter k 54191890 ≠ iter k 487727009 ∧
    iter k 108437266 ≠ iter k 975935393 ∧
    iter k 216780562 ≠ iter k 1951025057 ∧
    iter k 3468848914 ≠ iter k 31219640225 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1470
