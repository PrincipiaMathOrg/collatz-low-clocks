set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 305.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 305, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 305 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 305.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ305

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










/-- Cell 0 at j = 305: u = 0 + 305*2 = 610, B = 351442, arrivals 101/174. -/
theorem cell0_arrivals :
    iter 101 351442 = 1 ∧ iter 174 3162977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351442 ↔ P 3162977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 351442 ≠ iter k 3162977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 305: u = 1 + 305*4 = 1221, B = 703378, arrivals 110/72. -/
theorem cell1_arrivals :
    iter 110 703378 = 1 ∧ iter 72 6330401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703378 ↔ P 6330401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 703378 = iter 109 6330401 := by
  decide +kernel
/-- Cell 2 at j = 305: u = 7 + 305*8 = 2447, B = 1409554, arrivals 111/100. -/
theorem cell2_arrivals :
    iter 111 1409554 = 1 ∧ iter 100 12685985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1409554 ↔ P 12685985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1409554 ≠ iter k 12685985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 305: u = 11 + 305*16 = 4891, B = 2817298, arrivals 58/188. -/
theorem cell3_arrivals :
    iter 58 2817298 = 1 ∧ iter 188 25355681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2817298 ↔ P 25355681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 2817298 = iter 187 25355681 := by
  decide +kernel
/-- Cell 4 at j = 305: u = 19 + 305*32 = 9779, B = 5632786, arrivals 159/113. -/
theorem cell4_arrivals :
    iter 159 5632786 = 1 ∧ iter 113 50695073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5632786 ↔ P 50695073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 5632786 = iter 158 50695073 := by
  decide +kernel
/-- Cell 5 at j = 305: u = 3 + 305*64 = 19523, B = 11245330, arrivals 106/122. -/
theorem cell5_arrivals :
    iter 106 11245330 = 1 ∧ iter 122 101207969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11245330 ↔ P 101207969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 11245330 = iter 121 101207969 := by
  decide +kernel
/-- Cell 6 at j = 305: u = 99 + 305*128 = 39139, B = 22544146, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 22544146 = 1 ∧ iter 123 202897313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22544146 ↔ P 202897313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 1606763. -/
theorem cell6_meet : iter 26 22544146 = iter 26 202897313 := by
  decide +kernel
/-- Cell 7 at j = 305: u = 35 + 305*256 = 78115, B = 44994322, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 44994322 = 1 ∧ iter 181 404948897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44994322 ↔ P 404948897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 6756770. -/
theorem cell7_meet : iter 17 44994322 = iter 17 404948897 := by
  decide +kernel
/-- Cell 8 at j = 305: u = 419 + 305*512 = 156579, B = 90189586, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 90189586 = 1 ∧ iter 117 811706273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90189586 ↔ P 811706273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 7618340. -/
theorem cell8_meet : iter 21 90189586 = iter 21 811706273 := by
  decide +kernel
/-- Cell 9 at j = 305: u = 675 + 305*1024 = 312995, B = 180285202, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 180285202 = 1 ∧ iter 126 1622566817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180285202 ↔ P 1622566817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 7614371. -/
theorem cell9_meet : iter 22 180285202 = iter 22 1622566817 := by
  decide +kernel
/-- Cell 10 at j = 305: u = 163 + 305*2048 = 624803, B = 359886610, arrivals 84/184. -/
theorem cell10_arrivals :
    iter 84 359886610 = 1 ∧ iter 184 3238979489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359886610 ↔ P 3238979489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 359886610 = iter 183 3238979489 := by
  decide +kernel
/-- Cell 11 at j = 305: u = 1187 + 305*4096 = 1250467, B = 720269074, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 720269074 = 1 ∧ iter 185 6482421665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720269074 ↔ P 6482421665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 12182006. -/
theorem cell11_meet : iter 36 720269074 = iter 36 6482421665 := by
  decide +kernel
/-- Cell 12 at j = 305: u = 7331 + 305*8192 = 2505891, B = 1443393298, arrivals 121/97. -/
theorem cell12_arrivals :
    iter 121 1443393298 = 1 ∧ iter 97 12990539681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1443393298 ↔ P 12990539681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 2. -/
theorem cell12_meet : iter 120 1443393298 = iter 120 12990539681 := by
  decide +kernel
/-- Cell 13 at j = 305: u = 3235 + 305*16384 = 5000355, B = 2880204562, arrivals 130/225. -/
theorem cell13_arrivals :
    iter 130 2880204562 = 1 ∧ iter 225 25921841057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2880204562 ↔ P 25921841057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2880204562 ≠ iter k 25921841057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 305: u = 11427 + 305*32768 = 10005667, B = 5763264274, arrivals 169/131. -/
theorem cell14_arrivals :
    iter 169 5763264274 = 1 ∧ iter 131 51869378465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5763264274 ↔ P 51869378465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 5763264274 = iter 168 51869378465 := by
  decide +kernel
/-- Cell 16 at j = 305: u = 27811 + 305*131072 = 40004771, B = 23042748178, arrivals 133/217. -/
theorem cell16_arrivals :
    iter 133 23042748178 = 1 ∧ iter 217 207384733601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23042748178 ↔ P 207384733601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 23042748178 = iter 216 207384733601 := by
  decide +kernel
/-- Cell 17 at j = 305: u = 224419 + 305*262144 = 80178339, B = 46182723346, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 46182723346 = 1 ∧ iter 134 415644510113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46182723346 ↔ P 415644510113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 67, value 2387. -/
theorem cell17_meet : iter 67 46182723346 = iter 67 415644510113 := by
  decide +kernel
/-- Cell 18 at j = 305: u = 93347 + 305*524288 = 160001187, B = 92160683794, arrivals 154/173. -/
theorem cell18_arrivals :
    iter 154 92160683794 = 1 ∧ iter 173 829446154145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92160683794 ↔ P 829446154145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 92160683794 ≠ iter k 829446154145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 305: u = 409824419 + 305*452984832 = 138570198179, B = 79816434151186, arrivals 205/300. -/
theorem cell28_arrivals :
    iter 205 79816434151186 = 1 ∧ iter 300 718347907360673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79816434151186 ↔ P 718347907360673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 79816434151186 ≠ iter k 718347907360673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 305: [0, 2, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 351442 ≠ iter k 3162977 ∧
    iter k 1409554 ≠ iter k 12685985 ∧
    iter k 2880204562 ≠ iter k 25921841057 ∧
    iter k 92160683794 ≠ iter k 829446154145 ∧
    iter k 79816434151186 ≠ iter k 718347907360673 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ305
