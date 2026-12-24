set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2031.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2031, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2031 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2031.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2031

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










/-- Cell 0 at j = 2031: u = 0 + 2031*2 = 4062, B = 2339794, arrivals 99/118. -/
theorem cell0_arrivals :
    iter 99 2339794 = 1 ∧ iter 118 21058145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2339794 ↔ P 21058145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2339794 ≠ iter k 21058145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2031: u = 1 + 2031*4 = 8125, B = 4680082, arrivals 54/127. -/
theorem cell1_arrivals :
    iter 54 4680082 = 1 ∧ iter 127 42120737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4680082 ↔ P 42120737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4680082 ≠ iter k 42120737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2031: u = 7 + 2031*8 = 16255, B = 9362962, arrivals 193/120. -/
theorem cell2_arrivals :
    iter 193 9362962 = 1 ∧ iter 120 84266657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9362962 ↔ P 84266657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9362962 ≠ iter k 84266657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2031: u = 11 + 2031*16 = 32507, B = 18724114, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 18724114 = 1 ∧ iter 91 168517025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18724114 ↔ P 168517025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 6689. -/
theorem cell3_meet : iter 59 18724114 = iter 59 168517025 := by
  decide +kernel
/-- Cell 4 at j = 2031: u = 19 + 2031*32 = 65011, B = 37446418, arrivals 95/95. -/
theorem cell4_arrivals :
    iter 95 37446418 = 1 ∧ iter 95 337017761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37446418 ↔ P 337017761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 225443. -/
theorem cell4_meet : iter 47 37446418 = iter 47 337017761 := by
  decide +kernel
/-- Cell 5 at j = 2031: u = 3 + 2031*64 = 129987, B = 74872594, arrivals 123/207. -/
theorem cell5_arrivals :
    iter 123 74872594 = 1 ∧ iter 207 673853345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74872594 ↔ P 673853345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 206, value 2. -/
theorem cell5_meet : iter 206 74872594 = iter 206 673853345 := by
  decide +kernel
/-- Cell 6 at j = 2031: u = 99 + 2031*128 = 260067, B = 149798674, arrivals 235/94. -/
theorem cell6_arrivals :
    iter 235 149798674 = 1 ∧ iter 94 1348188065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149798674 ↔ P 1348188065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 149798674 ≠ iter k 1348188065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2031: u = 35 + 2031*256 = 519971, B = 299503378, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 299503378 = 1 ∧ iter 141 2695530401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299503378 ↔ P 2695530401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 67464353. -/
theorem cell7_meet : iter 18 299503378 = iter 18 2695530401 := by
  decide +kernel
/-- Cell 8 at j = 2031: u = 419 + 2031*512 = 1040291, B = 599207698, arrivals 237/164. -/
theorem cell8_arrivals :
    iter 237 599207698 = 1 ∧ iter 164 5392869281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599207698 ↔ P 5392869281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 599207698 ≠ iter k 5392869281 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2031: u = 675 + 2031*1024 = 2080419, B = 1198321426, arrivals 200/127. -/
theorem cell9_arrivals :
    iter 200 1198321426 = 1 ∧ iter 127 10784892833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198321426 ↔ P 10784892833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1198321426 ≠ iter k 10784892833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2031: u = 163 + 2031*2048 = 4159651, B = 2395959058, arrivals 98/201. -/
theorem cell10_arrivals :
    iter 98 2395959058 = 1 ∧ iter 201 21563631521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2395959058 ↔ P 21563631521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2395959058 ≠ iter k 21563631521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2031: u = 1187 + 2031*4096 = 8320163, B = 4792413970, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 4792413970 = 1 ∧ iter 137 43131725729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4792413970 ↔ P 43131725729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 25646222. -/
theorem cell11_meet : iter 44 4792413970 = iter 44 43131725729 := by
  decide +kernel
/-- Cell 12 at j = 2031: u = 7331 + 2031*8192 = 16645283, B = 9587683090, arrivals 230/184. -/
theorem cell12_arrivals :
    iter 230 9587683090 = 1 ∧ iter 184 86289147809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9587683090 ↔ P 86289147809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 9587683090 = iter 229 86289147809 := by
  decide +kernel
/-- Cell 13 at j = 2031: u = 3235 + 2031*16384 = 33279139, B = 19168784146, arrivals 139/147. -/
theorem cell13_arrivals :
    iter 139 19168784146 = 1 ∧ iter 147 172519057313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19168784146 ↔ P 172519057313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 146, value 2. -/
theorem cell13_meet : iter 146 19168784146 = iter 146 172519057313 := by
  decide +kernel
/-- Cell 14 at j = 2031: u = 11427 + 2031*32768 = 66563235, B = 38340423442, arrivals 102/186. -/
theorem cell14_arrivals :
    iter 102 38340423442 = 1 ∧ iter 186 345063810977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38340423442 ↔ P 345063810977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 38340423442 = iter 185 345063810977 := by
  decide +kernel
/-- Cell 16 at j = 2031: u = 27811 + 2031*131072 = 266235043, B = 153351384850, arrivals 104/188. -/
theorem cell16_arrivals :
    iter 104 153351384850 = 1 ∧ iter 188 1380162463649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153351384850 ↔ P 1380162463649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 153351384850 = iter 187 1380162463649 := by
  decide +kernel
/-- Cell 17 at j = 2031: u = 224419 + 2031*262144 = 532638883, B = 306799996690, arrivals 135/227. -/
theorem cell17_arrivals :
    iter 135 306799996690 = 1 ∧ iter 227 2761199970209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306799996690 ↔ P 2761199970209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 306799996690 = iter 226 2761199970209 := by
  decide +kernel
/-- Cell 18 at j = 2031: u = 93347 + 2031*524288 = 1064922275, B = 613395230482, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 613395230482 = 1 ∧ iter 190 5520557074337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613395230482 ↔ P 5520557074337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2234. -/
theorem cell18_meet : iter 158 613395230482 = iter 158 5520557074337 := by
  decide +kernel
/-- Cell 28 at j = 2031: u = 409824419 + 2031*452984832 = 920422018211, B = 530163082489618, arrivals 179/241. -/
theorem cell28_arrivals :
    iter 179 530163082489618 = 1 ∧ iter 241 4771467742406561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530163082489618 ↔ P 4771467742406561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 530163082489618 = iter 240 4771467742406561 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2031: [0, 1, 2, 6, 8, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2339794 ≠ iter k 21058145 ∧
    iter k 4680082 ≠ iter k 42120737 ∧
    iter k 9362962 ≠ iter k 84266657 ∧
    iter k 149798674 ≠ iter k 1348188065 ∧
    iter k 599207698 ≠ iter k 5392869281 ∧
    iter k 1198321426 ≠ iter k 10784892833 ∧
    iter k 2395959058 ≠ iter k 21563631521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2031
