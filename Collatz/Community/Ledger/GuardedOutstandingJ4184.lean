set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4184.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4184, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4184 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4184.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4184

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










/-- Cell 0 at j = 4184: u = 0 + 4184*2 = 8368, B = 4820050, arrivals 89/135. -/
theorem cell0_arrivals :
    iter 89 4820050 = 1 ∧ iter 135 43380449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4820050 ↔ P 43380449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4820050 = iter 134 43380449 := by
  decide +kernel
/-- Cell 1 at j = 4184: u = 1 + 4184*4 = 16737, B = 9640594, arrivals 98/98. -/
theorem cell1_arrivals :
    iter 98 9640594 = 1 ∧ iter 98 86765345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9640594 ↔ P 86765345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 3827. -/
theorem cell1_meet : iter 43 9640594 = iter 43 86765345 := by
  decide +kernel
/-- Cell 2 at j = 4184: u = 7 + 4184*8 = 33479, B = 19283986, arrivals 110/91. -/
theorem cell2_arrivals :
    iter 110 19283986 = 1 ∧ iter 91 173555873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19283986 ↔ P 173555873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19283986 ≠ iter k 173555873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4184: u = 11 + 4184*16 = 66955, B = 38566162, arrivals 195/176. -/
theorem cell3_arrivals :
    iter 195 38566162 = 1 ∧ iter 176 347095457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38566162 ↔ P 347095457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38566162 ≠ iter k 347095457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4184: u = 19 + 4184*32 = 133907, B = 77130514, arrivals 169/169. -/
theorem cell4_arrivals :
    iter 169 77130514 = 1 ∧ iter 169 694174625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77130514 ↔ P 694174625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 2443214. -/
theorem cell4_meet : iter 24 77130514 = iter 24 694174625 := by
  decide +kernel
/-- Cell 5 at j = 4184: u = 3 + 4184*64 = 267779, B = 154240786, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 154240786 = 1 ∧ iter 102 1388167073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154240786 ↔ P 1388167073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 11621. -/
theorem cell5_meet : iter 66 154240786 = iter 66 1388167073 := by
  decide +kernel
/-- Cell 6 at j = 4184: u = 99 + 4184*128 = 535651, B = 308535058, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 308535058 = 1 ∧ iter 87 2776815521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308535058 ↔ P 2776815521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 4638485. -/
theorem cell6_meet : iter 33 308535058 = iter 33 2776815521 := by
  decide +kernel
/-- Cell 7 at j = 4184: u = 35 + 4184*256 = 1071139, B = 616976146, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 616976146 = 1 ∧ iter 172 5552785313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616976146 ↔ P 5552785313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61767281. -/
theorem cell7_meet : iter 16 616976146 = iter 16 5552785313 := by
  decide +kernel
/-- Cell 8 at j = 4184: u = 419 + 4184*512 = 2142627, B = 1234153234, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1234153234 = 1 ∧ iter 143 11107379105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234153234 ↔ P 11107379105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 92666009. -/
theorem cell8_meet : iter 18 1234153234 = iter 18 11107379105 := by
  decide +kernel
/-- Cell 9 at j = 4184: u = 675 + 4184*1024 = 4285091, B = 2468212498, arrivals 174/144. -/
theorem cell9_arrivals :
    iter 174 2468212498 = 1 ∧ iter 144 22213912481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2468212498 ↔ P 22213912481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2468212498 = iter 173 22213912481 := by
  decide +kernel
/-- Cell 10 at j = 4184: u = 163 + 4184*2048 = 8568995, B = 4935741202, arrivals 99/229. -/
theorem cell10_arrivals :
    iter 99 4935741202 = 1 ∧ iter 229 44421670817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4935741202 ↔ P 44421670817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 228, value 2. -/
theorem cell10_meet : iter 228 4935741202 = iter 228 44421670817 := by
  decide +kernel
/-- Cell 11 at j = 4184: u = 1187 + 4184*4096 = 17138851, B = 9871978258, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 9871978258 = 1 ∧ iter 146 88847804321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9871978258 ↔ P 88847804321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 111310706. -/
theorem cell11_meet : iter 35 9871978258 = iter 35 88847804321 := by
  decide +kernel
/-- Cell 12 at j = 4184: u = 7331 + 4184*8192 = 34282659, B = 19746811666, arrivals 185/258. -/
theorem cell12_arrivals :
    iter 185 19746811666 = 1 ∧ iter 258 177721304993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19746811666 ↔ P 177721304993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19746811666 ≠ iter k 177721304993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4184: u = 3235 + 4184*16384 = 68553891, B = 39487041298, arrivals 148/178. -/
theorem cell13_arrivals :
    iter 148 39487041298 = 1 ∧ iter 178 355383371681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39487041298 ↔ P 355383371681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 39487041298 = iter 177 355383371681 := by
  decide +kernel
/-- Cell 14 at j = 4184: u = 11427 + 4184*32768 = 137112739, B = 78976937746, arrivals 95/111. -/
theorem cell14_arrivals :
    iter 95 78976937746 = 1 ∧ iter 111 710792439713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78976937746 ↔ P 710792439713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 110, value 2. -/
theorem cell14_meet : iter 110 78976937746 = iter 110 710792439713 := by
  decide +kernel
/-- Cell 16 at j = 4184: u = 27811 + 4184*131072 = 548433059, B = 315897442066, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 315897442066 = 1 ∧ iter 181 2843076978593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315897442066 ↔ P 2843076978593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 14103407. -/
theorem cell16_meet : iter 62 315897442066 = iter 62 2843076978593 := by
  decide +kernel
/-- Cell 17 at j = 4184: u = 224419 + 4184*262144 = 1097034915, B = 631892111122, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 631892111122 = 1 ∧ iter 182 5687029000097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631892111122 ↔ P 5687029000097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 75, value 836831. -/
theorem cell17_meet : iter 75 631892111122 = iter 75 5687029000097 := by
  decide +kernel
/-- Cell 18 at j = 4184: u = 93347 + 4184*524288 = 2193714339, B = 1263579459346, arrivals 183/180. -/
theorem cell18_arrivals :
    iter 183 1263579459346 = 1 ∧ iter 180 11372215134113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263579459346 ↔ P 11372215134113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1263579459346 ≠ iter k 11372215134113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4184: u = 409824419 + 4184*452984832 = 1895698361507, B = 1091922256228114, arrivals 299/177. -/
theorem cell28_arrivals :
    iter 299 1091922256228114 = 1 ∧ iter 177 9827300306053025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091922256228114 ↔ P 9827300306053025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 298, value 2. -/
theorem cell28_meet : iter 298 1091922256228114 = iter 298 9827300306053025 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4184: [2, 3, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19283986 ≠ iter k 173555873 ∧
    iter k 38566162 ≠ iter k 347095457 ∧
    iter k 19746811666 ≠ iter k 177721304993 ∧
    iter k 1263579459346 ≠ iter k 11372215134113 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4184
