set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2079.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2079, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2079 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2079.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2079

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










/-- Cell 0 at j = 2079: u = 0 + 2079*2 = 4158, B = 2395090, arrivals 99/99. -/
theorem cell0_arrivals :
    iter 99 2395090 = 1 ∧ iter 99 21555809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2395090 ↔ P 21555809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 91145. -/
theorem cell0_meet : iter 38 2395090 = iter 38 21555809 := by
  decide +kernel
/-- Cell 1 at j = 2079: u = 1 + 2079*4 = 8317, B = 4790674, arrivals 135/89. -/
theorem cell1_arrivals :
    iter 135 4790674 = 1 ∧ iter 89 43116065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4790674 ↔ P 43116065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4790674 = iter 134 43116065 := by
  decide +kernel
/-- Cell 2 at j = 2079: u = 7 + 2079*8 = 16639, B = 9584146, arrivals 128/71. -/
theorem cell2_arrivals :
    iter 128 9584146 = 1 ∧ iter 71 86257313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9584146 ↔ P 86257313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9584146 ≠ iter k 86257313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2079: u = 11 + 2079*16 = 33275, B = 19166482, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 19166482 = 1 ∧ iter 91 172498337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19166482 ↔ P 172498337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 404750. -/
theorem cell3_meet : iter 23 19166482 = iter 23 172498337 := by
  decide +kernel
/-- Cell 4 at j = 2079: u = 19 + 2079*32 = 66547, B = 38331154, arrivals 157/195. -/
theorem cell4_arrivals :
    iter 157 38331154 = 1 ∧ iter 195 344980385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38331154 ↔ P 344980385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 38331154 = iter 194 344980385 := by
  decide +kernel
/-- Cell 5 at j = 2079: u = 3 + 2079*64 = 133059, B = 76642066, arrivals 104/93. -/
theorem cell5_arrivals :
    iter 104 76642066 = 1 ∧ iter 93 689778593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76642066 ↔ P 689778593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76642066 ≠ iter k 689778593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2079: u = 99 + 2079*128 = 266211, B = 153337618, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 153337618 = 1 ∧ iter 159 1380038561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153337618 ↔ P 1380038561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 216119. -/
theorem cell6_meet : iter 38 153337618 = iter 38 1380038561 := by
  decide +kernel
/-- Cell 7 at j = 2079: u = 35 + 2079*256 = 532259, B = 306581266, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 306581266 = 1 ∧ iter 95 2759231393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306581266 ↔ P 2759231393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 69058676. -/
theorem cell7_meet : iter 18 306581266 = iter 18 2759231393 := by
  decide +kernel
/-- Cell 8 at j = 2079: u = 419 + 2079*512 = 1064867, B = 613363474, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 613363474 = 1 ∧ iter 172 5520271265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613363474 ↔ P 5520271265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 14571839. -/
theorem cell8_meet : iter 26 613363474 = iter 26 5520271265 := by
  decide +kernel
/-- Cell 9 at j = 2079: u = 675 + 2079*1024 = 2129571, B = 1226632978, arrivals 162/97. -/
theorem cell9_arrivals :
    iter 162 1226632978 = 1 ∧ iter 97 11039696801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226632978 ↔ P 11039696801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1226632978 ≠ iter k 11039696801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2079: u = 163 + 2079*2048 = 4257955, B = 2452582162, arrivals 109/136. -/
theorem cell10_arrivals :
    iter 109 2452582162 = 1 ∧ iter 136 22073239457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2452582162 ↔ P 22073239457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2452582162 ≠ iter k 22073239457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2079: u = 1187 + 2079*4096 = 8516771, B = 4905660178, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 4905660178 = 1 ∧ iter 107 44150941601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4905660178 ↔ P 44150941601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 1168085. -/
theorem cell11_meet : iter 58 4905660178 = iter 58 44150941601 := by
  decide +kernel
/-- Cell 12 at j = 2079: u = 7331 + 2079*8192 = 17038499, B = 9814175506, arrivals 138/165. -/
theorem cell12_arrivals :
    iter 138 9814175506 = 1 ∧ iter 165 88327579553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9814175506 ↔ P 88327579553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9814175506 ≠ iter k 88327579553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2079: u = 3235 + 2079*16384 = 34065571, B = 19621768978, arrivals 204/177. -/
theorem cell13_arrivals :
    iter 204 19621768978 = 1 ∧ iter 177 176595920801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19621768978 ↔ P 176595920801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19621768978 ≠ iter k 176595920801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2079: u = 11427 + 2079*32768 = 68136099, B = 39246393106, arrivals 162/162. -/
theorem cell14_arrivals :
    iter 162 39246393106 = 1 ∧ iter 162 353217537953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39246393106 ↔ P 353217537953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 12459917. -/
theorem cell14_meet : iter 56 39246393106 = iter 56 353217537953 := by
  decide +kernel
/-- Cell 16 at j = 2079: u = 27811 + 2079*131072 = 272526499, B = 156975263506, arrivals 112/180. -/
theorem cell16_arrivals :
    iter 112 156975263506 = 1 ∧ iter 180 1412777371553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156975263506 ↔ P 1412777371553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 156975263506 = iter 179 1412777371553 := by
  decide +kernel
/-- Cell 17 at j = 2079: u = 224419 + 2079*262144 = 545221795, B = 314047754002, arrivals 208/165. -/
theorem cell17_arrivals :
    iter 208 314047754002 = 1 ∧ iter 165 2826429786017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314047754002 ↔ P 2826429786017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 314047754002 ≠ iter k 2826429786017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2079: u = 93347 + 2079*524288 = 1090088099, B = 627890745106, arrivals 117/228. -/
theorem cell18_arrivals :
    iter 117 627890745106 = 1 ∧ iter 228 5651016705953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627890745106 ↔ P 5651016705953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 627890745106 ≠ iter k 5651016705953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2079: u = 409824419 + 2079*452984832 = 942165290147, B = 542687207124754, arrivals 287/187. -/
theorem cell28_arrivals :
    iter 287 542687207124754 = 1 ∧ iter 187 4884184864122785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542687207124754 ↔ P 4884184864122785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 542687207124754 = iter 286 4884184864122785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2079: [2, 5, 9, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9584146 ≠ iter k 86257313 ∧
    iter k 76642066 ≠ iter k 689778593 ∧
    iter k 1226632978 ≠ iter k 11039696801 ∧
    iter k 2452582162 ≠ iter k 22073239457 ∧
    iter k 9814175506 ≠ iter k 88327579553 ∧
    iter k 19621768978 ≠ iter k 176595920801 ∧
    iter k 314047754002 ≠ iter k 2826429786017 ∧
    iter k 627890745106 ≠ iter k 5651016705953 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2079
