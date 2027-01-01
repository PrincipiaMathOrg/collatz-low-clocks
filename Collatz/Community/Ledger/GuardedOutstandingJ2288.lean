set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2288.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2288, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2288 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2288.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2288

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










/-- Cell 0 at j = 2288: u = 0 + 2288*2 = 4576, B = 2635858, arrivals 66/131. -/
theorem cell0_arrivals :
    iter 66 2635858 = 1 ∧ iter 131 23722721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2635858 ↔ P 23722721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2635858 ≠ iter k 23722721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2288: u = 1 + 2288*4 = 9153, B = 5272210, arrivals 67/100. -/
theorem cell1_arrivals :
    iter 67 5272210 = 1 ∧ iter 100 47449889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5272210 ↔ P 47449889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5272210 ≠ iter k 47449889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2288: u = 7 + 2288*8 = 18311, B = 10547218, arrivals 117/228. -/
theorem cell2_arrivals :
    iter 117 10547218 = 1 ∧ iter 228 94924961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10547218 ↔ P 94924961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10547218 ≠ iter k 94924961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2288: u = 11 + 2288*16 = 36619, B = 21092626, arrivals 134/172. -/
theorem cell3_arrivals :
    iter 134 21092626 = 1 ∧ iter 172 189833633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21092626 ↔ P 189833633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 21092626 = iter 171 189833633 := by
  decide +kernel
/-- Cell 4 at j = 2288: u = 19 + 2288*32 = 73235, B = 42183442, arrivals 103/200. -/
theorem cell4_arrivals :
    iter 103 42183442 = 1 ∧ iter 200 379650977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42183442 ↔ P 379650977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42183442 ≠ iter k 379650977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2288: u = 3 + 2288*64 = 146435, B = 84346642, arrivals 104/71. -/
theorem cell5_arrivals :
    iter 104 84346642 = 1 ∧ iter 71 759119777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84346642 ↔ P 759119777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84346642 ≠ iter k 759119777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2288: u = 99 + 2288*128 = 292963, B = 168746770, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 168746770 = 1 ∧ iter 91 1518720929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168746770 ↔ P 1518720929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 200675. -/
theorem cell6_meet : iter 43 168746770 = iter 43 1518720929 := by
  decide +kernel
/-- Cell 7 at j = 2288: u = 35 + 2288*256 = 585763, B = 337399570, arrivals 233/233. -/
theorem cell7_arrivals :
    iter 233 337399570 = 1 ∧ iter 233 3036596129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337399570 ↔ P 3036596129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33778055. -/
theorem cell7_meet : iter 16 337399570 = iter 16 3036596129 := by
  decide +kernel
/-- Cell 8 at j = 2288: u = 419 + 2288*512 = 1171875, B = 675000082, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 675000082 = 1 ∧ iter 123 6075000737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675000082 ↔ P 6075000737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 50682170. -/
theorem cell8_meet : iter 18 675000082 = iter 18 6075000737 := by
  decide +kernel
/-- Cell 9 at j = 2288: u = 675 + 2288*1024 = 2343587, B = 1349906194, arrivals 94/140. -/
theorem cell9_arrivals :
    iter 94 1349906194 = 1 ∧ iter 140 12149155745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1349906194 ↔ P 12149155745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1349906194 = iter 139 12149155745 := by
  decide +kernel
/-- Cell 10 at j = 2288: u = 163 + 2288*2048 = 4685987, B = 2699128594, arrivals 109/198. -/
theorem cell10_arrivals :
    iter 109 2699128594 = 1 ∧ iter 198 24292157345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2699128594 ↔ P 24292157345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2699128594 ≠ iter k 24292157345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2288: u = 1187 + 2288*4096 = 9372835, B = 5398753042, arrivals 142/110. -/
theorem cell11_arrivals :
    iter 142 5398753042 = 1 ∧ iter 110 48588777377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5398753042 ↔ P 48588777377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 5398753042 = iter 141 48588777377 := by
  decide +kernel
/-- Cell 12 at j = 2288: u = 7331 + 2288*8192 = 18750627, B = 10800361234, arrivals 200/181. -/
theorem cell12_arrivals :
    iter 200 10800361234 = 1 ∧ iter 181 97203251105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10800361234 ↔ P 97203251105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10800361234 ≠ iter k 97203251105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2288: u = 3235 + 2288*16384 = 37489827, B = 21594140434, arrivals 117/209. -/
theorem cell13_arrivals :
    iter 117 21594140434 = 1 ∧ iter 209 194347263905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21594140434 ↔ P 194347263905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 21594140434 = iter 208 194347263905 := by
  decide +kernel
/-- Cell 14 at j = 2288: u = 11427 + 2288*32768 = 74984611, B = 43191136018, arrivals 221/221. -/
theorem cell14_arrivals :
    iter 221 43191136018 = 1 ∧ iter 221 388720224161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43191136018 ↔ P 388720224161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 113, value 58772. -/
theorem cell14_meet : iter 113 43191136018 = iter 113 388720224161 := by
  decide +kernel
/-- Cell 16 at j = 2288: u = 27811 + 2288*131072 = 299920547, B = 172754235154, arrivals 204/223. -/
theorem cell16_arrivals :
    iter 204 172754235154 = 1 ∧ iter 223 1554788116385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172754235154 ↔ P 1554788116385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 172754235154 ≠ iter k 1554788116385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2288: u = 224419 + 2288*262144 = 600009891, B = 345605697298, arrivals 83/205. -/
theorem cell17_arrivals :
    iter 83 345605697298 = 1 ∧ iter 205 3110451275681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345605697298 ↔ P 3110451275681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 345605697298 = iter 204 3110451275681 := by
  decide +kernel
/-- Cell 18 at j = 2288: u = 93347 + 2288*524288 = 1199664291, B = 691006631698, arrivals 149/244. -/
theorem cell18_arrivals :
    iter 149 691006631698 = 1 ∧ iter 244 6219059685281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691006631698 ↔ P 6219059685281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 691006631698 ≠ iter k 6219059685281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2288: u = 409824419 + 2288*452984832 = 1036839120035, B = 597219333140242, arrivals 192/249. -/
theorem cell28_arrivals :
    iter 192 597219333140242 = 1 ∧ iter 249 5374973998262177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597219333140242 ↔ P 5374973998262177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 597219333140242 ≠ iter k 5374973998262177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2288: [0, 1, 2, 4, 5, 10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2635858 ≠ iter k 23722721 ∧
    iter k 5272210 ≠ iter k 47449889 ∧
    iter k 10547218 ≠ iter k 94924961 ∧
    iter k 42183442 ≠ iter k 379650977 ∧
    iter k 84346642 ≠ iter k 759119777 ∧
    iter k 2699128594 ≠ iter k 24292157345 ∧
    iter k 10800361234 ≠ iter k 97203251105 ∧
    iter k 172754235154 ≠ iter k 1554788116385 ∧
    iter k 691006631698 ≠ iter k 6219059685281 ∧
    iter k 597219333140242 ≠ iter k 5374973998262177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2288
