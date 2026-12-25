set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1533.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1533, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1533 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1533.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1533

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










/-- Cell 0 at j = 1533: u = 0 + 1533*2 = 3066, B = 1766098, arrivals 97/67. -/
theorem cell0_arrivals :
    iter 97 1766098 = 1 ∧ iter 67 15894881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1766098 ↔ P 15894881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1766098 = iter 96 15894881 := by
  decide +kernel
/-- Cell 1 at j = 1533: u = 1 + 1533*4 = 6133, B = 3532690, arrivals 98/163. -/
theorem cell1_arrivals :
    iter 98 3532690 = 1 ∧ iter 163 31794209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3532690 ↔ P 31794209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3532690 ≠ iter k 31794209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1533: u = 7 + 1533*8 = 12271, B = 7068178, arrivals 88/91. -/
theorem cell2_arrivals :
    iter 88 7068178 = 1 ∧ iter 91 63613601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7068178 ↔ P 63613601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7068178 ≠ iter k 63613601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1533: u = 11 + 1533*16 = 24539, B = 14134546, arrivals 127/54. -/
theorem cell3_arrivals :
    iter 127 14134546 = 1 ∧ iter 54 127210913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14134546 ↔ P 127210913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14134546 ≠ iter k 127210913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1533: u = 19 + 1533*32 = 49075, B = 28267282, arrivals 147/71. -/
theorem cell4_arrivals :
    iter 147 28267282 = 1 ∧ iter 71 254405537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28267282 ↔ P 254405537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 28267282 = iter 146 254405537 := by
  decide +kernel
/-- Cell 5 at j = 1533: u = 3 + 1533*64 = 98115, B = 56514322, arrivals 121/148. -/
theorem cell5_arrivals :
    iter 121 56514322 = 1 ∧ iter 148 508628897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56514322 ↔ P 508628897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56514322 ≠ iter k 508628897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1533: u = 99 + 1533*128 = 196323, B = 113082130, arrivals 214/214. -/
theorem cell6_arrivals :
    iter 214 113082130 = 1 ∧ iter 214 1017739169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113082130 ↔ P 1017739169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 12089351. -/
theorem cell6_meet : iter 27 113082130 = iter 27 1017739169 := by
  decide +kernel
/-- Cell 7 at j = 1533: u = 35 + 1533*256 = 392483, B = 226070290, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 226070290 = 1 ∧ iter 123 2034632609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226070290 ↔ P 2034632609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 12084329. -/
theorem cell7_meet : iter 28 226070290 = iter 28 2034632609 := by
  decide +kernel
/-- Cell 8 at j = 1533: u = 419 + 1533*512 = 785315, B = 452341522, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 452341522 = 1 ∧ iter 97 4071073697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452341522 ↔ P 4071073697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 10746398. -/
theorem cell8_meet : iter 26 452341522 = iter 26 4071073697 := by
  decide +kernel
/-- Cell 9 at j = 1533: u = 675 + 1533*1024 = 1570467, B = 904589074, arrivals 152/95. -/
theorem cell9_arrivals :
    iter 152 904589074 = 1 ∧ iter 95 8141301665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904589074 ↔ P 8141301665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 904589074 ≠ iter k 8141301665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1533: u = 163 + 1533*2048 = 3139747, B = 1808494354, arrivals 153/180. -/
theorem cell10_arrivals :
    iter 153 1808494354 = 1 ∧ iter 180 16276449185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1808494354 ↔ P 16276449185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1808494354 ≠ iter k 16276449185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1533: u = 1187 + 1533*4096 = 6280355, B = 3617484562, arrivals 173/146. -/
theorem cell11_arrivals :
    iter 173 3617484562 = 1 ∧ iter 146 32557361057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3617484562 ↔ P 32557361057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3617484562 ≠ iter k 32557361057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1533: u = 7331 + 1533*8192 = 12565667, B = 7237824274, arrivals 98/163. -/
theorem cell12_arrivals :
    iter 98 7237824274 = 1 ∧ iter 163 65140418465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7237824274 ↔ P 65140418465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7237824274 ≠ iter k 65140418465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1533: u = 3235 + 1533*16384 = 25119907, B = 14469066514, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 14469066514 = 1 ∧ iter 129 130221598625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14469066514 ↔ P 130221598625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 806564. -/
theorem cell13_meet : iter 49 14469066514 = iter 49 130221598625 := by
  decide +kernel
/-- Cell 14 at j = 1533: u = 11427 + 1533*32768 = 50244771, B = 28940988178, arrivals 165/149. -/
theorem cell14_arrivals :
    iter 165 28940988178 = 1 ∧ iter 149 260468893601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28940988178 ↔ P 260468893601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 28940988178 = iter 164 260468893601 := by
  decide +kernel
/-- Cell 16 at j = 1533: u = 27811 + 1533*131072 = 200961187, B = 115753643794, arrivals 102/178. -/
theorem cell16_arrivals :
    iter 102 115753643794 = 1 ∧ iter 178 1041782794145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115753643794 ↔ P 1041782794145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 177, value 2. -/
theorem cell16_meet : iter 177 115753643794 = iter 177 1041782794145 := by
  decide +kernel
/-- Cell 17 at j = 1533: u = 224419 + 1533*262144 = 402091171, B = 231604514578, arrivals 84/214. -/
theorem cell17_arrivals :
    iter 84 231604514578 = 1 ∧ iter 214 2084440631201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231604514578 ↔ P 2084440631201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 231604514578 = iter 213 2084440631201 := by
  decide +kernel
/-- Cell 18 at j = 1533: u = 93347 + 1533*524288 = 803826851, B = 463004266258, arrivals 134/291. -/
theorem cell18_arrivals :
    iter 134 463004266258 = 1 ∧ iter 291 4167038396321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463004266258 ↔ P 4167038396321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 463004266258 ≠ iter k 4167038396321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1533: u = 409824419 + 1533*452984832 = 694835571875, B = 400225289400082, arrivals 220/174. -/
theorem cell28_arrivals :
    iter 220 400225289400082 = 1 ∧ iter 174 3602027604600737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400225289400082 ↔ P 3602027604600737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 400225289400082 = iter 219 3602027604600737 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1533: [1, 2, 3, 5, 9, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3532690 ≠ iter k 31794209 ∧
    iter k 7068178 ≠ iter k 63613601 ∧
    iter k 14134546 ≠ iter k 127210913 ∧
    iter k 56514322 ≠ iter k 508628897 ∧
    iter k 904589074 ≠ iter k 8141301665 ∧
    iter k 1808494354 ≠ iter k 16276449185 ∧
    iter k 3617484562 ≠ iter k 32557361057 ∧
    iter k 7237824274 ≠ iter k 65140418465 ∧
    iter k 463004266258 ≠ iter k 4167038396321 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1533
