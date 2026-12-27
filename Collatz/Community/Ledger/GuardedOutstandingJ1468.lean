set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1468.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1468, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1468 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1468.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1468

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










/-- Cell 0 at j = 1468: u = 0 + 1468*2 = 2936, B = 1691218, arrivals 105/105. -/
theorem cell0_arrivals :
    iter 105 1691218 = 1 ∧ iter 105 15220961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1691218 ↔ P 15220961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 173. -/
theorem cell0_meet : iter 83 1691218 = iter 83 15220961 := by
  decide +kernel
/-- Cell 1 at j = 1468: u = 1 + 1468*4 = 5873, B = 3382930, arrivals 90/106. -/
theorem cell1_arrivals :
    iter 90 3382930 = 1 ∧ iter 106 30446369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3382930 ↔ P 30446369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3382930 = iter 105 30446369 := by
  decide +kernel
/-- Cell 2 at j = 1468: u = 7 + 1468*8 = 11751, B = 6768658, arrivals 145/107. -/
theorem cell2_arrivals :
    iter 145 6768658 = 1 ∧ iter 107 60917921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6768658 ↔ P 60917921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 6768658 = iter 144 60917921 := by
  decide +kernel
/-- Cell 3 at j = 1468: u = 11 + 1468*16 = 23499, B = 13535506, arrivals 173/173. -/
theorem cell3_arrivals :
    iter 173 13535506 = 1 ∧ iter 173 121819553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13535506 ↔ P 121819553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 371702. -/
theorem cell3_meet : iter 67 13535506 = iter 67 121819553 := by
  decide +kernel
/-- Cell 4 at j = 1468: u = 19 + 1468*32 = 46995, B = 27069202, arrivals 93/93. -/
theorem cell4_arrivals :
    iter 93 27069202 = 1 ∧ iter 93 243622817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27069202 ↔ P 243622817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 1143272. -/
theorem cell4_meet : iter 22 27069202 = iter 22 243622817 := by
  decide +kernel
/-- Cell 5 at j = 1468: u = 3 + 1468*64 = 93955, B = 54118162, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 54118162 = 1 ∧ iter 110 487063457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54118162 ↔ P 487063457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 6508856. -/
theorem cell5_meet : iter 30 54118162 = iter 30 487063457 := by
  decide +kernel
/-- Cell 6 at j = 1468: u = 99 + 1468*128 = 188003, B = 108289810, arrivals 79/122. -/
theorem cell6_arrivals :
    iter 79 108289810 = 1 ∧ iter 122 974608289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108289810 ↔ P 974608289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108289810 ≠ iter k 974608289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1468: u = 35 + 1468*256 = 375843, B = 216485650, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 216485650 = 1 ∧ iter 112 1948370849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216485650 ↔ P 1948370849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21673010. -/
theorem cell7_meet : iter 16 216485650 = iter 16 1948370849 := by
  decide +kernel
/-- Cell 8 at j = 1468: u = 419 + 1468*512 = 752035, B = 433172242, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 433172242 = 1 ∧ iter 113 3898550177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433172242 ↔ P 3898550177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 10290989. -/
theorem cell8_meet : iter 26 433172242 = iter 26 3898550177 := by
  decide +kernel
/-- Cell 9 at j = 1468: u = 675 + 1468*1024 = 1503907, B = 866250514, arrivals 98/179. -/
theorem cell9_arrivals :
    iter 98 866250514 = 1 ∧ iter 179 7796254625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866250514 ↔ P 7796254625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 866250514 ≠ iter k 7796254625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1468: u = 163 + 1468*2048 = 3006627, B = 1731817234, arrivals 99/256. -/
theorem cell10_arrivals :
    iter 99 1731817234 = 1 ∧ iter 256 15586355105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1731817234 ↔ P 15586355105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1731817234 ≠ iter k 15586355105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1468: u = 1187 + 1468*4096 = 6014115, B = 3464130322, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 3464130322 = 1 ∧ iter 116 31177172897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3464130322 ↔ P 31177172897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 5786597. -/
theorem cell11_meet : iter 33 3464130322 = iter 33 31177172897 := by
  decide +kernel
/-- Cell 12 at j = 1468: u = 7331 + 1468*8192 = 12033187, B = 6931115794, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 6931115794 = 1 ∧ iter 155 62380042145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6931115794 ↔ P 62380042145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 38. -/
theorem cell12_meet : iter 140 6931115794 = iter 140 62380042145 := by
  decide +kernel
/-- Cell 13 at j = 1468: u = 3235 + 1468*16384 = 24054947, B = 13855649554, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 13855649554 = 1 ∧ iter 183 124700845985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13855649554 ↔ P 124700845985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 1099721. -/
theorem cell13_meet : iter 58 13855649554 = iter 58 124700845985 := by
  decide +kernel
/-- Cell 14 at j = 1468: u = 11427 + 1468*32768 = 48114851, B = 27714154258, arrivals 184/149. -/
theorem cell14_arrivals :
    iter 184 27714154258 = 1 ∧ iter 149 249427388321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27714154258 ↔ P 249427388321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27714154258 ≠ iter k 249427388321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1468: u = 27811 + 1468*131072 = 192441507, B = 110846308114, arrivals 121/121. -/
theorem cell16_arrivals :
    iter 121 110846308114 = 1 ∧ iter 121 997616773025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110846308114 ↔ P 997616773025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 246881720. -/
theorem cell16_meet : iter 31 110846308114 = iter 31 997616773025 := by
  decide +kernel
/-- Cell 17 at j = 1468: u = 224419 + 1468*262144 = 385051811, B = 221789843218, arrivals 160/160. -/
theorem cell17_arrivals :
    iter 160 221789843218 = 1 ∧ iter 160 1996108588961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221789843218 ↔ P 1996108588961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 16319. -/
theorem cell17_meet : iter 76 221789843218 = iter 76 1996108588961 := by
  decide +kernel
/-- Cell 18 at j = 1468: u = 93347 + 1468*524288 = 769748131, B = 443374923538, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 443374923538 = 1 ∧ iter 180 3990374311841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443374923538 ↔ P 3990374311841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 278678. -/
theorem cell18_meet : iter 84 443374923538 = iter 84 3990374311841 := by
  decide +kernel
/-- Cell 28 at j = 1468: u = 409824419 + 1468*452984832 = 665391557795, B = 383265537290002, arrivals 128/391. -/
theorem cell28_arrivals :
    iter 128 383265537290002 = 1 ∧ iter 391 3449389835610017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383265537290002 ↔ P 3449389835610017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 383265537290002 ≠ iter k 3449389835610017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1468: [6, 9, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 108289810 ≠ iter k 974608289 ∧
    iter k 866250514 ≠ iter k 7796254625 ∧
    iter k 1731817234 ≠ iter k 15586355105 ∧
    iter k 27714154258 ≠ iter k 249427388321 ∧
    iter k 383265537290002 ≠ iter k 3449389835610017 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1468
