set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 792.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 792, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 792 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 792.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ792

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










/-- Cell 0 at j = 792: u = 0 + 792*2 = 1584, B = 912466, arrivals 112/112. -/
theorem cell0_arrivals :
    iter 112 912466 = 1 ∧ iter 112 8212193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912466 ↔ P 8212193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 55, value 15644. -/
theorem cell0_meet : iter 55 912466 = iter 55 8212193 := by
  decide +kernel
/-- Cell 1 at j = 792: u = 1 + 792*4 = 3169, B = 1825426, arrivals 113/105. -/
theorem cell1_arrivals :
    iter 113 1825426 = 1 ∧ iter 105 16428833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1825426 ↔ P 16428833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1825426 = iter 112 16428833 := by
  decide +kernel
/-- Cell 2 at j = 792: u = 7 + 792*8 = 6343, B = 3653650, arrivals 133/79. -/
theorem cell2_arrivals :
    iter 133 3653650 = 1 ∧ iter 79 32882849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3653650 ↔ P 32882849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3653650 = iter 132 32882849 := by
  decide +kernel
/-- Cell 3 at j = 792: u = 11 + 792*16 = 12683, B = 7305490, arrivals 96/129. -/
theorem cell3_arrivals :
    iter 96 7305490 = 1 ∧ iter 129 65749409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7305490 ↔ P 65749409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7305490 ≠ iter k 65749409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 792: u = 19 + 792*32 = 25363, B = 14609170, arrivals 130/116. -/
theorem cell4_arrivals :
    iter 130 14609170 = 1 ∧ iter 116 131482529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14609170 ↔ P 131482529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 14609170 = iter 129 131482529 := by
  decide +kernel
/-- Cell 5 at j = 792: u = 3 + 792*64 = 50691, B = 29198098, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 29198098 = 1 ∧ iter 155 262782881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29198098 ↔ P 262782881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 12486008. -/
theorem cell5_meet : iter 25 29198098 = iter 25 262782881 := by
  decide +kernel
/-- Cell 6 at j = 792: u = 99 + 792*128 = 101475, B = 58449682, arrivals 132/118. -/
theorem cell6_arrivals :
    iter 132 58449682 = 1 ∧ iter 118 526047137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58449682 ↔ P 526047137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 58449682 = iter 131 526047137 := by
  decide +kernel
/-- Cell 7 at j = 792: u = 35 + 792*256 = 202787, B = 116805394, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 116805394 = 1 ∧ iter 84 1051248545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116805394 ↔ P 1051248545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11693729. -/
theorem cell7_meet : iter 16 116805394 = iter 16 1051248545 := by
  decide +kernel
/-- Cell 8 at j = 792: u = 419 + 792*512 = 405923, B = 233811730, arrivals 223/223. -/
theorem cell8_arrivals :
    iter 223 233811730 = 1 ∧ iter 223 2104305569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233811730 ↔ P 2104305569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 17555681. -/
theorem cell8_meet : iter 18 233811730 = iter 18 2104305569 := by
  decide +kernel
/-- Cell 9 at j = 792: u = 675 + 792*1024 = 811683, B = 467529490, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 467529490 = 1 ∧ iter 121 4207765409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467529490 ↔ P 4207765409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 7404815. -/
theorem cell9_meet : iter 25 467529490 = iter 25 4207765409 := by
  decide +kernel
/-- Cell 10 at j = 792: u = 163 + 792*2048 = 1622179, B = 934375186, arrivals 68/152. -/
theorem cell10_arrivals :
    iter 68 934375186 = 1 ∧ iter 152 8409376673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934375186 ↔ P 8409376673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 934375186 = iter 151 8409376673 := by
  decide +kernel
/-- Cell 11 at j = 792: u = 1187 + 792*4096 = 3245219, B = 1869246226, arrivals 123/88. -/
theorem cell11_arrivals :
    iter 123 1869246226 = 1 ∧ iter 88 16823216033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1869246226 ↔ P 16823216033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1869246226 ≠ iter k 16823216033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 792: u = 7331 + 792*8192 = 6495395, B = 3741347602, arrivals 170/170. -/
theorem cell12_arrivals :
    iter 170 3741347602 = 1 ∧ iter 170 33672128417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3741347602 ↔ P 33672128417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 173. -/
theorem cell12_meet : iter 148 3741347602 = iter 148 33672128417 := by
  decide +kernel
/-- Cell 13 at j = 792: u = 3235 + 792*16384 = 12979363, B = 7476113170, arrivals 182/163. -/
theorem cell13_arrivals :
    iter 182 7476113170 = 1 ∧ iter 163 67285018529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7476113170 ↔ P 67285018529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7476113170 ≠ iter k 67285018529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 792: u = 11427 + 792*32768 = 25963683, B = 14955081490, arrivals 172/107. -/
theorem cell14_arrivals :
    iter 172 14955081490 = 1 ∧ iter 107 134595733409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14955081490 ↔ P 134595733409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14955081490 ≠ iter k 134595733409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 792: u = 27811 + 792*131072 = 103836835, B = 59810017042, arrivals 174/231. -/
theorem cell16_arrivals :
    iter 174 59810017042 = 1 ∧ iter 231 538290153377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59810017042 ↔ P 538290153377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 59810017042 ≠ iter k 538290153377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 792: u = 224419 + 792*262144 = 207842467, B = 119717261074, arrivals 175/232. -/
theorem cell17_arrivals :
    iter 175 119717261074 = 1 ∧ iter 232 1077455349665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119717261074 ↔ P 1077455349665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 119717261074 ≠ iter k 1077455349665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 792: u = 93347 + 792*524288 = 415329443, B = 239229759250, arrivals 233/133. -/
theorem cell18_arrivals :
    iter 233 239229759250 = 1 ∧ iter 133 2153067833249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239229759250 ↔ P 2153067833249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 239229759250 = iter 232 2153067833249 := by
  decide +kernel
/-- Cell 28 at j = 792: u = 409824419 + 792*452984832 = 359173811363, B = 206884115345170, arrivals 165/238. -/
theorem cell28_arrivals :
    iter 165 206884115345170 = 1 ∧ iter 238 1861957038106529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206884115345170 ↔ P 1861957038106529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 206884115345170 ≠ iter k 1861957038106529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 792: [3, 11, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7305490 ≠ iter k 65749409 ∧
    iter k 1869246226 ≠ iter k 16823216033 ∧
    iter k 7476113170 ≠ iter k 67285018529 ∧
    iter k 14955081490 ≠ iter k 134595733409 ∧
    iter k 59810017042 ≠ iter k 538290153377 ∧
    iter k 119717261074 ≠ iter k 1077455349665 ∧
    iter k 206884115345170 ≠ iter k 1861957038106529 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ792
