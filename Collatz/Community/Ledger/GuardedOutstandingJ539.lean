set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 539.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 539, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 539 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 539.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ539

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










/-- Cell 0 at j = 539: u = 0 + 539*2 = 1078, B = 621010, arrivals 94/121. -/
theorem cell0_arrivals :
    iter 94 621010 = 1 ∧ iter 121 5589089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621010 ↔ P 5589089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 621010 ≠ iter k 5589089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 539: u = 1 + 539*4 = 2157, B = 1242514, arrivals 114/95. -/
theorem cell1_arrivals :
    iter 114 1242514 = 1 ∧ iter 95 11182625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1242514 ↔ P 11182625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1242514 ≠ iter k 11182625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 539: u = 7 + 539*8 = 4319, B = 2487826, arrivals 77/199. -/
theorem cell2_arrivals :
    iter 77 2487826 = 1 ∧ iter 199 22390433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2487826 ↔ P 22390433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 198, value 2. -/
theorem cell2_meet : iter 198 2487826 = iter 198 22390433 := by
  decide +kernel
/-- Cell 3 at j = 539: u = 11 + 539*16 = 8635, B = 4973842, arrivals 135/181. -/
theorem cell3_arrivals :
    iter 135 4973842 = 1 ∧ iter 181 44764577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4973842 ↔ P 44764577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 4973842 = iter 180 44764577 := by
  decide +kernel
/-- Cell 4 at j = 539: u = 19 + 539*32 = 17267, B = 9945874, arrivals 201/201. -/
theorem cell4_arrivals :
    iter 201 9945874 = 1 ∧ iter 201 89512865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9945874 ↔ P 89512865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 504650. -/
theorem cell4_meet : iter 36 9945874 = iter 36 89512865 := by
  decide +kernel
/-- Cell 5 at j = 539: u = 3 + 539*64 = 34499, B = 19871506, arrivals 183/183. -/
theorem cell5_arrivals :
    iter 183 19871506 = 1 ∧ iter 183 178843553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19871506 ↔ P 178843553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 70, value 7580. -/
theorem cell5_meet : iter 70 19871506 = iter 70 178843553 := by
  decide +kernel
/-- Cell 6 at j = 539: u = 99 + 539*128 = 69091, B = 39796498, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 39796498 = 1 ∧ iter 157 358168481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39796498 ↔ P 358168481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 1135829. -/
theorem cell6_meet : iter 40 39796498 = iter 40 358168481 := by
  decide +kernel
/-- Cell 7 at j = 539: u = 35 + 539*256 = 138019, B = 79499026, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 79499026 = 1 ∧ iter 131 715491233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79499026 ↔ P 715491233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 135984926. -/
theorem cell7_meet : iter 23 79499026 = iter 23 715491233 := by
  decide +kernel
/-- Cell 8 at j = 539: u = 419 + 539*512 = 276387, B = 159198994, arrivals 83/243. -/
theorem cell8_arrivals :
    iter 83 159198994 = 1 ∧ iter 243 1432790945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159198994 ↔ P 1432790945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 242, value 2. -/
theorem cell8_meet : iter 242 159198994 = iter 242 1432790945 := by
  decide +kernel
/-- Cell 9 at j = 539: u = 675 + 539*1024 = 552611, B = 318304018, arrivals 141/103. -/
theorem cell9_arrivals :
    iter 141 318304018 = 1 ∧ iter 103 2864736161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318304018 ↔ P 2864736161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 318304018 = iter 140 2864736161 := by
  decide +kernel
/-- Cell 10 at j = 539: u = 163 + 539*2048 = 1104035, B = 635924242, arrivals 131/104. -/
theorem cell10_arrivals :
    iter 131 635924242 = 1 ∧ iter 104 5723318177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635924242 ↔ P 5723318177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 635924242 ≠ iter k 5723318177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 539: u = 1187 + 539*4096 = 2208931, B = 1272344338, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 1272344338 = 1 ∧ iter 132 11451099041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1272344338 ↔ P 11451099041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 478748. -/
theorem cell11_meet : iter 51 1272344338 = iter 51 11451099041 := by
  decide +kernel
/-- Cell 12 at j = 539: u = 7331 + 539*8192 = 4422819, B = 2547543826, arrivals 117/190. -/
theorem cell12_arrivals :
    iter 117 2547543826 = 1 ∧ iter 190 22927894433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2547543826 ↔ P 22927894433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2547543826 ≠ iter k 22927894433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 539: u = 3235 + 539*16384 = 8834211, B = 5088505618, arrivals 126/137. -/
theorem cell13_arrivals :
    iter 126 5088505618 = 1 ∧ iter 137 45796550561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5088505618 ↔ P 45796550561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5088505618 ≠ iter k 45796550561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 539: u = 11427 + 539*32768 = 17673379, B = 10179866386, arrivals 138/184. -/
theorem cell14_arrivals :
    iter 138 10179866386 = 1 ∧ iter 184 91618797473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10179866386 ↔ P 91618797473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 10179866386 = iter 183 91618797473 := by
  decide +kernel
/-- Cell 16 at j = 539: u = 27811 + 539*131072 = 70675619, B = 40709156626, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 40709156626 = 1 ∧ iter 167 366382409633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40709156626 ↔ P 366382409633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 80594849. -/
theorem cell16_meet : iter 28 40709156626 = iter 28 366382409633 := by
  decide +kernel
/-- Cell 17 at j = 539: u = 224419 + 539*262144 = 141520035, B = 81515540242, arrivals 122/260. -/
theorem cell17_arrivals :
    iter 122 81515540242 = 1 ∧ iter 260 733639862177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81515540242 ↔ P 733639862177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 259, value 2. -/
theorem cell17_meet : iter 259 81515540242 = iter 259 733639862177 := by
  decide +kernel
/-- Cell 18 at j = 539: u = 93347 + 539*524288 = 282684579, B = 162826317586, arrivals 196/158. -/
theorem cell18_arrivals :
    iter 196 162826317586 = 1 ∧ iter 158 1465436858273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162826317586 ↔ P 1465436858273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 162826317586 = iter 195 1465436858273 := by
  decide +kernel
/-- Cell 28 at j = 539: u = 409824419 + 539*452984832 = 244568648867, B = 140871541747474, arrivals 174/201. -/
theorem cell28_arrivals :
    iter 174 140871541747474 = 1 ∧ iter 201 1267843875727265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140871541747474 ↔ P 1267843875727265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 140871541747474 ≠ iter k 1267843875727265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 539: [0, 1, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 621010 ≠ iter k 5589089 ∧
    iter k 1242514 ≠ iter k 11182625 ∧
    iter k 635924242 ≠ iter k 5723318177 ∧
    iter k 2547543826 ≠ iter k 22927894433 ∧
    iter k 5088505618 ≠ iter k 45796550561 ∧
    iter k 140871541747474 ≠ iter k 1267843875727265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ539
