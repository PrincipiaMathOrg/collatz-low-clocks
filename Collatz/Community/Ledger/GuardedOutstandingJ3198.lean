set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3198.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3198, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3198 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3198.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3198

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










/-- Cell 0 at j = 3198: u = 0 + 3198*2 = 6396, B = 3684178, arrivals 87/179. -/
theorem cell0_arrivals :
    iter 87 3684178 = 1 ∧ iter 179 33157601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3684178 ↔ P 33157601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3684178 = iter 178 33157601 := by
  decide +kernel
/-- Cell 1 at j = 3198: u = 1 + 3198*4 = 12793, B = 7368850, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 7368850 = 1 ∧ iter 96 66319649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7368850 ↔ P 66319649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 700256. -/
theorem cell1_meet : iter 24 7368850 = iter 24 66319649 := by
  decide +kernel
/-- Cell 2 at j = 3198: u = 7 + 3198*8 = 25591, B = 14740498, arrivals 89/127. -/
theorem cell2_arrivals :
    iter 89 14740498 = 1 ∧ iter 127 132664481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14740498 ↔ P 132664481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 14740498 = iter 126 132664481 := by
  decide +kernel
/-- Cell 3 at j = 3198: u = 11 + 3198*16 = 51179, B = 29479186, arrivals 182/112. -/
theorem cell3_arrivals :
    iter 182 29479186 = 1 ∧ iter 112 265312673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29479186 ↔ P 265312673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 29479186 = iter 181 265312673 := by
  decide +kernel
/-- Cell 4 at j = 3198: u = 19 + 3198*32 = 102355, B = 58956562, arrivals 99/91. -/
theorem cell4_arrivals :
    iter 99 58956562 = 1 ∧ iter 91 530609057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58956562 ↔ P 530609057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 58956562 = iter 98 530609057 := by
  decide +kernel
/-- Cell 5 at j = 3198: u = 3 + 3198*64 = 204675, B = 117892882, arrivals 184/184. -/
theorem cell5_arrivals :
    iter 184 117892882 = 1 ∧ iter 184 1061035937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117892882 ↔ P 1061035937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 3734417. -/
theorem cell5_meet : iter 24 117892882 = iter 24 1061035937 := by
  decide +kernel
/-- Cell 6 at j = 3198: u = 99 + 3198*128 = 409443, B = 235839250, arrivals 177/185. -/
theorem cell6_arrivals :
    iter 177 235839250 = 1 ∧ iter 185 2122553249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235839250 ↔ P 2122553249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 235839250 = iter 184 2122553249 := by
  decide +kernel
/-- Cell 7 at j = 3198: u = 35 + 3198*256 = 818723, B = 471584530, arrivals 102/140. -/
theorem cell7_arrivals :
    iter 102 471584530 = 1 ∧ iter 140 4244260769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471584530 ↔ P 4244260769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 471584530 = iter 139 4244260769 := by
  decide +kernel
/-- Cell 8 at j = 3198: u = 419 + 3198*512 = 1637795, B = 943370002, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 943370002 = 1 ∧ iter 95 8490330017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943370002 ↔ P 8490330017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 106248962. -/
theorem cell8_meet : iter 19 943370002 = iter 19 8490330017 := by
  decide +kernel
/-- Cell 9 at j = 3198: u = 675 + 3198*1024 = 3275427, B = 1886646034, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1886646034 = 1 ∧ iter 96 16979814305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1886646034 ↔ P 16979814305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 946523. -/
theorem cell9_meet : iter 49 1886646034 = iter 49 16979814305 := by
  decide +kernel
/-- Cell 10 at j = 3198: u = 163 + 3198*2048 = 6549667, B = 3772608274, arrivals 105/203. -/
theorem cell10_arrivals :
    iter 105 3772608274 = 1 ∧ iter 203 33953474465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3772608274 ↔ P 33953474465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3772608274 = iter 202 33953474465 := by
  decide +kernel
/-- Cell 11 at j = 3198: u = 1187 + 3198*4096 = 13100195, B = 7545712402, arrivals 209/144. -/
theorem cell11_arrivals :
    iter 209 7545712402 = 1 ∧ iter 144 67911411617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7545712402 ↔ P 67911411617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7545712402 ≠ iter k 67911411617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3198: u = 7331 + 3198*8192 = 26205347, B = 15094279954, arrivals 88/267. -/
theorem cell12_arrivals :
    iter 88 15094279954 = 1 ∧ iter 267 135848519585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15094279954 ↔ P 135848519585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15094279954 ≠ iter k 135848519585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3198: u = 3235 + 3198*16384 = 52399267, B = 30181977874, arrivals 211/184. -/
theorem cell13_arrivals :
    iter 211 30181977874 = 1 ∧ iter 184 271637800865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30181977874 ↔ P 271637800865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30181977874 ≠ iter k 271637800865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3198: u = 11427 + 3198*32768 = 104803491, B = 60366810898, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 60366810898 = 1 ∧ iter 128 543301298081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60366810898 ↔ P 543301298081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 15952997. -/
theorem cell14_meet : iter 42 60366810898 = iter 42 543301298081 := by
  decide +kernel
/-- Cell 16 at j = 3198: u = 27811 + 3198*131072 = 419196067, B = 241456934674, arrivals 271/214. -/
theorem cell16_arrivals :
    iter 271 241456934674 = 1 ∧ iter 214 2173112412065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241456934674 ↔ P 2173112412065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 241456934674 ≠ iter k 2173112412065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3198: u = 224419 + 3198*262144 = 838560931, B = 483011096338, arrivals 142/280. -/
theorem cell17_arrivals :
    iter 142 483011096338 = 1 ∧ iter 280 4347099867041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483011096338 ↔ P 4347099867041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 279, value 2. -/
theorem cell17_meet : iter 279 483011096338 = iter 279 4347099867041 := by
  decide +kernel
/-- Cell 18 at j = 3198: u = 93347 + 3198*524288 = 1676766371, B = 965817429778, arrivals 105/211. -/
theorem cell18_arrivals :
    iter 105 965817429778 = 1 ∧ iter 211 8692356868001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965817429778 ↔ P 8692356868001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 965817429778 = iter 210 8692356868001 := by
  decide +kernel
/-- Cell 28 at j = 3198: u = 409824419 + 3198*452984832 = 1449055317155, B = 834655862681362, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 834655862681362 = 1 ∧ iter 221 7511902764132257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834655862681362 ↔ P 7511902764132257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 126, value 1247744. -/
theorem cell28_meet : iter 126 834655862681362 = iter 126 7511902764132257 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3198: [11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7545712402 ≠ iter k 67911411617 ∧
    iter k 15094279954 ≠ iter k 135848519585 ∧
    iter k 30181977874 ≠ iter k 271637800865 ∧
    iter k 241456934674 ≠ iter k 2173112412065 :=
  ⟨cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3198
