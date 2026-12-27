set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3186.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3186, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3186 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3186.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3186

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










/-- Cell 0 at j = 3186: u = 0 + 3186*2 = 6372, B = 3670354, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3670354 = 1 ∧ iter 106 33033185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3670354 ↔ P 33033185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 110360. -/
theorem cell0_meet : iter 32 3670354 = iter 32 33033185 := by
  decide +kernel
/-- Cell 1 at j = 3186: u = 1 + 3186*4 = 12745, B = 7341202, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7341202 = 1 ∧ iter 77 66070817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7341202 ↔ P 66070817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 206705. -/
theorem cell1_meet : iter 21 7341202 = iter 21 66070817 := by
  decide +kernel
/-- Cell 2 at j = 3186: u = 7 + 3186*8 = 25495, B = 14685202, arrivals 70/116. -/
theorem cell2_arrivals :
    iter 70 14685202 = 1 ∧ iter 116 132166817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14685202 ↔ P 132166817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14685202 = iter 115 132166817 := by
  decide +kernel
/-- Cell 3 at j = 3186: u = 11 + 3186*16 = 50987, B = 29368594, arrivals 174/117. -/
theorem cell3_arrivals :
    iter 174 29368594 = 1 ∧ iter 117 264317345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29368594 ↔ P 264317345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29368594 ≠ iter k 264317345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3186: u = 19 + 3186*32 = 101971, B = 58735378, arrivals 137/267. -/
theorem cell4_arrivals :
    iter 137 58735378 = 1 ∧ iter 267 528618401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58735378 ↔ P 528618401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 266, value 2. -/
theorem cell4_meet : iter 266 58735378 = iter 266 528618401 := by
  decide +kernel
/-- Cell 5 at j = 3186: u = 3 + 3186*64 = 203907, B = 117450514, arrivals 195/111. -/
theorem cell5_arrivals :
    iter 195 117450514 = 1 ∧ iter 111 1057054625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117450514 ↔ P 1057054625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 117450514 = iter 194 1057054625 := by
  decide +kernel
/-- Cell 6 at j = 3186: u = 99 + 3186*128 = 407907, B = 234954514, arrivals 177/158. -/
theorem cell6_arrivals :
    iter 177 234954514 = 1 ∧ iter 158 2114590625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234954514 ↔ P 2114590625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 234954514 ≠ iter k 2114590625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3186: u = 35 + 3186*256 = 815651, B = 469815058, arrivals 124/113. -/
theorem cell7_arrivals :
    iter 124 469815058 = 1 ∧ iter 113 4228335521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469815058 ↔ P 4228335521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 469815058 ≠ iter k 4228335521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3186: u = 419 + 3186*512 = 1631651, B = 939831058, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 939831058 = 1 ∧ iter 141 8458479521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939831058 ↔ P 8458479521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 158775572. -/
theorem cell8_meet : iter 20 939831058 = iter 20 8458479521 := by
  decide +kernel
/-- Cell 9 at j = 3186: u = 675 + 3186*1024 = 3263139, B = 1879568146, arrivals 199/134. -/
theorem cell9_arrivals :
    iter 199 1879568146 = 1 ∧ iter 134 16916113313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1879568146 ↔ P 16916113313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1879568146 ≠ iter k 16916113313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3186: u = 163 + 3186*2048 = 6525091, B = 3758452498, arrivals 105/124. -/
theorem cell10_arrivals :
    iter 105 3758452498 = 1 ∧ iter 124 33826072481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3758452498 ↔ P 33826072481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3758452498 ≠ iter k 33826072481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3186: u = 1187 + 3186*4096 = 13051043, B = 7517400850, arrivals 201/163. -/
theorem cell11_arrivals :
    iter 201 7517400850 = 1 ∧ iter 163 67656607649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7517400850 ↔ P 67656607649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7517400850 = iter 200 67656607649 := by
  decide +kernel
/-- Cell 12 at j = 3186: u = 7331 + 3186*8192 = 26107043, B = 15037656850, arrivals 107/156. -/
theorem cell12_arrivals :
    iter 107 15037656850 = 1 ∧ iter 156 135338911649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15037656850 ↔ P 135338911649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15037656850 ≠ iter k 135338911649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3186: u = 3235 + 3186*16384 = 52202659, B = 30068731666, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 30068731666 = 1 ∧ iter 130 270618584993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30068731666 ↔ P 270618584993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 530345. -/
theorem cell13_meet : iter 57 30068731666 = iter 57 270618584993 := by
  decide +kernel
/-- Cell 14 at j = 3186: u = 11427 + 3186*32768 = 104410275, B = 60140318482, arrivals 166/109. -/
theorem cell14_arrivals :
    iter 166 60140318482 = 1 ∧ iter 109 541262866337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60140318482 ↔ P 541262866337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60140318482 ≠ iter k 541262866337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3186: u = 27811 + 3186*131072 = 417623203, B = 240550965010, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 240550965010 = 1 ∧ iter 133 2164958685089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240550965010 ↔ P 2164958685089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 42379895. -/
theorem cell16_meet : iter 41 240550965010 = iter 41 2164958685089 := by
  decide +kernel
/-- Cell 17 at j = 3186: u = 224419 + 3186*262144 = 835415203, B = 481199157010, arrivals 150/169. -/
theorem cell17_arrivals :
    iter 150 481199157010 = 1 ∧ iter 169 4330792413089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481199157010 ↔ P 4330792413089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 481199157010 ≠ iter k 4330792413089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3186: u = 93347 + 3186*524288 = 1670474915, B = 962193551122, arrivals 197/208. -/
theorem cell18_arrivals :
    iter 197 962193551122 = 1 ∧ iter 208 8659741960097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962193551122 ↔ P 8659741960097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 962193551122 ≠ iter k 8659741960097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3186: u = 409824419 + 3186*452984832 = 1443619499171, B = 831524831522578, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 831524831522578 = 1 ∧ iter 202 7483723483703201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831524831522578 ↔ P 7483723483703201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 116, value 1746083. -/
theorem cell28_meet : iter 116 831524831522578 = iter 116 7483723483703201 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3186: [3, 6, 7, 9, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29368594 ≠ iter k 264317345 ∧
    iter k 234954514 ≠ iter k 2114590625 ∧
    iter k 469815058 ≠ iter k 4228335521 ∧
    iter k 1879568146 ≠ iter k 16916113313 ∧
    iter k 3758452498 ≠ iter k 33826072481 ∧
    iter k 15037656850 ≠ iter k 135338911649 ∧
    iter k 60140318482 ≠ iter k 541262866337 ∧
    iter k 481199157010 ≠ iter k 4330792413089 ∧
    iter k 962193551122 ≠ iter k 8659741960097 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3186
