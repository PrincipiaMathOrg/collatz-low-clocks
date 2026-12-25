set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1290.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1290, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1290 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1290.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1290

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










/-- Cell 0 at j = 1290: u = 0 + 1290*2 = 2580, B = 1486162, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 1486162 = 1 ∧ iter 108 13375457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1486162 ↔ P 13375457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 56558. -/
theorem cell0_meet : iter 38 1486162 = iter 38 13375457 := by
  decide +kernel
/-- Cell 1 at j = 1290: u = 1 + 1290*4 = 5161, B = 2972818, arrivals 82/185. -/
theorem cell1_arrivals :
    iter 82 2972818 = 1 ∧ iter 185 26755361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2972818 ↔ P 26755361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2972818 ≠ iter k 26755361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1290: u = 7 + 1290*8 = 10327, B = 5948434, arrivals 83/113. -/
theorem cell2_arrivals :
    iter 83 5948434 = 1 ∧ iter 113 53535905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5948434 ↔ P 53535905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5948434 = iter 112 53535905 := by
  decide +kernel
/-- Cell 3 at j = 1290: u = 11 + 1290*16 = 20651, B = 11895058, arrivals 141/114. -/
theorem cell3_arrivals :
    iter 141 11895058 = 1 ∧ iter 114 107055521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11895058 ↔ P 107055521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11895058 ≠ iter k 107055521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1290: u = 19 + 1290*32 = 41299, B = 23788306, arrivals 142/115. -/
theorem cell4_arrivals :
    iter 142 23788306 = 1 ∧ iter 115 214094753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23788306 ↔ P 214094753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23788306 ≠ iter k 214094753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1290: u = 3 + 1290*64 = 82563, B = 47556370, arrivals 189/189. -/
theorem cell5_arrivals :
    iter 189 47556370 = 1 ∧ iter 189 428007329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47556370 ↔ P 428007329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 1271036. -/
theorem cell5_meet : iter 29 47556370 = iter 29 428007329 := by
  decide +kernel
/-- Cell 6 at j = 1290: u = 99 + 1290*128 = 165219, B = 95166226, arrivals 182/144. -/
theorem cell6_arrivals :
    iter 182 95166226 = 1 ∧ iter 144 856496033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95166226 ↔ P 856496033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 95166226 = iter 181 856496033 := by
  decide +kernel
/-- Cell 7 at j = 1290: u = 35 + 1290*256 = 330275, B = 190238482, arrivals 134/88. -/
theorem cell7_arrivals :
    iter 134 190238482 = 1 ∧ iter 88 1712146337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190238482 ↔ P 1712146337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 133, value 2. -/
theorem cell7_meet : iter 133 190238482 = iter 133 1712146337 := by
  decide +kernel
/-- Cell 8 at j = 1290: u = 419 + 1290*512 = 660899, B = 380677906, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 380677906 = 1 ∧ iter 135 3426101153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380677906 ↔ P 3426101153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 79, value 206732. -/
theorem cell8_meet : iter 79 380677906 = iter 79 3426101153 := by
  decide +kernel
/-- Cell 9 at j = 1290: u = 675 + 1290*1024 = 1321635, B = 761261842, arrivals 147/120. -/
theorem cell9_arrivals :
    iter 147 761261842 = 1 ∧ iter 120 6851356577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761261842 ↔ P 6851356577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 761261842 ≠ iter k 6851356577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1290: u = 163 + 1290*2048 = 2642083, B = 1521839890, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 1521839890 = 1 ∧ iter 105 13696559009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1521839890 ↔ P 13696559009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 77480. -/
theorem cell10_meet : iter 84 1521839890 = iter 84 13696559009 := by
  decide +kernel
/-- Cell 11 at j = 1290: u = 1187 + 1290*4096 = 5285027, B = 3044175634, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 3044175634 = 1 ∧ iter 195 27397580705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3044175634 ↔ P 27397580705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 1145441. -/
theorem cell11_meet : iter 51 3044175634 = iter 51 27397580705 := by
  decide +kernel
/-- Cell 12 at j = 1290: u = 7331 + 1290*8192 = 10575011, B = 6091206418, arrivals 150/142. -/
theorem cell12_arrivals :
    iter 150 6091206418 = 1 ∧ iter 142 54820857761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6091206418 ↔ P 54820857761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 6091206418 = iter 149 54820857761 := by
  decide +kernel
/-- Cell 13 at j = 1290: u = 3235 + 1290*16384 = 21138595, B = 12175830802, arrivals 151/197. -/
theorem cell13_arrivals :
    iter 151 12175830802 = 1 ∧ iter 197 109582477217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12175830802 ↔ P 109582477217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 12175830802 = iter 196 109582477217 := by
  decide +kernel
/-- Cell 14 at j = 1290: u = 11427 + 1290*32768 = 42282147, B = 24354516754, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 24354516754 = 1 ∧ iter 198 219190650785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24354516754 ↔ P 219190650785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 121, value 389. -/
theorem cell14_meet : iter 121 24354516754 = iter 121 219190650785 := by
  decide +kernel
/-- Cell 16 at j = 1290: u = 27811 + 1290*131072 = 169110691, B = 97407758098, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 97407758098 = 1 ∧ iter 143 876669822881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97407758098 ↔ P 876669822881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 10859789. -/
theorem cell16_meet : iter 48 97407758098 = iter 48 876669822881 := by
  decide +kernel
/-- Cell 17 at j = 1290: u = 224419 + 1290*262144 = 338390179, B = 194912743186, arrivals 147/239. -/
theorem cell17_arrivals :
    iter 147 194912743186 = 1 ∧ iter 239 1754214688673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194912743186 ↔ P 1754214688673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 194912743186 = iter 238 1754214688673 := by
  decide +kernel
/-- Cell 18 at j = 1290: u = 93347 + 1290*524288 = 676424867, B = 389620723474, arrivals 137/259. -/
theorem cell18_arrivals :
    iter 137 389620723474 = 1 ∧ iter 259 3506586511265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389620723474 ↔ P 3506586511265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 389620723474 = iter 258 3506586511265 := by
  decide +kernel
/-- Cell 28 at j = 1290: u = 409824419 + 1290*452984832 = 584760257699, B = 336821908434706, arrivals 375/375. -/
theorem cell28_arrivals :
    iter 375 336821908434706 = 1 ∧ iter 375 3031397175912353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336821908434706 ↔ P 3031397175912353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 26733493523. -/
theorem cell28_meet : iter 58 336821908434706 = iter 58 3031397175912353 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1290: [1, 3, 4, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2972818 ≠ iter k 26755361 ∧
    iter k 11895058 ≠ iter k 107055521 ∧
    iter k 23788306 ≠ iter k 214094753 ∧
    iter k 761261842 ≠ iter k 6851356577 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ1290
