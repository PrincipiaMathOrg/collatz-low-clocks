set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1762.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1762, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1762 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1762.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1762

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










/-- Cell 0 at j = 1762: u = 0 + 1762*2 = 3524, B = 2029906, arrivals 91/186. -/
theorem cell0_arrivals :
    iter 91 2029906 = 1 ∧ iter 186 18269153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2029906 ↔ P 18269153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2029906 ≠ iter k 18269153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1762: u = 1 + 1762*4 = 7049, B = 4060306, arrivals 49/149. -/
theorem cell1_arrivals :
    iter 49 4060306 = 1 ∧ iter 149 36542753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4060306 ↔ P 36542753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 4060306 = iter 148 36542753 := by
  decide +kernel
/-- Cell 2 at j = 1762: u = 7 + 1762*8 = 14103, B = 8123410, arrivals 93/169. -/
theorem cell2_arrivals :
    iter 93 8123410 = 1 ∧ iter 169 73110689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8123410 ↔ P 73110689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 8123410 = iter 168 73110689 := by
  decide +kernel
/-- Cell 3 at j = 1762: u = 11 + 1762*16 = 28203, B = 16245010, arrivals 151/116. -/
theorem cell3_arrivals :
    iter 151 16245010 = 1 ∧ iter 116 146205089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16245010 ↔ P 146205089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16245010 ≠ iter k 146205089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1762: u = 19 + 1762*32 = 56403, B = 32488210, arrivals 79/117. -/
theorem cell4_arrivals :
    iter 79 32488210 = 1 ∧ iter 117 292393889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32488210 ↔ P 292393889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 32488210 = iter 116 292393889 := by
  decide +kernel
/-- Cell 5 at j = 1762: u = 3 + 1762*64 = 112771, B = 64956178, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 64956178 = 1 ∧ iter 134 584605601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64956178 ↔ P 584605601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 6256946. -/
theorem cell5_meet : iter 43 64956178 = iter 43 584605601 := by
  decide +kernel
/-- Cell 6 at j = 1762: u = 99 + 1762*128 = 225635, B = 129965842, arrivals 173/81. -/
theorem cell6_arrivals :
    iter 173 129965842 = 1 ∧ iter 81 1169692577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129965842 ↔ P 1169692577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 129965842 = iter 172 1169692577 := by
  decide +kernel
/-- Cell 7 at j = 1762: u = 35 + 1762*256 = 451107, B = 259837714, arrivals 182/117. -/
theorem cell7_arrivals :
    iter 182 259837714 = 1 ∧ iter 117 2338539425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259837714 ↔ P 2338539425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 259837714 ≠ iter k 2338539425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1762: u = 419 + 1762*512 = 902563, B = 519876370, arrivals 175/67. -/
theorem cell8_arrivals :
    iter 175 519876370 = 1 ∧ iter 67 4678887329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519876370 ↔ P 4678887329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 519876370 = iter 174 4678887329 := by
  decide +kernel
/-- Cell 9 at j = 1762: u = 675 + 1762*1024 = 1804963, B = 1039658770, arrivals 138/119. -/
theorem cell9_arrivals :
    iter 138 1039658770 = 1 ∧ iter 119 9356928929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039658770 ↔ P 9356928929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1039658770 ≠ iter k 9356928929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1762: u = 163 + 1762*2048 = 3608739, B = 2078633746, arrivals 101/120. -/
theorem cell10_arrivals :
    iter 101 2078633746 = 1 ∧ iter 120 18707703713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2078633746 ↔ P 18707703713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2078633746 ≠ iter k 18707703713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1762: u = 1187 + 1762*4096 = 7218339, B = 4157763346, arrivals 262/243. -/
theorem cell11_arrivals :
    iter 262 4157763346 = 1 ∧ iter 243 37419870113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4157763346 ↔ P 37419870113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4157763346 ≠ iter k 37419870113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1762: u = 7331 + 1762*8192 = 14441635, B = 8318381842, arrivals 179/206. -/
theorem cell12_arrivals :
    iter 179 8318381842 = 1 ∧ iter 206 74865436577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8318381842 ↔ P 74865436577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8318381842 ≠ iter k 74865436577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1762: u = 3235 + 1762*16384 = 28871843, B = 16630181650, arrivals 123/142. -/
theorem cell13_arrivals :
    iter 123 16630181650 = 1 ∧ iter 142 149671634849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16630181650 ↔ P 149671634849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16630181650 ≠ iter k 149671634849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1762: u = 11427 + 1762*32768 = 57748643, B = 33263218450, arrivals 97/311. -/
theorem cell14_arrivals :
    iter 97 33263218450 = 1 ∧ iter 311 299368966049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33263218450 ↔ P 299368966049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 310, value 2. -/
theorem cell14_meet : iter 310 33263218450 = iter 310 299368966049 := by
  decide +kernel
/-- Cell 16 at j = 1762: u = 27811 + 1762*131072 = 230976675, B = 133042564882, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 133042564882 = 1 ∧ iter 126 1197383083937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133042564882 ↔ P 1197383083937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 296318189. -/
theorem cell16_meet : iter 31 133042564882 = iter 31 1197383083937 := by
  decide +kernel
/-- Cell 17 at j = 1762: u = 224419 + 1762*262144 = 462122147, B = 266182356754, arrivals 184/184. -/
theorem cell17_arrivals :
    iter 184 266182356754 = 1 ∧ iter 184 2395641210785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266182356754 ↔ P 2395641210785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 102, value 3052586. -/
theorem cell17_meet : iter 102 266182356754 = iter 102 2395641210785 := by
  decide +kernel
/-- Cell 18 at j = 1762: u = 93347 + 1762*524288 = 923888803, B = 532159950610, arrivals 166/245. -/
theorem cell18_arrivals :
    iter 166 532159950610 = 1 ∧ iter 245 4789439555489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532159950610 ↔ P 4789439555489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 532159950610 ≠ iter k 4789439555489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1762: u = 409824419 + 1762*452984832 = 798569098403, B = 459975800680210, arrivals 217/266. -/
theorem cell28_arrivals :
    iter 217 459975800680210 = 1 ∧ iter 266 4139782206121889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459975800680210 ↔ P 4139782206121889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 459975800680210 ≠ iter k 4139782206121889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1762: [0, 3, 7, 9, 10, 11, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2029906 ≠ iter k 18269153 ∧
    iter k 16245010 ≠ iter k 146205089 ∧
    iter k 259837714 ≠ iter k 2338539425 ∧
    iter k 1039658770 ≠ iter k 9356928929 ∧
    iter k 2078633746 ≠ iter k 18707703713 ∧
    iter k 4157763346 ≠ iter k 37419870113 ∧
    iter k 8318381842 ≠ iter k 74865436577 ∧
    iter k 16630181650 ≠ iter k 149671634849 ∧
    iter k 532159950610 ≠ iter k 4789439555489 ∧
    iter k 459975800680210 ≠ iter k 4139782206121889 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1762
