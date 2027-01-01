set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4094.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4094, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4094 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4094.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4094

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










/-- Cell 0 at j = 4094: u = 0 + 4094*2 = 8188, B = 4716370, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 4716370 = 1 ∧ iter 108 42447329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4716370 ↔ P 42447329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 212717. -/
theorem cell0_meet : iter 33 4716370 = iter 33 42447329 := by
  decide +kernel
/-- Cell 1 at j = 4094: u = 1 + 4094*4 = 16377, B = 9433234, arrivals 90/55. -/
theorem cell1_arrivals :
    iter 90 9433234 = 1 ∧ iter 55 84899105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9433234 ↔ P 84899105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9433234 ≠ iter k 84899105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4094: u = 7 + 4094*8 = 32759, B = 18869266, arrivals 129/232. -/
theorem cell2_arrivals :
    iter 129 18869266 = 1 ∧ iter 232 169823393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18869266 ↔ P 169823393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18869266 ≠ iter k 169823393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4094: u = 11 + 4094*16 = 65515, B = 37736722, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 37736722 = 1 ∧ iter 176 339630497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37736722 ↔ P 339630497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 1022348. -/
theorem cell3_meet : iter 48 37736722 = iter 48 339630497 := by
  decide +kernel
/-- Cell 4 at j = 4094: u = 19 + 4094*32 = 131027, B = 75471634, arrivals 177/120. -/
theorem cell4_arrivals :
    iter 177 75471634 = 1 ∧ iter 120 679244705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75471634 ↔ P 679244705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75471634 ≠ iter k 679244705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4094: u = 3 + 4094*64 = 262019, B = 150923026, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 150923026 = 1 ∧ iter 94 1358307233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150923026 ↔ P 1358307233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 151436. -/
theorem cell5_meet : iter 48 150923026 = iter 48 1358307233 := by
  decide +kernel
/-- Cell 6 at j = 4094: u = 99 + 4094*128 = 524131, B = 301899538, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 301899538 = 1 ∧ iter 160 2717095841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301899538 ↔ P 2717095841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 2872163. -/
theorem cell6_meet : iter 40 301899538 = iter 40 2717095841 := by
  decide +kernel
/-- Cell 7 at j = 4094: u = 35 + 4094*256 = 1048099, B = 603705106, arrivals 123/153. -/
theorem cell7_arrivals :
    iter 123 603705106 = 1 ∧ iter 153 5433345953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603705106 ↔ P 5433345953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 603705106 = iter 152 5433345953 := by
  decide +kernel
/-- Cell 8 at j = 4094: u = 419 + 4094*512 = 2096547, B = 1207611154, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1207611154 = 1 ∧ iter 124 10868500385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207611154 ↔ P 10868500385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 136009658. -/
theorem cell8_meet : iter 19 1207611154 = iter 19 10868500385 := by
  decide +kernel
/-- Cell 9 at j = 4094: u = 675 + 4094*1024 = 4192931, B = 2415128338, arrivals 163/144. -/
theorem cell9_arrivals :
    iter 163 2415128338 = 1 ∧ iter 144 21736155041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415128338 ↔ P 21736155041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2415128338 ≠ iter k 21736155041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4094: u = 163 + 4094*2048 = 8384675, B = 4829572882, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 4829572882 = 1 ∧ iter 164 43466155937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4829572882 ↔ P 43466155937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 874253. -/
theorem cell10_meet : iter 79 4829572882 = iter 79 43466155937 := by
  decide +kernel
/-- Cell 11 at j = 4094: u = 1187 + 4094*4096 = 16770211, B = 9659641618, arrivals 184/127. -/
theorem cell11_arrivals :
    iter 184 9659641618 = 1 ∧ iter 127 86936774561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9659641618 ↔ P 86936774561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9659641618 ≠ iter k 86936774561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4094: u = 7331 + 4094*8192 = 33545379, B = 19322138386, arrivals 120/158. -/
theorem cell12_arrivals :
    iter 120 19322138386 = 1 ∧ iter 158 173899245473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19322138386 ↔ P 173899245473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 19322138386 = iter 157 173899245473 := by
  decide +kernel
/-- Cell 13 at j = 4094: u = 3235 + 4094*16384 = 67079331, B = 38637694738, arrivals 186/205. -/
theorem cell13_arrivals :
    iter 186 38637694738 = 1 ∧ iter 205 347739252641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38637694738 ↔ P 347739252641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38637694738 ≠ iter k 347739252641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4094: u = 11427 + 4094*32768 = 134163619, B = 77278244626, arrivals 149/206. -/
theorem cell14_arrivals :
    iter 149 77278244626 = 1 ∧ iter 206 695504201633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77278244626 ↔ P 695504201633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77278244626 ≠ iter k 695504201633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4094: u = 27811 + 4094*131072 = 536636579, B = 309102669586, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 309102669586 = 1 ∧ iter 189 2781924026273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309102669586 ↔ P 2781924026273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 20216. -/
theorem cell16_meet : iter 73 309102669586 = iter 73 2781924026273 := by
  decide +kernel
/-- Cell 17 at j = 4094: u = 224419 + 4094*262144 = 1073441955, B = 618302566162, arrivals 133/312. -/
theorem cell17_arrivals :
    iter 133 618302566162 = 1 ∧ iter 312 5564723095457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618302566162 ↔ P 5564723095457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 618302566162 ≠ iter k 5564723095457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4094: u = 93347 + 4094*524288 = 2146528419, B = 1236400369426, arrivals 172/134. -/
theorem cell18_arrivals :
    iter 172 1236400369426 = 1 ∧ iter 134 11127603324833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236400369426 ↔ P 11127603324833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1236400369426 = iter 171 11127603324833 := by
  decide +kernel
/-- Cell 28 at j = 4094: u = 409824419 + 4094*452984832 = 1854929726627, B = 1068439522537234, arrivals 318/177. -/
theorem cell28_arrivals :
    iter 318 1068439522537234 = 1 ∧ iter 177 9615955702835105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068439522537234 ↔ P 9615955702835105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1068439522537234 ≠ iter k 9615955702835105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4094: [1, 2, 4, 9, 11, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9433234 ≠ iter k 84899105 ∧
    iter k 18869266 ≠ iter k 169823393 ∧
    iter k 75471634 ≠ iter k 679244705 ∧
    iter k 2415128338 ≠ iter k 21736155041 ∧
    iter k 9659641618 ≠ iter k 86936774561 ∧
    iter k 38637694738 ≠ iter k 347739252641 ∧
    iter k 77278244626 ≠ iter k 695504201633 ∧
    iter k 618302566162 ≠ iter k 5564723095457 ∧
    iter k 1068439522537234 ≠ iter k 9615955702835105 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4094
