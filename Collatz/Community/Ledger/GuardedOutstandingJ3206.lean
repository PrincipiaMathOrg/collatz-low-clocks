set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3206.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3206, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3206 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3206.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3206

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










/-- Cell 0 at j = 3206: u = 0 + 3206*2 = 6412, B = 3693394, arrivals 60/152. -/
theorem cell0_arrivals :
    iter 60 3693394 = 1 ∧ iter 152 33240545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3693394 ↔ P 33240545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3693394 = iter 151 33240545 := by
  decide +kernel
/-- Cell 1 at j = 3206: u = 1 + 3206*4 = 12825, B = 7387282, arrivals 153/61. -/
theorem cell1_arrivals :
    iter 153 7387282 = 1 ∧ iter 61 66485537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7387282 ↔ P 66485537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7387282 = iter 152 66485537 := by
  decide +kernel
/-- Cell 2 at j = 3206: u = 7 + 3206*8 = 25655, B = 14777362, arrivals 127/200. -/
theorem cell2_arrivals :
    iter 127 14777362 = 1 ∧ iter 200 132996257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14777362 ↔ P 132996257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14777362 ≠ iter k 132996257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3206: u = 11 + 3206*16 = 51307, B = 29552914, arrivals 109/144. -/
theorem cell3_arrivals :
    iter 109 29552914 = 1 ∧ iter 144 265976225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29552914 ↔ P 265976225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29552914 ≠ iter k 265976225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3206: u = 19 + 3206*32 = 102611, B = 59104018, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 59104018 = 1 ∧ iter 156 531936161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59104018 ↔ P 531936161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 50039. -/
theorem cell4_meet : iter 53 59104018 = iter 53 531936161 := by
  decide +kernel
/-- Cell 5 at j = 3206: u = 3 + 3206*64 = 205187, B = 118187794, arrivals 157/130. -/
theorem cell5_arrivals :
    iter 157 118187794 = 1 ∧ iter 130 1063690145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118187794 ↔ P 1063690145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118187794 ≠ iter k 1063690145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3206: u = 99 + 3206*128 = 410467, B = 236429074, arrivals 115/199. -/
theorem cell6_arrivals :
    iter 115 236429074 = 1 ∧ iter 199 2127861665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236429074 ↔ P 2127861665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 198, value 2. -/
theorem cell6_meet : iter 198 236429074 = iter 198 2127861665 := by
  decide +kernel
/-- Cell 7 at j = 3206: u = 35 + 3206*256 = 820771, B = 472764178, arrivals 132/159. -/
theorem cell7_arrivals :
    iter 132 472764178 = 1 ∧ iter 159 4254877601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472764178 ↔ P 4254877601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 472764178 ≠ iter k 4254877601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3206: u = 419 + 3206*512 = 1641891, B = 945729298, arrivals 206/206. -/
theorem cell8_arrivals :
    iter 206 945729298 = 1 ∧ iter 206 8511563681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945729298 ↔ P 8511563681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 75829304. -/
theorem cell8_meet : iter 29 945729298 = iter 29 8511563681 := by
  decide +kernel
/-- Cell 9 at j = 3206: u = 675 + 3206*1024 = 3283619, B = 1891364626, arrivals 134/169. -/
theorem cell9_arrivals :
    iter 134 1891364626 = 1 ∧ iter 169 17022281633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1891364626 ↔ P 17022281633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1891364626 ≠ iter k 17022281633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3206: u = 163 + 3206*2048 = 6566051, B = 3782045458, arrivals 135/135. -/
theorem cell10_arrivals :
    iter 135 3782045458 = 1 ∧ iter 135 34038409121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3782045458 ↔ P 34038409121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 20. -/
theorem cell10_meet : iter 129 3782045458 = iter 129 34038409121 := by
  decide +kernel
/-- Cell 11 at j = 3206: u = 1187 + 3206*4096 = 13132963, B = 7564586770, arrivals 120/125. -/
theorem cell11_arrivals :
    iter 120 7564586770 = 1 ∧ iter 125 68081280929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7564586770 ↔ P 68081280929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7564586770 ≠ iter k 68081280929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3206: u = 7331 + 3206*8192 = 26270883, B = 15132028690, arrivals 137/210. -/
theorem cell12_arrivals :
    iter 137 15132028690 = 1 ∧ iter 210 136188258209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15132028690 ↔ P 136188258209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15132028690 ≠ iter k 136188258209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3206: u = 3235 + 3206*16384 = 52530339, B = 30257475346, arrivals 138/122. -/
theorem cell13_arrivals :
    iter 138 30257475346 = 1 ∧ iter 122 272317278113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30257475346 ↔ P 272317278113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 2. -/
theorem cell13_meet : iter 137 30257475346 = iter 137 272317278113 := by
  decide +kernel
/-- Cell 14 at j = 3206: u = 11427 + 3206*32768 = 105065635, B = 60517805842, arrivals 166/239. -/
theorem cell14_arrivals :
    iter 166 60517805842 = 1 ∧ iter 239 544660252577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60517805842 ↔ P 544660252577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60517805842 ≠ iter k 544660252577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3206: u = 27811 + 3206*131072 = 420244643, B = 242060914450, arrivals 233/195. -/
theorem cell16_arrivals :
    iter 233 242060914450 = 1 ∧ iter 195 2178548230049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242060914450 ↔ P 2178548230049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 242060914450 = iter 232 2178548230049 := by
  decide +kernel
/-- Cell 17 at j = 3206: u = 224419 + 3206*262144 = 840658083, B = 484219055890, arrivals 169/196. -/
theorem cell17_arrivals :
    iter 169 484219055890 = 1 ∧ iter 196 4357971503009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484219055890 ↔ P 4357971503009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 484219055890 ≠ iter k 4357971503009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3206: u = 93347 + 3206*524288 = 1680960675, B = 968233348882, arrivals 197/132. -/
theorem cell18_arrivals :
    iter 197 968233348882 = 1 ∧ iter 132 8714100139937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968233348882 ↔ P 8714100139937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 968233348882 ≠ iter k 8714100139937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3206: u = 409824419 + 3206*452984832 = 1452679195811, B = 836743216787218, arrivals 305/240. -/
theorem cell28_arrivals :
    iter 305 836743216787218 = 1 ∧ iter 240 7530688951084961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836743216787218 ↔ P 7530688951084961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 836743216787218 ≠ iter k 7530688951084961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3206: [2, 3, 5, 7, 9, 11, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14777362 ≠ iter k 132996257 ∧
    iter k 29552914 ≠ iter k 265976225 ∧
    iter k 118187794 ≠ iter k 1063690145 ∧
    iter k 472764178 ≠ iter k 4254877601 ∧
    iter k 1891364626 ≠ iter k 17022281633 ∧
    iter k 7564586770 ≠ iter k 68081280929 ∧
    iter k 15132028690 ≠ iter k 136188258209 ∧
    iter k 60517805842 ≠ iter k 544660252577 ∧
    iter k 484219055890 ≠ iter k 4357971503009 ∧
    iter k 968233348882 ≠ iter k 8714100139937 ∧
    iter k 836743216787218 ≠ iter k 7530688951084961 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3206
