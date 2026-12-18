set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 387.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 387, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 387 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 387.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ387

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










/-- Cell 0 at j = 387: u = 0 + 387*2 = 774, B = 445906, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 445906 = 1 ∧ iter 79 4013153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445906 ↔ P 4013153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 11468. -/
theorem cell0_meet : iter 56 445906 = iter 56 4013153 := by
  decide +kernel
/-- Cell 1 at j = 387: u = 1 + 387*4 = 1549, B = 892306, arrivals 66/131. -/
theorem cell1_arrivals :
    iter 66 892306 = 1 ∧ iter 131 8030753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892306 ↔ P 8030753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 892306 ≠ iter k 8030753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 387: u = 7 + 387*8 = 3103, B = 1787410, arrivals 151/86. -/
theorem cell2_arrivals :
    iter 151 1787410 = 1 ∧ iter 86 16086689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1787410 ↔ P 16086689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1787410 ≠ iter k 16086689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 387: u = 11 + 387*16 = 6203, B = 3573010, arrivals 106/114. -/
theorem cell3_arrivals :
    iter 106 3573010 = 1 ∧ iter 114 32157089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3573010 ↔ P 32157089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 3573010 = iter 113 32157089 := by
  decide +kernel
/-- Cell 4 at j = 387: u = 19 + 387*32 = 12403, B = 7144210, arrivals 107/172. -/
theorem cell4_arrivals :
    iter 107 7144210 = 1 ∧ iter 172 64297889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7144210 ↔ P 64297889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7144210 ≠ iter k 64297889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 387: u = 3 + 387*64 = 24771, B = 14268178, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 14268178 = 1 ∧ iter 108 128413601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14268178 ↔ P 128413601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 65306. -/
theorem cell5_meet : iter 68 14268178 = iter 68 128413601 := by
  decide +kernel
/-- Cell 6 at j = 387: u = 99 + 387*128 = 49635, B = 28589842, arrivals 117/101. -/
theorem cell6_arrivals :
    iter 117 28589842 = 1 ∧ iter 101 257308577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28589842 ↔ P 257308577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 28589842 = iter 116 257308577 := by
  decide +kernel
/-- Cell 7 at j = 387: u = 35 + 387*256 = 99107, B = 57085714, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 57085714 = 1 ∧ iter 194 513771425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57085714 ↔ P 513771425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 108, value 830. -/
theorem cell7_meet : iter 108 57085714 = iter 108 513771425 := by
  decide +kernel
/-- Cell 8 at j = 387: u = 419 + 387*512 = 198563, B = 114372370, arrivals 73/176. -/
theorem cell8_arrivals :
    iter 73 114372370 = 1 ∧ iter 176 1029351329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114372370 ↔ P 1029351329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 114372370 ≠ iter k 1029351329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 387: u = 675 + 387*1024 = 396963, B = 228650770, arrivals 58/177. -/
theorem cell9_arrivals :
    iter 58 228650770 = 1 ∧ iter 177 2057856929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228650770 ↔ P 2057856929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 228650770 ≠ iter k 2057856929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 387: u = 163 + 387*2048 = 792739, B = 456617746, arrivals 121/159. -/
theorem cell10_arrivals :
    iter 121 456617746 = 1 ∧ iter 159 4109559713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456617746 ↔ P 4109559713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 456617746 = iter 158 4109559713 := by
  decide +kernel
/-- Cell 11 at j = 387: u = 1187 + 387*4096 = 1586339, B = 913731346, arrivals 122/160. -/
theorem cell11_arrivals :
    iter 122 913731346 = 1 ∧ iter 160 8223582113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913731346 ↔ P 8223582113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 913731346 = iter 159 8223582113 := by
  decide +kernel
/-- Cell 12 at j = 387: u = 7331 + 387*8192 = 3177635, B = 1830317842, arrivals 188/161. -/
theorem cell12_arrivals :
    iter 188 1830317842 = 1 ∧ iter 161 16472860577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1830317842 ↔ P 16472860577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1830317842 ≠ iter k 16472860577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 387: u = 3235 + 387*16384 = 6343843, B = 3654053650, arrivals 284/284. -/
theorem cell13_arrivals :
    iter 284 3654053650 = 1 ∧ iter 284 32886482849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3654053650 ↔ P 32886482849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 8362055. -/
theorem cell13_meet : iter 69 3654053650 = iter 69 32886482849 := by
  decide +kernel
/-- Cell 14 at j = 387: u = 11427 + 387*32768 = 12692643, B = 7310962450, arrivals 117/136. -/
theorem cell14_arrivals :
    iter 117 7310962450 = 1 ∧ iter 136 65798662049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7310962450 ↔ P 65798662049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7310962450 ≠ iter k 65798662049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 387: u = 27811 + 387*131072 = 50752675, B = 29233540882, arrivals 203/146. -/
theorem cell16_arrivals :
    iter 203 29233540882 = 1 ∧ iter 146 263101867937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29233540882 ↔ P 263101867937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 29233540882 ≠ iter k 263101867937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 387: u = 224419 + 387*262144 = 101674147, B = 58564308754, arrivals 185/166. -/
theorem cell17_arrivals :
    iter 185 58564308754 = 1 ∧ iter 166 527078778785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58564308754 ↔ P 527078778785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 58564308754 ≠ iter k 527078778785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 387: u = 93347 + 387*524288 = 202992803, B = 116923854610, arrivals 129/251. -/
theorem cell18_arrivals :
    iter 129 116923854610 = 1 ∧ iter 251 1052314691489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116923854610 ↔ P 1052314691489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 116923854610 = iter 250 1052314691489 := by
  decide +kernel
/-- Cell 28 at j = 387: u = 409824419 + 387*452984832 = 175714954403, B = 101211813736210, arrivals 275/237. -/
theorem cell28_arrivals :
    iter 275 101211813736210 = 1 ∧ iter 237 910906323625889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101211813736210 ↔ P 910906323625889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 101211813736210 = iter 274 910906323625889 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 387: [1, 2, 4, 8, 9, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 892306 ≠ iter k 8030753 ∧
    iter k 1787410 ≠ iter k 16086689 ∧
    iter k 7144210 ≠ iter k 64297889 ∧
    iter k 114372370 ≠ iter k 1029351329 ∧
    iter k 228650770 ≠ iter k 2057856929 ∧
    iter k 1830317842 ≠ iter k 16472860577 ∧
    iter k 7310962450 ≠ iter k 65798662049 ∧
    iter k 29233540882 ≠ iter k 263101867937 ∧
    iter k 58564308754 ≠ iter k 527078778785 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ387
