set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1775.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1775, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1775 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1775.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1775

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










/-- Cell 0 at j = 1775: u = 0 + 1775*2 = 3550, B = 2044882, arrivals 72/102. -/
theorem cell0_arrivals :
    iter 72 2044882 = 1 ∧ iter 102 18403937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2044882 ↔ P 18403937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 2044882 = iter 101 18403937 := by
  decide +kernel
/-- Cell 1 at j = 1775: u = 1 + 1775*4 = 7101, B = 4090258, arrivals 149/122. -/
theorem cell1_arrivals :
    iter 149 4090258 = 1 ∧ iter 122 36812321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4090258 ↔ P 36812321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4090258 ≠ iter k 36812321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1775: u = 7 + 1775*8 = 14207, B = 8183314, arrivals 104/150. -/
theorem cell2_arrivals :
    iter 104 8183314 = 1 ∧ iter 150 73649825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8183314 ↔ P 73649825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8183314 = iter 149 73649825 := by
  decide +kernel
/-- Cell 3 at j = 1775: u = 11 + 1775*16 = 28411, B = 16364818, arrivals 78/132. -/
theorem cell3_arrivals :
    iter 78 16364818 = 1 ∧ iter 132 147283361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16364818 ↔ P 147283361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 16364818 = iter 131 147283361 := by
  decide +kernel
/-- Cell 4 at j = 1775: u = 19 + 1775*32 = 56819, B = 32727826, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 32727826 = 1 ∧ iter 144 294550433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32727826 ↔ P 294550433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 221663. -/
theorem cell4_meet : iter 50 32727826 = iter 50 294550433 := by
  decide +kernel
/-- Cell 5 at j = 1775: u = 3 + 1775*64 = 113603, B = 65435410, arrivals 107/115. -/
theorem cell5_arrivals :
    iter 107 65435410 = 1 ∧ iter 115 588918689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65435410 ↔ P 588918689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 114, value 2. -/
theorem cell5_meet : iter 114 65435410 = iter 114 588918689 := by
  decide +kernel
/-- Cell 6 at j = 1775: u = 99 + 1775*128 = 227299, B = 130924306, arrivals 81/81. -/
theorem cell6_arrivals :
    iter 81 130924306 = 1 ∧ iter 81 1178318753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130924306 ↔ P 1178318753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 92. -/
theorem cell6_meet : iter 68 130924306 = iter 68 1178318753 := by
  decide +kernel
/-- Cell 7 at j = 1775: u = 35 + 1775*256 = 454435, B = 261754642, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 261754642 = 1 ∧ iter 71 2355791777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261754642 ↔ P 2355791777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 58961297. -/
theorem cell7_meet : iter 18 261754642 = iter 18 2355791777 := by
  decide +kernel
/-- Cell 8 at j = 1775: u = 419 + 1775*512 = 909219, B = 523710226, arrivals 110/164. -/
theorem cell8_arrivals :
    iter 110 523710226 = 1 ∧ iter 164 4713392033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523710226 ↔ P 4713392033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 163, value 2. -/
theorem cell8_meet : iter 163 523710226 = iter 163 4713392033 := by
  decide +kernel
/-- Cell 9 at j = 1775: u = 675 + 1775*1024 = 1818275, B = 1047326482, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1047326482 = 1 ∧ iter 111 9425938337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047326482 ↔ P 9425938337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 6733226. -/
theorem cell9_meet : iter 58 1047326482 = iter 58 9425938337 := by
  decide +kernel
/-- Cell 10 at j = 1775: u = 163 + 1775*2048 = 3635363, B = 2093969170, arrivals 112/112. -/
theorem cell10_arrivals :
    iter 112 2093969170 = 1 ∧ iter 112 18845722529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2093969170 ↔ P 18845722529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 3332. -/
theorem cell10_meet : iter 89 2093969170 = iter 89 18845722529 := by
  decide +kernel
/-- Cell 11 at j = 1775: u = 1187 + 1775*4096 = 7271587, B = 4188434194, arrivals 132/151. -/
theorem cell11_arrivals :
    iter 132 4188434194 = 1 ∧ iter 151 37695907745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4188434194 ↔ P 37695907745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4188434194 ≠ iter k 37695907745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1775: u = 7331 + 1775*8192 = 14548131, B = 8379723538, arrivals 160/263. -/
theorem cell12_arrivals :
    iter 160 8379723538 = 1 ∧ iter 263 75417511841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8379723538 ↔ P 75417511841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8379723538 ≠ iter k 75417511841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1775: u = 3235 + 1775*16384 = 29084835, B = 16752865042, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 16752865042 = 1 ∧ iter 153 150775785377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16752865042 ↔ P 150775785377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 33734. -/
theorem cell13_meet : iter 95 16752865042 = iter 95 150775785377 := by
  decide +kernel
/-- Cell 14 at j = 1775: u = 11427 + 1775*32768 = 58174627, B = 33508585234, arrivals 116/138. -/
theorem cell14_arrivals :
    iter 116 33508585234 = 1 ∧ iter 138 301577267105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33508585234 ↔ P 301577267105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 2. -/
theorem cell14_meet : iter 137 33508585234 = iter 137 301577267105 := by
  decide +kernel
/-- Cell 16 at j = 1775: u = 27811 + 1775*131072 = 232680611, B = 134024032018, arrivals 107/248. -/
theorem cell16_arrivals :
    iter 107 134024032018 = 1 ∧ iter 248 1206216288161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134024032018 ↔ P 1206216288161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 134024032018 ≠ iter k 1206216288161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1775: u = 224419 + 1775*262144 = 465530019, B = 268145291026, arrivals 127/222. -/
theorem cell17_arrivals :
    iter 127 268145291026 = 1 ∧ iter 222 2413307619233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268145291026 ↔ P 2413307619233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 268145291026 ≠ iter k 2413307619233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1775: u = 93347 + 1775*524288 = 930704547, B = 536085819154, arrivals 223/142. -/
theorem cell18_arrivals :
    iter 223 536085819154 = 1 ∧ iter 142 4824772372385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536085819154 ↔ P 4824772372385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 536085819154 ≠ iter k 4824772372385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1775: u = 409824419 + 1775*452984832 = 804457901219, B = 463367751102226, arrivals 320/125. -/
theorem cell28_arrivals :
    iter 320 463367751102226 = 1 ∧ iter 125 4170309759920033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463367751102226 ↔ P 4170309759920033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 463367751102226 ≠ iter k 4170309759920033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1775: [1, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4090258 ≠ iter k 36812321 ∧
    iter k 4188434194 ≠ iter k 37695907745 ∧
    iter k 8379723538 ≠ iter k 75417511841 ∧
    iter k 134024032018 ≠ iter k 1206216288161 ∧
    iter k 268145291026 ≠ iter k 2413307619233 ∧
    iter k 536085819154 ≠ iter k 4824772372385 ∧
    iter k 463367751102226 ≠ iter k 4170309759920033 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1775
