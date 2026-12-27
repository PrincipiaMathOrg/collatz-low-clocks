set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3060.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3060, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3060 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3060.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3060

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










/-- Cell 0 at j = 3060: u = 0 + 3060*2 = 6120, B = 3525202, arrivals 87/71. -/
theorem cell0_arrivals :
    iter 87 3525202 = 1 ∧ iter 71 31726817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3525202 ↔ P 31726817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 2. -/
theorem cell0_meet : iter 86 3525202 = iter 86 31726817 := by
  decide +kernel
/-- Cell 1 at j = 3060: u = 1 + 3060*4 = 12241, B = 7050898, arrivals 172/88. -/
theorem cell1_arrivals :
    iter 172 7050898 = 1 ∧ iter 88 63458081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7050898 ↔ P 63458081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7050898 = iter 171 63458081 := by
  decide +kernel
/-- Cell 2 at j = 3060: u = 7 + 3060*8 = 24487, B = 14104594, arrivals 192/89. -/
theorem cell2_arrivals :
    iter 192 14104594 = 1 ∧ iter 89 126941345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14104594 ↔ P 126941345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14104594 ≠ iter k 126941345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3060: u = 11 + 3060*16 = 48971, B = 28207378, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 28207378 = 1 ∧ iter 120 253866401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28207378 ↔ P 253866401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 2270. -/
theorem cell3_meet : iter 77 28207378 = iter 77 253866401 := by
  decide +kernel
/-- Cell 4 at j = 3060: u = 19 + 3060*32 = 97939, B = 56412946, arrivals 121/129. -/
theorem cell4_arrivals :
    iter 121 56412946 = 1 ∧ iter 129 507716513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56412946 ↔ P 507716513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 56412946 = iter 128 507716513 := by
  decide +kernel
/-- Cell 5 at j = 3060: u = 3 + 3060*64 = 195843, B = 112805650, arrivals 149/76. -/
theorem cell5_arrivals :
    iter 149 112805650 = 1 ∧ iter 76 1015250849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112805650 ↔ P 1015250849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112805650 ≠ iter k 1015250849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3060: u = 99 + 3060*128 = 391779, B = 225664786, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 225664786 = 1 ∧ iter 93 2030983073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225664786 ↔ P 2030983073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 78, value 38. -/
theorem cell6_meet : iter 78 225664786 = iter 78 2030983073 := by
  decide +kernel
/-- Cell 7 at j = 3060: u = 35 + 3060*256 = 783395, B = 451235602, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 451235602 = 1 ∧ iter 151 4061120417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451235602 ↔ P 4061120417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45174512. -/
theorem cell7_meet : iter 16 451235602 = iter 16 4061120417 := by
  decide +kernel
/-- Cell 8 at j = 3060: u = 419 + 3060*512 = 1567139, B = 902672146, arrivals 198/152. -/
theorem cell8_arrivals :
    iter 198 902672146 = 1 ∧ iter 152 8124049313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902672146 ↔ P 8124049313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 197, value 2. -/
theorem cell8_meet : iter 197 902672146 = iter 197 8124049313 := by
  decide +kernel
/-- Cell 9 at j = 3060: u = 675 + 3060*1024 = 3134115, B = 1805250322, arrivals 96/142. -/
theorem cell9_arrivals :
    iter 96 1805250322 = 1 ∧ iter 142 16247252897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1805250322 ↔ P 16247252897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1805250322 = iter 141 16247252897 := by
  decide +kernel
/-- Cell 10 at j = 3060: u = 163 + 3060*2048 = 6267043, B = 3609816850, arrivals 81/154. -/
theorem cell10_arrivals :
    iter 81 3609816850 = 1 ∧ iter 154 32488351649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3609816850 ↔ P 32488351649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3609816850 ≠ iter k 32488351649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3060: u = 1187 + 3060*4096 = 12534947, B = 7220129554, arrivals 201/201. -/
theorem cell11_arrivals :
    iter 201 7220129554 = 1 ∧ iter 201 64981165985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7220129554 ↔ P 64981165985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 76235789. -/
theorem cell11_meet : iter 24 7220129554 = iter 24 64981165985 := by
  decide +kernel
/-- Cell 12 at j = 3060: u = 7331 + 3060*8192 = 25074851, B = 14443114258, arrivals 156/145. -/
theorem cell12_arrivals :
    iter 156 14443114258 = 1 ∧ iter 145 129988028321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14443114258 ↔ P 129988028321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14443114258 ≠ iter k 129988028321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3060: u = 3235 + 3060*16384 = 50138275, B = 28879646482, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 28879646482 = 1 ∧ iter 149 259916818337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28879646482 ↔ P 259916818337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 391197404. -/
theorem cell13_meet : iter 49 28879646482 = iter 49 259916818337 := by
  decide +kernel
/-- Cell 14 at j = 3060: u = 11427 + 3060*32768 = 100281507, B = 57762148114, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 57762148114 = 1 ∧ iter 131 519859333025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57762148114 ↔ P 519859333025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 162823124. -/
theorem cell14_meet : iter 37 57762148114 = iter 37 519859333025 := by
  decide +kernel
/-- Cell 16 at j = 3060: u = 27811 + 3060*131072 = 401108131, B = 231038283538, arrivals 133/206. -/
theorem cell16_arrivals :
    iter 133 231038283538 = 1 ∧ iter 206 2079344551841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231038283538 ↔ P 2079344551841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231038283538 ≠ iter k 2079344551841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3060: u = 224419 + 3060*262144 = 802385059, B = 462173794066, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 462173794066 = 1 ∧ iter 188 4159564146593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462173794066 ↔ P 4159564146593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 23213243. -/
theorem cell17_meet : iter 65 462173794066 = iter 65 4159564146593 := by
  decide +kernel
/-- Cell 18 at j = 3060: u = 93347 + 3060*524288 = 1604414627, B = 924142825234, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 924142825234 = 1 ∧ iter 200 8317285427105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924142825234 ↔ P 8317285427105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 9326. -/
theorem cell18_meet : iter 128 924142825234 = iter 128 8317285427105 := by
  decide +kernel
/-- Cell 28 at j = 3060: u = 409824419 + 3060*452984832 = 1386543410339, B = 798649004355346, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 798649004355346 = 1 ∧ iter 194 7187841039198113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798649004355346 ↔ P 7187841039198113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 21129542003. -/
theorem cell28_meet : iter 58 798649004355346 = iter 58 7187841039198113 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3060: [2, 5, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14104594 ≠ iter k 126941345 ∧
    iter k 112805650 ≠ iter k 1015250849 ∧
    iter k 3609816850 ≠ iter k 32488351649 ∧
    iter k 14443114258 ≠ iter k 129988028321 ∧
    iter k 231038283538 ≠ iter k 2079344551841 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3060
