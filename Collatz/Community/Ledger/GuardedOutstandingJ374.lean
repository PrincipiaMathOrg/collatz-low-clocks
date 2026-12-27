set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 374.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 374, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 374 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 374.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ374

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










/-- Cell 0 at j = 374: u = 0 + 374*2 = 748, B = 430930, arrivals 41/114. -/
theorem cell0_arrivals :
    iter 41 430930 = 1 ∧ iter 114 3878369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430930 ↔ P 3878369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 430930 ≠ iter k 3878369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 374: u = 1 + 374*4 = 1497, B = 862354, arrivals 142/123. -/
theorem cell1_arrivals :
    iter 142 862354 = 1 ∧ iter 123 7761185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862354 ↔ P 7761185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 862354 ≠ iter k 7761185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 374: u = 7 + 374*8 = 2999, B = 1727506, arrivals 67/143. -/
theorem cell2_arrivals :
    iter 67 1727506 = 1 ∧ iter 143 15547553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1727506 ↔ P 15547553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 1727506 = iter 142 15547553 := by
  decide +kernel
/-- Cell 3 at j = 374: u = 11 + 374*16 = 5995, B = 3453202, arrivals 71/204. -/
theorem cell3_arrivals :
    iter 71 3453202 = 1 ∧ iter 204 31078817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3453202 ↔ P 31078817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3453202 ≠ iter k 31078817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 374: u = 19 + 374*32 = 11987, B = 6904594, arrivals 69/145. -/
theorem cell4_arrivals :
    iter 69 6904594 = 1 ∧ iter 145 62141345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6904594 ↔ P 62141345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 6904594 = iter 144 62141345 := by
  decide +kernel
/-- Cell 5 at j = 374: u = 3 + 374*64 = 23939, B = 13788946, arrivals 108/138. -/
theorem cell5_arrivals :
    iter 108 13788946 = 1 ∧ iter 138 124100513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13788946 ↔ P 124100513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 13788946 = iter 137 124100513 := by
  decide +kernel
/-- Cell 6 at j = 374: u = 99 + 374*128 = 47971, B = 27631378, arrivals 139/147. -/
theorem cell6_arrivals :
    iter 139 27631378 = 1 ∧ iter 147 248682401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27631378 ↔ P 248682401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 27631378 = iter 146 248682401 := by
  decide +kernel
/-- Cell 7 at j = 374: u = 35 + 374*256 = 95779, B = 55168786, arrivals 140/72. -/
theorem cell7_arrivals :
    iter 140 55168786 = 1 ∧ iter 72 496519073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55168786 ↔ P 496519073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 55168786 = iter 139 496519073 := by
  decide +kernel
/-- Cell 8 at j = 374: u = 419 + 374*512 = 191907, B = 110538514, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 110538514 = 1 ∧ iter 157 994846625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110538514 ↔ P 994846625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 1107884. -/
theorem cell8_meet : iter 32 110538514 = iter 32 994846625 := by
  decide +kernel
/-- Cell 9 at j = 374: u = 675 + 374*1024 = 383651, B = 220983058, arrivals 188/299. -/
theorem cell9_arrivals :
    iter 188 220983058 = 1 ∧ iter 299 1988847521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220983058 ↔ P 1988847521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 220983058 ≠ iter k 1988847521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 374: u = 163 + 374*2048 = 766115, B = 441282322, arrivals 235/216. -/
theorem cell10_arrivals :
    iter 235 441282322 = 1 ∧ iter 216 3971540897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441282322 ↔ P 3971540897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 441282322 ≠ iter k 3971540897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 374: u = 1187 + 374*4096 = 1533091, B = 883060498, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 883060498 = 1 ∧ iter 114 7947544481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883060498 ↔ P 7947544481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 2242829. -/
theorem cell11_meet : iter 53 883060498 = iter 53 7947544481 := by
  decide +kernel
/-- Cell 12 at j = 374: u = 7331 + 374*8192 = 3071139, B = 1768976146, arrivals 229/153. -/
theorem cell12_arrivals :
    iter 229 1768976146 = 1 ∧ iter 153 15920785313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1768976146 ↔ P 15920785313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 228, value 2. -/
theorem cell12_meet : iter 228 1768976146 = iter 228 15920785313 := by
  decide +kernel
/-- Cell 13 at j = 374: u = 3235 + 374*16384 = 6130851, B = 3531370258, arrivals 192/257. -/
theorem cell13_arrivals :
    iter 192 3531370258 = 1 ∧ iter 257 31782332321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3531370258 ↔ P 31782332321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3531370258 ≠ iter k 31782332321 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 374: u = 11427 + 374*32768 = 12266659, B = 7065595666, arrivals 201/147. -/
theorem cell14_arrivals :
    iter 201 7065595666 = 1 ∧ iter 147 63590360993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7065595666 ↔ P 63590360993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 7065595666 = iter 200 63590360993 := by
  decide +kernel
/-- Cell 16 at j = 374: u = 27811 + 374*131072 = 49048739, B = 28252073746, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 28252073746 = 1 ∧ iter 195 254268663713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28252073746 ↔ P 254268663713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 4977407. -/
theorem cell16_meet : iter 41 28252073746 = iter 41 254268663713 := by
  decide +kernel
/-- Cell 17 at j = 374: u = 224419 + 374*262144 = 98266275, B = 56601374482, arrivals 139/196. -/
theorem cell17_arrivals :
    iter 139 56601374482 = 1 ∧ iter 196 509412370337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56601374482 ↔ P 509412370337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 56601374482 ≠ iter k 509412370337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 374: u = 93347 + 374*524288 = 196177059, B = 112997986066, arrivals 132/170. -/
theorem cell18_arrivals :
    iter 132 112997986066 = 1 ∧ iter 170 1016981874593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112997986066 ↔ P 1016981874593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 112997986066 = iter 169 1016981874593 := by
  decide +kernel
/-- Cell 28 at j = 374: u = 409824419 + 374*452984832 = 169826151587, B = 97819863314194, arrivals 378/340. -/
theorem cell28_arrivals :
    iter 378 97819863314194 = 1 ∧ iter 340 880378769827745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97819863314194 ↔ P 880378769827745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 377, value 2. -/
theorem cell28_meet : iter 377 97819863314194 = iter 377 880378769827745 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 374: [0, 1, 3, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 430930 ≠ iter k 3878369 ∧
    iter k 862354 ≠ iter k 7761185 ∧
    iter k 3453202 ≠ iter k 31078817 ∧
    iter k 220983058 ≠ iter k 1988847521 ∧
    iter k 441282322 ≠ iter k 3971540897 ∧
    iter k 3531370258 ≠ iter k 31782332321 ∧
    iter k 56601374482 ≠ iter k 509412370337 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ374
