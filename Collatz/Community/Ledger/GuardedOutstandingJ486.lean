set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 486.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 486, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 486 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 486.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ486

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










/-- Cell 0 at j = 486: u = 0 + 486*2 = 972, B = 559954, arrivals 59/135. -/
theorem cell0_arrivals :
    iter 59 559954 = 1 ∧ iter 135 5039585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559954 ↔ P 5039585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 559954 = iter 134 5039585 := by
  decide +kernel
/-- Cell 1 at j = 486: u = 1 + 486*4 = 1945, B = 1120402, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 1120402 = 1 ∧ iter 79 10083617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120402 ↔ P 10083617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 50, value 2531. -/
theorem cell1_meet : iter 50 1120402 = iter 50 10083617 := by
  decide +kernel
/-- Cell 2 at j = 486: u = 7 + 486*8 = 3895, B = 2243602, arrivals 145/164. -/
theorem cell2_arrivals :
    iter 145 2243602 = 1 ∧ iter 164 20192417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2243602 ↔ P 20192417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2243602 ≠ iter k 20192417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 486: u = 11 + 486*16 = 7787, B = 4485394, arrivals 76/108. -/
theorem cell3_arrivals :
    iter 76 4485394 = 1 ∧ iter 108 40368545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4485394 ↔ P 40368545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2. -/
theorem cell3_meet : iter 107 4485394 = iter 107 40368545 := by
  decide +kernel
/-- Cell 4 at j = 486: u = 19 + 486*32 = 15571, B = 8968978, arrivals 161/166. -/
theorem cell4_arrivals :
    iter 161 8968978 = 1 ∧ iter 166 80720801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8968978 ↔ P 80720801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8968978 ≠ iter k 80720801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 486: u = 3 + 486*64 = 31107, B = 17917714, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 17917714 = 1 ∧ iter 121 161259425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17917714 ↔ P 161259425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 1009010. -/
theorem cell5_meet : iter 20 17917714 = iter 20 161259425 := by
  decide +kernel
/-- Cell 6 at j = 486: u = 99 + 486*128 = 62307, B = 35888914, arrivals 141/206. -/
theorem cell6_arrivals :
    iter 141 35888914 = 1 ∧ iter 206 323000225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35888914 ↔ P 323000225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 35888914 ≠ iter k 323000225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 486: u = 35 + 486*256 = 124451, B = 71683858, arrivals 188/85. -/
theorem cell7_arrivals :
    iter 188 71683858 = 1 ∧ iter 85 645154721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71683858 ↔ P 645154721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 71683858 ≠ iter k 645154721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 486: u = 419 + 486*512 = 249251, B = 143568658, arrivals 105/97. -/
theorem cell8_arrivals :
    iter 105 143568658 = 1 ∧ iter 97 1292117921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143568658 ↔ P 1292117921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 2. -/
theorem cell8_meet : iter 104 143568658 = iter 104 1292117921 := by
  decide +kernel
/-- Cell 9 at j = 486: u = 675 + 486*1024 = 498339, B = 287043346, arrivals 117/209. -/
theorem cell9_arrivals :
    iter 117 287043346 = 1 ∧ iter 209 2583390113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287043346 ↔ P 2583390113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 208, value 2. -/
theorem cell9_meet : iter 208 287043346 = iter 208 2583390113 := by
  decide +kernel
/-- Cell 10 at j = 486: u = 163 + 486*2048 = 995491, B = 573402898, arrivals 107/115. -/
theorem cell10_arrivals :
    iter 107 573402898 = 1 ∧ iter 115 5160626081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573402898 ↔ P 5160626081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 2. -/
theorem cell10_meet : iter 114 573402898 = iter 114 5160626081 := by
  decide +kernel
/-- Cell 11 at j = 486: u = 1187 + 486*4096 = 1991843, B = 1147301650, arrivals 192/192. -/
theorem cell11_arrivals :
    iter 192 1147301650 = 1 ∧ iter 192 10325714849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147301650 ↔ P 10325714849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 24311. -/
theorem cell11_meet : iter 71 1147301650 = iter 71 10325714849 := by
  decide +kernel
/-- Cell 12 at j = 486: u = 7331 + 486*8192 = 3988643, B = 2297458450, arrivals 166/185. -/
theorem cell12_arrivals :
    iter 166 2297458450 = 1 ∧ iter 185 20677126049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2297458450 ↔ P 20677126049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2297458450 ≠ iter k 20677126049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 486: u = 3235 + 486*16384 = 7965859, B = 4588334866, arrivals 91/170. -/
theorem cell13_arrivals :
    iter 91 4588334866 = 1 ∧ iter 170 41295013793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4588334866 ↔ P 41295013793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4588334866 ≠ iter k 41295013793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 486: u = 11427 + 486*32768 = 15936675, B = 9179524882, arrivals 122/122. -/
theorem cell14_arrivals :
    iter 122 9179524882 = 1 ∧ iter 122 82615723937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9179524882 ↔ P 82615723937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 9210656. -/
theorem cell14_meet : iter 48 9179524882 = iter 48 82615723937 := by
  decide +kernel
/-- Cell 16 at j = 486: u = 27811 + 486*131072 = 63728803, B = 36707790610, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 36707790610 = 1 ∧ iter 178 330370115489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36707790610 ↔ P 330370115489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 1364159. -/
theorem cell16_meet : iter 48 36707790610 = iter 48 330370115489 := by
  decide +kernel
/-- Cell 17 at j = 486: u = 224419 + 486*262144 = 127626403, B = 73512808210, arrivals 179/174. -/
theorem cell17_arrivals :
    iter 179 73512808210 = 1 ∧ iter 174 661615273889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73512808210 ↔ P 661615273889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 73512808210 ≠ iter k 661615273889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 486: u = 93347 + 486*524288 = 254897315, B = 146820853522, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 146820853522 = 1 ∧ iter 180 1321387681697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146820853522 ↔ P 1321387681697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 15328397. -/
theorem cell18_meet : iter 37 146820853522 = iter 37 1321387681697 := by
  decide +kernel
/-- Cell 28 at j = 486: u = 409824419 + 486*452984832 = 220560452771, B = 127042820796178, arrivals 318/180. -/
theorem cell28_arrivals :
    iter 318 127042820796178 = 1 ∧ iter 180 1143385387165601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127042820796178 ↔ P 1143385387165601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 317, value 2. -/
theorem cell28_meet : iter 317 127042820796178 = iter 317 1143385387165601 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 486: [2, 4, 6, 7, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2243602 ≠ iter k 20192417 ∧
    iter k 8968978 ≠ iter k 80720801 ∧
    iter k 35888914 ≠ iter k 323000225 ∧
    iter k 71683858 ≠ iter k 645154721 ∧
    iter k 2297458450 ≠ iter k 20677126049 ∧
    iter k 4588334866 ≠ iter k 41295013793 ∧
    iter k 73512808210 ≠ iter k 661615273889 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ486
