set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3444.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3444, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3444 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3444.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3444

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










/-- Cell 0 at j = 3444: u = 0 + 3444*2 = 6888, B = 3967570, arrivals 68/114. -/
theorem cell0_arrivals :
    iter 68 3967570 = 1 ∧ iter 114 35708129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3967570 ↔ P 35708129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3967570 = iter 113 35708129 := by
  decide +kernel
/-- Cell 1 at j = 3444: u = 1 + 3444*4 = 13777, B = 7935634, arrivals 85/169. -/
theorem cell1_arrivals :
    iter 85 7935634 = 1 ∧ iter 169 71420705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7935634 ↔ P 71420705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 7935634 = iter 168 71420705 := by
  decide +kernel
/-- Cell 2 at j = 3444: u = 7 + 3444*8 = 27559, B = 15874066, arrivals 86/143. -/
theorem cell2_arrivals :
    iter 86 15874066 = 1 ∧ iter 143 142866593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15874066 ↔ P 142866593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15874066 ≠ iter k 142866593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3444: u = 11 + 3444*16 = 55115, B = 31746322, arrivals 87/171. -/
theorem cell3_arrivals :
    iter 87 31746322 = 1 ∧ iter 171 285716897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31746322 ↔ P 285716897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 31746322 = iter 170 285716897 := by
  decide +kernel
/-- Cell 4 at j = 3444: u = 19 + 3444*32 = 110227, B = 63490834, arrivals 88/145. -/
theorem cell4_arrivals :
    iter 88 63490834 = 1 ∧ iter 145 571417505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63490834 ↔ P 571417505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63490834 ≠ iter k 571417505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3444: u = 3 + 3444*64 = 220419, B = 126961426, arrivals 173/173. -/
theorem cell5_arrivals :
    iter 173 126961426 = 1 ∧ iter 173 1142652833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126961426 ↔ P 1142652833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 6032513. -/
theorem cell5_meet : iter 25 126961426 = iter 25 1142652833 := by
  decide +kernel
/-- Cell 6 at j = 3444: u = 99 + 3444*128 = 440931, B = 253976338, arrivals 90/193. -/
theorem cell6_arrivals :
    iter 90 253976338 = 1 ∧ iter 193 2285787041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253976338 ↔ P 2285787041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 253976338 ≠ iter k 2285787041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3444: u = 35 + 3444*256 = 881699, B = 507858706, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 507858706 = 1 ∧ iter 91 4570728353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507858706 ↔ P 4570728353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50843216. -/
theorem cell7_meet : iter 16 507858706 = iter 16 4570728353 := by
  decide +kernel
/-- Cell 8 at j = 3444: u = 419 + 3444*512 = 1763747, B = 1015918354, arrivals 195/106. -/
theorem cell8_arrivals :
    iter 195 1015918354 = 1 ∧ iter 106 9143265185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015918354 ↔ P 9143265185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1015918354 ≠ iter k 9143265185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3444: u = 675 + 3444*1024 = 3527331, B = 2031742738, arrivals 107/180. -/
theorem cell9_arrivals :
    iter 107 2031742738 = 1 ∧ iter 180 18285684641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2031742738 ↔ P 18285684641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2031742738 ≠ iter k 18285684641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3444: u = 163 + 3444*2048 = 7053475, B = 4062801682, arrivals 197/197. -/
theorem cell10_arrivals :
    iter 197 4062801682 = 1 ∧ iter 197 36565215137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4062801682 ↔ P 36565215137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 24878. -/
theorem cell10_meet : iter 114 4062801682 = iter 114 36565215137 := by
  decide +kernel
/-- Cell 11 at j = 3444: u = 1187 + 3444*4096 = 14107811, B = 8126099218, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 8126099218 = 1 ∧ iter 125 73134892961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8126099218 ↔ P 73134892961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 85801727. -/
theorem cell11_meet : iter 24 8126099218 = iter 24 73134892961 := by
  decide +kernel
/-- Cell 12 at j = 3444: u = 7331 + 3444*8192 = 28220579, B = 16255053586, arrivals 96/207. -/
theorem cell12_arrivals :
    iter 96 16255053586 = 1 ∧ iter 207 146295482273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16255053586 ↔ P 146295482273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16255053586 ≠ iter k 146295482273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3444: u = 3235 + 3444*16384 = 56429731, B = 32503525138, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 32503525138 = 1 ∧ iter 146 292531726241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32503525138 ↔ P 292531726241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 2333. -/
theorem cell13_meet : iter 122 32503525138 = iter 122 292531726241 := by
  decide +kernel
/-- Cell 14 at j = 3444: u = 11427 + 3444*32768 = 112864419, B = 65009905426, arrivals 209/182. -/
theorem cell14_arrivals :
    iter 209 65009905426 = 1 ∧ iter 182 585089148833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65009905426 ↔ P 585089148833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65009905426 ≠ iter k 585089148833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3444: u = 27811 + 3444*131072 = 451439779, B = 260029312786, arrivals 184/130. -/
theorem cell16_arrivals :
    iter 184 260029312786 = 1 ∧ iter 130 2340263815073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260029312786 ↔ P 2340263815073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 260029312786 = iter 183 2340263815073 := by
  decide +kernel
/-- Cell 17 at j = 3444: u = 224419 + 3444*262144 = 903048355, B = 520155852562, arrivals 115/212. -/
theorem cell17_arrivals :
    iter 115 520155852562 = 1 ∧ iter 212 4681402673057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520155852562 ↔ P 4681402673057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 520155852562 ≠ iter k 4681402673057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3444: u = 93347 + 3444*524288 = 1805741219, B = 1040106942226, arrivals 129/186. -/
theorem cell18_arrivals :
    iter 129 1040106942226 = 1 ∧ iter 186 9360962480033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040106942226 ↔ P 9360962480033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1040106942226 ≠ iter k 9360962480033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3444: u = 409824419 + 3444*452984832 = 1560489585827, B = 898842001436434, arrivals 191/218. -/
theorem cell28_arrivals :
    iter 191 898842001436434 = 1 ∧ iter 218 8089578012927905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898842001436434 ↔ P 8089578012927905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 898842001436434 ≠ iter k 8089578012927905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3444: [2, 4, 6, 8, 9, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15874066 ≠ iter k 142866593 ∧
    iter k 63490834 ≠ iter k 571417505 ∧
    iter k 253976338 ≠ iter k 2285787041 ∧
    iter k 1015918354 ≠ iter k 9143265185 ∧
    iter k 2031742738 ≠ iter k 18285684641 ∧
    iter k 16255053586 ≠ iter k 146295482273 ∧
    iter k 65009905426 ≠ iter k 585089148833 ∧
    iter k 520155852562 ≠ iter k 4681402673057 ∧
    iter k 1040106942226 ≠ iter k 9360962480033 ∧
    iter k 898842001436434 ≠ iter k 8089578012927905 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3444
