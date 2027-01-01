set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2930.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2930, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2930 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2930.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2930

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










/-- Cell 0 at j = 2930: u = 0 + 2930*2 = 5860, B = 3375442, arrivals 117/163. -/
theorem cell0_arrivals :
    iter 117 3375442 = 1 ∧ iter 163 30378977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3375442 ↔ P 30378977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3375442 = iter 162 30378977 := by
  decide +kernel
/-- Cell 1 at j = 2930: u = 1 + 2930*4 = 11721, B = 6751378, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6751378 = 1 ∧ iter 91 60762401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6751378 ↔ P 60762401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 213860. -/
theorem cell1_meet : iter 24 6751378 = iter 24 60762401 := by
  decide +kernel
/-- Cell 2 at j = 2930: u = 7 + 2930*8 = 23447, B = 13505554, arrivals 92/76. -/
theorem cell2_arrivals :
    iter 92 13505554 = 1 ∧ iter 76 121549985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13505554 ↔ P 121549985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 13505554 = iter 91 121549985 := by
  decide +kernel
/-- Cell 3 at j = 2930: u = 11 + 2930*16 = 46891, B = 27009298, arrivals 112/139. -/
theorem cell3_arrivals :
    iter 112 27009298 = 1 ∧ iter 139 243083681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27009298 ↔ P 243083681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27009298 ≠ iter k 243083681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2930: u = 19 + 2930*32 = 93779, B = 54016786, arrivals 262/113. -/
theorem cell4_arrivals :
    iter 262 54016786 = 1 ∧ iter 113 486151073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54016786 ↔ P 486151073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54016786 ≠ iter k 486151073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2930: u = 3 + 2930*64 = 187523, B = 108013330, arrivals 114/168. -/
theorem cell5_arrivals :
    iter 114 108013330 = 1 ∧ iter 168 972119969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108013330 ↔ P 972119969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 108013330 = iter 167 972119969 := by
  decide +kernel
/-- Cell 6 at j = 2930: u = 99 + 2930*128 = 375139, B = 216080146, arrivals 142/207. -/
theorem cell6_arrivals :
    iter 142 216080146 = 1 ∧ iter 207 1944721313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216080146 ↔ P 1944721313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216080146 ≠ iter k 1944721313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2930: u = 35 + 2930*256 = 750115, B = 432066322, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 432066322 = 1 ∧ iter 86 3888596897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432066322 ↔ P 3888596897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 32114. -/
theorem cell7_meet : iter 47 432066322 = iter 47 3888596897 := by
  decide +kernel
/-- Cell 8 at j = 2930: u = 419 + 2930*512 = 1500579, B = 864333586, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 864333586 = 1 ∧ iter 209 7779002273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864333586 ↔ P 7779002273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 146020988. -/
theorem cell8_meet : iter 20 864333586 = iter 20 7779002273 := by
  decide +kernel
/-- Cell 9 at j = 2930: u = 675 + 2930*1024 = 3000995, B = 1728573202, arrivals 145/267. -/
theorem cell9_arrivals :
    iter 145 1728573202 = 1 ∧ iter 267 15557158817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1728573202 ↔ P 15557158817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 266, value 2. -/
theorem cell9_meet : iter 266 1728573202 = iter 266 15557158817 := by
  decide +kernel
/-- Cell 10 at j = 2930: u = 163 + 2930*2048 = 6000803, B = 3456462610, arrivals 84/184. -/
theorem cell10_arrivals :
    iter 84 3456462610 = 1 ∧ iter 184 31108163489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3456462610 ↔ P 31108163489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3456462610 = iter 183 31108163489 := by
  decide +kernel
/-- Cell 11 at j = 2930: u = 1187 + 2930*4096 = 12002467, B = 6913421074, arrivals 120/155. -/
theorem cell11_arrivals :
    iter 120 6913421074 = 1 ∧ iter 155 62220789665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6913421074 ↔ P 62220789665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6913421074 ≠ iter k 62220789665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2930: u = 7331 + 2930*8192 = 24009891, B = 13829697298, arrivals 86/175. -/
theorem cell12_arrivals :
    iter 86 13829697298 = 1 ∧ iter 175 124467275681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13829697298 ↔ P 124467275681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13829697298 ≠ iter k 124467275681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2930: u = 3235 + 2930*16384 = 48008355, B = 27652812562, arrivals 138/176. -/
theorem cell13_arrivals :
    iter 138 27652812562 = 1 ∧ iter 176 248875313057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27652812562 ↔ P 248875313057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27652812562 = iter 175 248875313057 := by
  decide +kernel
/-- Cell 14 at j = 2930: u = 11427 + 2930*32768 = 96021667, B = 55308480274, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 55308480274 = 1 ∧ iter 139 497776322465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55308480274 ↔ P 497776322465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 2436041. -/
theorem cell14_meet : iter 43 55308480274 = iter 43 497776322465 := by
  decide +kernel
/-- Cell 16 at j = 2930: u = 27811 + 2930*131072 = 384068771, B = 221223612178, arrivals 141/179. -/
theorem cell16_arrivals :
    iter 141 221223612178 = 1 ∧ iter 179 1991012509601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221223612178 ↔ P 1991012509601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 221223612178 = iter 178 1991012509601 := by
  decide +kernel
/-- Cell 17 at j = 2930: u = 224419 + 2930*262144 = 768306339, B = 442544451346, arrivals 218/207. -/
theorem cell17_arrivals :
    iter 218 442544451346 = 1 ∧ iter 207 3982900062113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442544451346 ↔ P 3982900062113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 442544451346 ≠ iter k 3982900062113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2930: u = 93347 + 2930*524288 = 1536257187, B = 884884139794, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 884884139794 = 1 ∧ iter 143 7963957258145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884884139794 ↔ P 7963957258145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 701538788. -/
theorem cell18_meet : iter 42 884884139794 = iter 42 7963957258145 := by
  decide +kernel
/-- Cell 28 at j = 2930: u = 409824419 + 2930*452984832 = 1327655382179, B = 764729500135186, arrivals 167/205. -/
theorem cell28_arrivals :
    iter 167 764729500135186 = 1 ∧ iter 205 6882565501216673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764729500135186 ↔ P 6882565501216673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 764729500135186 = iter 204 6882565501216673 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2930: [3, 4, 6, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27009298 ≠ iter k 243083681 ∧
    iter k 54016786 ≠ iter k 486151073 ∧
    iter k 216080146 ≠ iter k 1944721313 ∧
    iter k 6913421074 ≠ iter k 62220789665 ∧
    iter k 13829697298 ≠ iter k 124467275681 ∧
    iter k 442544451346 ≠ iter k 3982900062113 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2930
