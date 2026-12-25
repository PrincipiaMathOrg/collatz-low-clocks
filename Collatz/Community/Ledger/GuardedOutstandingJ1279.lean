set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1279.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1279, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1279 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1279.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1279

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










/-- Cell 0 at j = 1279: u = 0 + 1279*2 = 2558, B = 1473490, arrivals 119/65. -/
theorem cell0_arrivals :
    iter 119 1473490 = 1 ∧ iter 65 13261409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1473490 ↔ P 13261409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 1473490 = iter 118 13261409 := by
  decide +kernel
/-- Cell 1 at j = 1279: u = 1 + 1279*4 = 5117, B = 2947474, arrivals 93/101. -/
theorem cell1_arrivals :
    iter 93 2947474 = 1 ∧ iter 101 26527265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2947474 ↔ P 26527265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 2947474 = iter 100 26527265 := by
  decide +kernel
/-- Cell 2 at j = 1279: u = 7 + 1279*8 = 10239, B = 5897746, arrivals 186/102. -/
theorem cell2_arrivals :
    iter 186 5897746 = 1 ∧ iter 102 53079713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5897746 ↔ P 53079713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 5897746 = iter 185 53079713 := by
  decide +kernel
/-- Cell 3 at j = 1279: u = 11 + 1279*16 = 20475, B = 11793682, arrivals 114/187. -/
theorem cell3_arrivals :
    iter 114 11793682 = 1 ∧ iter 187 106143137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11793682 ↔ P 106143137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11793682 ≠ iter k 106143137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1279: u = 19 + 1279*32 = 40947, B = 23585554, arrivals 85/161. -/
theorem cell4_arrivals :
    iter 85 23585554 = 1 ∧ iter 161 212269985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23585554 ↔ P 212269985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 23585554 = iter 160 212269985 := by
  decide +kernel
/-- Cell 5 at j = 1279: u = 3 + 1279*64 = 81859, B = 47150866, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 47150866 = 1 ∧ iter 105 424357793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47150866 ↔ P 424357793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 2270918. -/
theorem cell5_meet : iter 44 47150866 = iter 44 424357793 := by
  decide +kernel
/-- Cell 6 at j = 1279: u = 99 + 1279*128 = 163811, B = 94355218, arrivals 136/87. -/
theorem cell6_arrivals :
    iter 136 94355218 = 1 ∧ iter 87 849196961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94355218 ↔ P 849196961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 94355218 ≠ iter k 849196961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1279: u = 35 + 1279*256 = 327459, B = 188616466, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 188616466 = 1 ∧ iter 145 1697548193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188616466 ↔ P 1697548193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 42486626. -/
theorem cell7_meet : iter 18 188616466 = iter 18 1697548193 := by
  decide +kernel
/-- Cell 8 at j = 1279: u = 419 + 1279*512 = 655267, B = 377433874, arrivals 146/192. -/
theorem cell8_arrivals :
    iter 146 377433874 = 1 ∧ iter 192 3396904865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377433874 ↔ P 3396904865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 377433874 = iter 191 3396904865 := by
  decide +kernel
/-- Cell 9 at j = 1279: u = 675 + 1279*1024 = 1310371, B = 754773778, arrivals 147/193. -/
theorem cell9_arrivals :
    iter 147 754773778 = 1 ∧ iter 193 6792964001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754773778 ↔ P 6792964001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 754773778 = iter 192 6792964001 := by
  decide +kernel
/-- Cell 10 at j = 1279: u = 163 + 1279*2048 = 2619555, B = 1508863762, arrivals 129/194. -/
theorem cell10_arrivals :
    iter 129 1508863762 = 1 ∧ iter 194 13579773857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1508863762 ↔ P 13579773857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1508863762 ≠ iter k 13579773857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1279: u = 1187 + 1279*4096 = 5239971, B = 3018223378, arrivals 168/214. -/
theorem cell11_arrivals :
    iter 168 3018223378 = 1 ∧ iter 214 27164010401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3018223378 ↔ P 27164010401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 3018223378 = iter 213 27164010401 := by
  decide +kernel
/-- Cell 12 at j = 1279: u = 7331 + 1279*8192 = 10484899, B = 6039301906, arrivals 169/196. -/
theorem cell12_arrivals :
    iter 169 6039301906 = 1 ∧ iter 196 54353717153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6039301906 ↔ P 54353717153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6039301906 ≠ iter k 54353717153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1279: u = 3235 + 1279*16384 = 20958371, B = 12072021778, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 12072021778 = 1 ∧ iter 151 108648196001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12072021778 ↔ P 108648196001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 134741. -/
theorem cell13_meet : iter 64 12072021778 = iter 64 108648196001 := by
  decide +kernel
/-- Cell 14 at j = 1279: u = 11427 + 1279*32768 = 41921699, B = 24146898706, arrivals 141/179. -/
theorem cell14_arrivals :
    iter 141 24146898706 = 1 ∧ iter 179 217322088353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24146898706 ↔ P 217322088353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 24146898706 = iter 178 217322088353 := by
  decide +kernel
/-- Cell 16 at j = 1279: u = 27811 + 1279*131072 = 167668899, B = 96577285906, arrivals 81/173. -/
theorem cell16_arrivals :
    iter 81 96577285906 = 1 ∧ iter 173 869195573153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96577285906 ↔ P 869195573153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 96577285906 = iter 172 869195573153 := by
  decide +kernel
/-- Cell 17 at j = 1279: u = 224419 + 1279*262144 = 335506595, B = 193251798802, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 193251798802 = 1 ∧ iter 220 1739266189217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193251798802 ↔ P 1739266189217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 1172. -/
theorem cell17_meet : iter 143 193251798802 = iter 143 1739266189217 := by
  decide +kernel
/-- Cell 18 at j = 1279: u = 93347 + 1279*524288 = 670657699, B = 386298834706, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 386298834706 = 1 ∧ iter 118 3476689512353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386298834706 ↔ P 3476689512353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 1703360. -/
theorem cell18_meet : iter 59 386298834706 = iter 59 3476689512353 := by
  decide +kernel
/-- Cell 28 at j = 1279: u = 409824419 + 1279*452984832 = 579777424547, B = 333951796539154, arrivals 234/207. -/
theorem cell28_arrivals :
    iter 234 333951796539154 = 1 ∧ iter 207 3005566168852385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333951796539154 ↔ P 3005566168852385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 333951796539154 ≠ iter k 3005566168852385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1279: [3, 6, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11793682 ≠ iter k 106143137 ∧
    iter k 94355218 ≠ iter k 849196961 ∧
    iter k 1508863762 ≠ iter k 13579773857 ∧
    iter k 6039301906 ≠ iter k 54353717153 ∧
    iter k 333951796539154 ≠ iter k 3005566168852385 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1279
