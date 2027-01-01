set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1766.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1766, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1766 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1766.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1766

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










/-- Cell 0 at j = 1766: u = 0 + 1766*2 = 3532, B = 2034514, arrivals 121/129. -/
theorem cell0_arrivals :
    iter 121 2034514 = 1 ∧ iter 129 18310625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2034514 ↔ P 18310625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 2034514 = iter 128 18310625 := by
  decide +kernel
/-- Cell 1 at j = 1766: u = 1 + 1766*4 = 7065, B = 4069522, arrivals 76/92. -/
theorem cell1_arrivals :
    iter 76 4069522 = 1 ∧ iter 92 36625697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4069522 ↔ P 36625697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 4069522 = iter 91 36625697 := by
  decide +kernel
/-- Cell 2 at j = 1766: u = 7 + 1766*8 = 14135, B = 8141842, arrivals 66/131. -/
theorem cell2_arrivals :
    iter 66 8141842 = 1 ∧ iter 131 73276577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8141842 ↔ P 73276577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8141842 ≠ iter k 73276577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1766: u = 11 + 1766*16 = 28267, B = 16281874, arrivals 86/86. -/
theorem cell3_arrivals :
    iter 86 16281874 = 1 ∧ iter 86 146536865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16281874 ↔ P 146536865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 10892. -/
theorem cell3_meet : iter 47 16281874 = iter 47 146536865 := by
  decide +kernel
/-- Cell 4 at j = 1766: u = 19 + 1766*32 = 56531, B = 32561938, arrivals 217/217. -/
theorem cell4_arrivals :
    iter 217 32561938 = 1 ∧ iter 217 293057441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32561938 ↔ P 293057441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 3179351. -/
theorem cell4_meet : iter 62 32561938 = iter 62 293057441 := by
  decide +kernel
/-- Cell 5 at j = 1766: u = 3 + 1766*64 = 113027, B = 65103634, arrivals 145/145. -/
theorem cell5_arrivals :
    iter 145 65103634 = 1 ∧ iter 145 585932705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65103634 ↔ P 585932705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 3666215. -/
theorem cell5_meet : iter 20 65103634 = iter 20 585932705 := by
  decide +kernel
/-- Cell 6 at j = 1766: u = 99 + 1766*128 = 226147, B = 130260754, arrivals 116/135. -/
theorem cell6_arrivals :
    iter 116 130260754 = 1 ∧ iter 135 1172346785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130260754 ↔ P 1172346785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 130260754 ≠ iter k 1172346785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1766: u = 35 + 1766*256 = 452131, B = 260427538, arrivals 174/128. -/
theorem cell7_arrivals :
    iter 174 260427538 = 1 ∧ iter 128 2343847841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260427538 ↔ P 2343847841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 173, value 2. -/
theorem cell7_meet : iter 173 260427538 = iter 173 2343847841 := by
  decide +kernel
/-- Cell 8 at j = 1766: u = 419 + 1766*512 = 904611, B = 521056018, arrivals 137/83. -/
theorem cell8_arrivals :
    iter 137 521056018 = 1 ∧ iter 83 4689504161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521056018 ↔ P 4689504161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2. -/
theorem cell8_meet : iter 136 521056018 = iter 136 4689504161 := by
  decide +kernel
/-- Cell 9 at j = 1766: u = 675 + 1766*1024 = 1809059, B = 1042018066, arrivals 157/184. -/
theorem cell9_arrivals :
    iter 157 1042018066 = 1 ∧ iter 184 9378162593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042018066 ↔ P 9378162593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1042018066 ≠ iter k 9378162593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1766: u = 163 + 1766*2048 = 3616931, B = 2083352338, arrivals 139/153. -/
theorem cell10_arrivals :
    iter 139 2083352338 = 1 ∧ iter 153 18750171041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2083352338 ↔ P 18750171041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 2083352338 = iter 152 18750171041 := by
  decide +kernel
/-- Cell 11 at j = 1766: u = 1187 + 1766*4096 = 7234723, B = 4167200530, arrivals 102/224. -/
theorem cell11_arrivals :
    iter 102 4167200530 = 1 ∧ iter 224 37504804769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4167200530 ↔ P 37504804769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 223, value 2. -/
theorem cell11_meet : iter 223 4167200530 = iter 223 37504804769 := by
  decide +kernel
/-- Cell 12 at j = 1766: u = 7331 + 1766*8192 = 14474403, B = 8337256210, arrivals 95/179. -/
theorem cell12_arrivals :
    iter 95 8337256210 = 1 ∧ iter 179 75035305889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8337256210 ↔ P 75035305889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8337256210 = iter 178 75035305889 := by
  decide +kernel
/-- Cell 13 at j = 1766: u = 3235 + 1766*16384 = 28937379, B = 16667930386, arrivals 134/172. -/
theorem cell13_arrivals :
    iter 134 16667930386 = 1 ∧ iter 172 150011373473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16667930386 ↔ P 150011373473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 16667930386 = iter 171 150011373473 := by
  decide +kernel
/-- Cell 14 at j = 1766: u = 11427 + 1766*32768 = 57879715, B = 33338715922, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 33338715922 = 1 ∧ iter 154 300048443297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33338715922 ↔ P 300048443297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 44602370. -/
theorem cell14_meet : iter 46 33338715922 = iter 46 300048443297 := by
  decide +kernel
/-- Cell 16 at j = 1766: u = 27811 + 1766*131072 = 231500963, B = 133344554770, arrivals 183/175. -/
theorem cell16_arrivals :
    iter 183 133344554770 = 1 ∧ iter 175 1200100992929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133344554770 ↔ P 1200100992929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 133344554770 = iter 182 1200100992929 := by
  decide +kernel
/-- Cell 17 at j = 1766: u = 224419 + 1766*262144 = 463170723, B = 266786336530, arrivals 108/268. -/
theorem cell17_arrivals :
    iter 108 266786336530 = 1 ∧ iter 268 2401077028769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266786336530 ↔ P 2401077028769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 267, value 2. -/
theorem cell17_meet : iter 267 266786336530 = iter 267 2401077028769 := by
  decide +kernel
/-- Cell 18 at j = 1766: u = 93347 + 1766*524288 = 925985955, B = 533367910162, arrivals 139/177. -/
theorem cell18_arrivals :
    iter 139 533367910162 = 1 ∧ iter 177 4800311191457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533367910162 ↔ P 4800311191457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 533367910162 = iter 176 4800311191457 := by
  decide +kernel
/-- Cell 28 at j = 1766: u = 409824419 + 1766*452984832 = 800381037731, B = 461019477733138, arrivals 247/179. -/
theorem cell28_arrivals :
    iter 247 461019477733138 = 1 ∧ iter 179 4149175299598241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461019477733138 ↔ P 4149175299598241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 461019477733138 = iter 246 4149175299598241 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1766: [2, 6, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8141842 ≠ iter k 73276577 ∧
    iter k 130260754 ≠ iter k 1172346785 ∧
    iter k 1042018066 ≠ iter k 9378162593 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ1766
