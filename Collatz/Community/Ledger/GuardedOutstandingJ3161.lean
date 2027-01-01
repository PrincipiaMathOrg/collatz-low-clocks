set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3161.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3161, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3161 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3161.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3161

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










/-- Cell 0 at j = 3161: u = 0 + 3161*2 = 6322, B = 3641554, arrivals 76/171. -/
theorem cell0_arrivals :
    iter 76 3641554 = 1 ∧ iter 171 32773985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3641554 ↔ P 32773985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3641554 ≠ iter k 32773985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3161: u = 1 + 3161*4 = 12645, B = 7283602, arrivals 107/80. -/
theorem cell1_arrivals :
    iter 107 7283602 = 1 ∧ iter 80 65552417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7283602 ↔ P 65552417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7283602 ≠ iter k 65552417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3161: u = 7 + 3161*8 = 25295, B = 14570002, arrivals 173/173. -/
theorem cell2_arrivals :
    iter 173 14570002 = 1 ∧ iter 173 131130017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14570002 ↔ P 131130017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 470. -/
theorem cell2_meet : iter 91 14570002 = iter 91 131130017 := by
  decide +kernel
/-- Cell 3 at j = 3161: u = 11 + 3161*16 = 50587, B = 29138194, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 29138194 = 1 ∧ iter 131 262243745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29138194 ↔ P 262243745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 5537951. -/
theorem cell3_meet : iter 23 29138194 = iter 23 262243745 := by
  decide +kernel
/-- Cell 4 at j = 3161: u = 19 + 3161*32 = 101171, B = 58274578, arrivals 148/175. -/
theorem cell4_arrivals :
    iter 148 58274578 = 1 ∧ iter 175 524471201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58274578 ↔ P 524471201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58274578 ≠ iter k 524471201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3161: u = 3 + 3161*64 = 202307, B = 116528914, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 116528914 = 1 ∧ iter 157 1048760225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116528914 ↔ P 1048760225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 207866. -/
theorem cell5_meet : iter 44 116528914 = iter 44 1048760225 := by
  decide +kernel
/-- Cell 6 at j = 3161: u = 99 + 3161*128 = 404707, B = 233111314, arrivals 150/177. -/
theorem cell6_arrivals :
    iter 150 233111314 = 1 ∧ iter 177 2098001825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233111314 ↔ P 2098001825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 233111314 ≠ iter k 2098001825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3161: u = 35 + 3161*256 = 809251, B = 466128658, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 466128658 = 1 ∧ iter 113 4195157921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466128658 ↔ P 4195157921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 69998249. -/
theorem cell7_meet : iter 17 466128658 = iter 17 4195157921 := by
  decide +kernel
/-- Cell 8 at j = 3161: u = 419 + 3161*512 = 1618851, B = 932458258, arrivals 136/179. -/
theorem cell8_arrivals :
    iter 136 932458258 = 1 ∧ iter 179 8392124321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932458258 ↔ P 8392124321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 932458258 ≠ iter k 8392124321 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3161: u = 675 + 3161*1024 = 3237539, B = 1864822546, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1864822546 = 1 ∧ iter 142 16783402913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1864822546 ↔ P 16783402913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 15401. -/
theorem cell9_meet : iter 47 1864822546 = iter 47 16783402913 := by
  decide +kernel
/-- Cell 10 at j = 3161: u = 163 + 3161*2048 = 6473891, B = 3728961298, arrivals 200/200. -/
theorem cell10_arrivals :
    iter 200 3728961298 = 1 ∧ iter 200 33560651681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3728961298 ↔ P 33560651681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 3503801. -/
theorem cell10_meet : iter 37 3728961298 = iter 37 33560651681 := by
  decide +kernel
/-- Cell 11 at j = 3161: u = 1187 + 3161*4096 = 12948643, B = 7458418450, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 7458418450 = 1 ∧ iter 139 67125766049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7458418450 ↔ P 67125766049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 265787426. -/
theorem cell11_meet : iter 27 7458418450 = iter 27 67125766049 := by
  decide +kernel
/-- Cell 12 at j = 3161: u = 7331 + 3161*8192 = 25902243, B = 14919692050, arrivals 248/164. -/
theorem cell12_arrivals :
    iter 248 14919692050 = 1 ∧ iter 164 134277228449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14919692050 ↔ P 134277228449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 14919692050 = iter 247 134277228449 := by
  decide +kernel
/-- Cell 13 at j = 3161: u = 3235 + 3161*16384 = 51793059, B = 29832802066, arrivals 184/203. -/
theorem cell13_arrivals :
    iter 184 29832802066 = 1 ∧ iter 203 268495218593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29832802066 ↔ P 268495218593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29832802066 ≠ iter k 268495218593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3161: u = 11427 + 3161*32768 = 103591075, B = 59668459282, arrivals 185/242. -/
theorem cell14_arrivals :
    iter 185 59668459282 = 1 ∧ iter 242 537016133537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59668459282 ↔ P 537016133537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59668459282 ≠ iter k 537016133537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3161: u = 27811 + 3161*131072 = 414346403, B = 238663528210, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 238663528210 = 1 ∧ iter 168 2147971753889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238663528210 ↔ P 2147971753889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 47303291. -/
theorem cell16_meet : iter 44 238663528210 = iter 44 2147971753889 := by
  decide +kernel
/-- Cell 17 at j = 3161: u = 224419 + 3161*262144 = 828861603, B = 477424283410, arrivals 180/280. -/
theorem cell17_arrivals :
    iter 180 477424283410 = 1 ∧ iter 280 4296818550689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477424283410 ↔ P 4296818550689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 279, value 2. -/
theorem cell17_meet : iter 279 477424283410 = iter 279 4296818550689 := by
  decide +kernel
/-- Cell 18 at j = 3161: u = 93347 + 3161*524288 = 1657367715, B = 954643803922, arrivals 208/235. -/
theorem cell18_arrivals :
    iter 208 954643803922 = 1 ∧ iter 235 8591794235297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954643803922 ↔ P 8591794235297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 954643803922 ≠ iter k 8591794235297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3161: u = 409824419 + 3161*452984832 = 1432294878371, B = 825001849941778, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 825001849941778 = 1 ∧ iter 175 7425016649476001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825001849941778 ↔ P 7425016649476001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 172263750860. -/
theorem cell28_meet : iter 36 825001849941778 = iter 36 7425016649476001 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3161: [0, 1, 4, 6, 8, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3641554 ≠ iter k 32773985 ∧
    iter k 7283602 ≠ iter k 65552417 ∧
    iter k 58274578 ≠ iter k 524471201 ∧
    iter k 233111314 ≠ iter k 2098001825 ∧
    iter k 932458258 ≠ iter k 8392124321 ∧
    iter k 29832802066 ≠ iter k 268495218593 ∧
    iter k 59668459282 ≠ iter k 537016133537 ∧
    iter k 954643803922 ≠ iter k 8591794235297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3161
