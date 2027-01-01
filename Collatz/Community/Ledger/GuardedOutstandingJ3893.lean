set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3893.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3893, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3893 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3893.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3893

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










/-- Cell 0 at j = 3893: u = 0 + 3893*2 = 7786, B = 4484818, arrivals 184/184. -/
theorem cell0_arrivals :
    iter 184 4484818 = 1 ∧ iter 184 40363361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4484818 ↔ P 40363361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 256004. -/
theorem cell0_meet : iter 39 4484818 = iter 39 40363361 := by
  decide +kernel
/-- Cell 1 at j = 3893: u = 1 + 3893*4 = 15573, B = 8970130, arrivals 139/161. -/
theorem cell1_arrivals :
    iter 139 8970130 = 1 ∧ iter 161 80731169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8970130 ↔ P 80731169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 8970130 = iter 160 80731169 := by
  decide +kernel
/-- Cell 2 at j = 3893: u = 7 + 3893*8 = 31151, B = 17943058, arrivals 140/159. -/
theorem cell2_arrivals :
    iter 140 17943058 = 1 ∧ iter 159 161487521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17943058 ↔ P 161487521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17943058 ≠ iter k 161487521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3893: u = 11 + 3893*16 = 62299, B = 35884306, arrivals 103/79. -/
theorem cell3_arrivals :
    iter 103 35884306 = 1 ∧ iter 79 322958753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35884306 ↔ P 322958753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 35884306 = iter 102 322958753 := by
  decide +kernel
/-- Cell 4 at j = 3893: u = 19 + 3893*32 = 124595, B = 71766802, arrivals 112/161. -/
theorem cell4_arrivals :
    iter 112 71766802 = 1 ∧ iter 161 645901217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71766802 ↔ P 645901217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71766802 ≠ iter k 645901217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3893: u = 3 + 3893*64 = 249155, B = 143513362, arrivals 165/113. -/
theorem cell5_arrivals :
    iter 165 143513362 = 1 ∧ iter 113 1291620257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143513362 ↔ P 1291620257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 143513362 = iter 164 1291620257 := by
  decide +kernel
/-- Cell 6 at j = 3893: u = 99 + 3893*128 = 498403, B = 287080210, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 287080210 = 1 ∧ iter 114 2583721889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287080210 ↔ P 2583721889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 875954. -/
theorem cell6_meet : iter 67 287080210 = iter 67 2583721889 := by
  decide +kernel
/-- Cell 7 at j = 3893: u = 35 + 3893*256 = 996643, B = 574066450, arrivals 167/88. -/
theorem cell7_arrivals :
    iter 167 574066450 = 1 ∧ iter 88 5166598049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574066450 ↔ P 5166598049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 574066450 ≠ iter k 5166598049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3893: u = 419 + 3893*512 = 1993635, B = 1148333842, arrivals 230/230. -/
theorem cell8_arrivals :
    iter 230 1148333842 = 1 ∧ iter 230 10335004577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148333842 ↔ P 10335004577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 109125083. -/
theorem cell8_meet : iter 24 1148333842 = iter 24 10335004577 := by
  decide +kernel
/-- Cell 9 at j = 3893: u = 675 + 3893*1024 = 3987107, B = 2296573714, arrivals 147/212. -/
theorem cell9_arrivals :
    iter 147 2296573714 = 1 ∧ iter 212 20669163425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2296573714 ↔ P 20669163425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2296573714 ≠ iter k 20669163425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3893: u = 163 + 3893*2048 = 7973027, B = 4592463634, arrivals 213/175. -/
theorem cell10_arrivals :
    iter 213 4592463634 = 1 ∧ iter 175 41332172705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4592463634 ↔ P 41332172705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4592463634 = iter 212 41332172705 := by
  decide +kernel
/-- Cell 11 at j = 3893: u = 1187 + 3893*4096 = 15946915, B = 9185423122, arrivals 195/214. -/
theorem cell11_arrivals :
    iter 195 9185423122 = 1 ∧ iter 214 82668808097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9185423122 ↔ P 82668808097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9185423122 ≠ iter k 82668808097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3893: u = 7331 + 3893*8192 = 31898787, B = 18373701394, arrivals 234/123. -/
theorem cell12_arrivals :
    iter 234 18373701394 = 1 ∧ iter 123 165363312545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18373701394 ↔ P 165363312545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18373701394 ≠ iter k 165363312545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3893: u = 3235 + 3893*16384 = 63786147, B = 36740820754, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 36740820754 = 1 ∧ iter 151 330667386785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36740820754 ↔ P 330667386785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 8630588. -/
theorem cell13_meet : iter 39 36740820754 = iter 39 330667386785 := by
  decide +kernel
/-- Cell 14 at j = 3893: u = 11427 + 3893*32768 = 127577251, B = 73484496658, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 73484496658 = 1 ∧ iter 198 661360469921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73484496658 ↔ P 661360469921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 695. -/
theorem cell14_meet : iter 117 73484496658 = iter 117 661360469921 := by
  decide +kernel
/-- Cell 16 at j = 3893: u = 27811 + 3893*131072 = 510291107, B = 293927677714, arrivals 219/200. -/
theorem cell16_arrivals :
    iter 219 293927677714 = 1 ∧ iter 200 2645349099425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293927677714 ↔ P 2645349099425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 293927677714 ≠ iter k 2645349099425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3893: u = 224419 + 3893*262144 = 1020751011, B = 587952582418, arrivals 220/193. -/
theorem cell17_arrivals :
    iter 220 587952582418 = 1 ∧ iter 193 5291573241761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587952582418 ↔ P 5291573241761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 587952582418 ≠ iter k 5291573241761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3893: u = 93347 + 3893*524288 = 2041146531, B = 1175700401938, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 1175700401938 = 1 ∧ iter 221 10581303617441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175700401938 ↔ P 10581303617441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 470. -/
theorem cell18_meet : iter 139 1175700401938 = iter 139 10581303617441 := by
  decide +kernel
/-- Cell 28 at j = 3893: u = 409824419 + 3893*452984832 = 1763879775395, B = 1015994750627602, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 1015994750627602 = 1 ∧ iter 245 9143952755648417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015994750627602 ↔ P 9143952755648417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 178996371284. -/
theorem cell28_meet : iter 41 1015994750627602 = iter 41 9143952755648417 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3893: [2, 4, 7, 9, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17943058 ≠ iter k 161487521 ∧
    iter k 71766802 ≠ iter k 645901217 ∧
    iter k 574066450 ≠ iter k 5166598049 ∧
    iter k 2296573714 ≠ iter k 20669163425 ∧
    iter k 9185423122 ≠ iter k 82668808097 ∧
    iter k 18373701394 ≠ iter k 165363312545 ∧
    iter k 293927677714 ≠ iter k 2645349099425 ∧
    iter k 587952582418 ≠ iter k 5291573241761 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3893
