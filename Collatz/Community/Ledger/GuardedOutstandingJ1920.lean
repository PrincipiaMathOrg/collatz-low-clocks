set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1920.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1920, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1920 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1920.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1920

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










/-- Cell 0 at j = 1920: u = 0 + 1920*2 = 3840, B = 2211922, arrivals 156/221. -/
theorem cell0_arrivals :
    iter 156 2211922 = 1 ∧ iter 221 19907297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2211922 ↔ P 19907297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2211922 ≠ iter k 19907297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1920: u = 1 + 1920*4 = 7681, B = 4424338, arrivals 138/157. -/
theorem cell1_arrivals :
    iter 138 4424338 = 1 ∧ iter 157 39819041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4424338 ↔ P 39819041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4424338 ≠ iter k 39819041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1920: u = 7 + 1920*8 = 15367, B = 8851474, arrivals 74/120. -/
theorem cell2_arrivals :
    iter 74 8851474 = 1 ∧ iter 120 79663265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8851474 ↔ P 79663265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 8851474 = iter 119 79663265 := by
  decide +kernel
/-- Cell 3 at j = 1920: u = 11 + 1920*16 = 30731, B = 17701138, arrivals 181/167. -/
theorem cell3_arrivals :
    iter 181 17701138 = 1 ∧ iter 167 159310241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17701138 ↔ P 159310241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 17701138 = iter 180 159310241 := by
  decide +kernel
/-- Cell 4 at j = 1920: u = 19 + 1920*32 = 61459, B = 35400466, arrivals 57/160. -/
theorem cell4_arrivals :
    iter 57 35400466 = 1 ∧ iter 160 318604193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35400466 ↔ P 318604193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35400466 ≠ iter k 318604193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1920: u = 3 + 1920*64 = 122883, B = 70780690, arrivals 161/161. -/
theorem cell5_arrivals :
    iter 161 70780690 = 1 ∧ iter 161 637026209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70780690 ↔ P 637026209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 182. -/
theorem cell5_meet : iter 101 70780690 = iter 101 637026209 := by
  decide +kernel
/-- Cell 6 at j = 1920: u = 99 + 1920*128 = 245859, B = 141614866, arrivals 170/135. -/
theorem cell6_arrivals :
    iter 170 141614866 = 1 ∧ iter 135 1274533793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141614866 ↔ P 1274533793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 141614866 ≠ iter k 1274533793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1920: u = 35 + 1920*256 = 491555, B = 283135762, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 283135762 = 1 ∧ iter 133 2548221857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283135762 ↔ P 2548221857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28345547. -/
theorem cell7_meet : iter 16 283135762 = iter 16 2548221857 := by
  decide +kernel
/-- Cell 8 at j = 1920: u = 419 + 1920*512 = 983459, B = 566472466, arrivals 80/80. -/
theorem cell8_arrivals :
    iter 80 566472466 = 1 ∧ iter 80 5098252193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566472466 ↔ P 5098252193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 42533408. -/
theorem cell8_meet : iter 18 566472466 = iter 18 5098252193 := by
  decide +kernel
/-- Cell 9 at j = 1920: u = 675 + 1920*1024 = 1966755, B = 1132850962, arrivals 62/222. -/
theorem cell9_arrivals :
    iter 62 1132850962 = 1 ∧ iter 222 10195658657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132850962 ↔ P 10195658657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 1132850962 = iter 221 10195658657 := by
  decide +kernel
/-- Cell 10 at j = 1920: u = 163 + 1920*2048 = 3932323, B = 2265018130, arrivals 174/136. -/
theorem cell10_arrivals :
    iter 174 2265018130 = 1 ∧ iter 136 20385163169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2265018130 ↔ P 20385163169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2265018130 = iter 173 20385163169 := by
  decide +kernel
/-- Cell 11 at j = 1920: u = 1187 + 1920*4096 = 7865507, B = 4530532114, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4530532114 = 1 ∧ iter 167 40774789025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4530532114 ↔ P 40774789025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 22475. -/
theorem cell11_meet : iter 62 4530532114 = iter 62 40774789025 := by
  decide +kernel
/-- Cell 12 at j = 1920: u = 7331 + 1920*8192 = 15735971, B = 9063919378, arrivals 106/106. -/
theorem cell12_arrivals :
    iter 106 9063919378 = 1 ∧ iter 106 81575274401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9063919378 ↔ P 81575274401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 4790603. -/
theorem cell12_meet : iter 41 9063919378 = iter 41 81575274401 := by
  decide +kernel
/-- Cell 13 at j = 1920: u = 3235 + 1920*16384 = 31460515, B = 18121256722, arrivals 234/139. -/
theorem cell13_arrivals :
    iter 234 18121256722 = 1 ∧ iter 139 163091310497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18121256722 ↔ P 163091310497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18121256722 ≠ iter k 163091310497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1920: u = 11427 + 1920*32768 = 62925987, B = 36245368594, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 36245368594 = 1 ∧ iter 216 326208317345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36245368594 ↔ P 326208317345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 1704764. -/
theorem cell14_meet : iter 54 36245368594 = iter 54 326208317345 := by
  decide +kernel
/-- Cell 16 at j = 1920: u = 27811 + 1920*131072 = 251686051, B = 144971165458, arrivals 237/237. -/
theorem cell16_arrivals :
    iter 237 144971165458 = 1 ∧ iter 237 1304740489121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144971165458 ↔ P 1304740489121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 107, value 155864. -/
theorem cell16_meet : iter 107 144971165458 = iter 107 1304740489121 := by
  decide +kernel
/-- Cell 17 at j = 1920: u = 224419 + 1920*262144 = 503540899, B = 290039557906, arrivals 173/143. -/
theorem cell17_arrivals :
    iter 173 290039557906 = 1 ∧ iter 143 2610356021153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290039557906 ↔ P 2610356021153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 290039557906 = iter 172 2610356021153 := by
  decide +kernel
/-- Cell 18 at j = 1920: u = 93347 + 1920*524288 = 1006726307, B = 579874352914, arrivals 239/220. -/
theorem cell18_arrivals :
    iter 239 579874352914 = 1 ∧ iter 220 5218869176225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579874352914 ↔ P 5218869176225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 579874352914 ≠ iter k 5218869176225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1920: u = 409824419 + 1920*452984832 = 870140701859, B = 501201044270866, arrivals 201/236. -/
theorem cell28_arrivals :
    iter 201 501201044270866 = 1 ∧ iter 236 4510809398437793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501201044270866 ↔ P 4510809398437793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 501201044270866 ≠ iter k 4510809398437793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1920: [0, 1, 4, 6, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2211922 ≠ iter k 19907297 ∧
    iter k 4424338 ≠ iter k 39819041 ∧
    iter k 35400466 ≠ iter k 318604193 ∧
    iter k 141614866 ≠ iter k 1274533793 ∧
    iter k 18121256722 ≠ iter k 163091310497 ∧
    iter k 579874352914 ≠ iter k 5218869176225 ∧
    iter k 501201044270866 ≠ iter k 4510809398437793 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1920
