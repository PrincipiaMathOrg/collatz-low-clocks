set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4152.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4152, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4152 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4152.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4152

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










/-- Cell 0 at j = 4152: u = 0 + 4152*2 = 8304, B = 4783186, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4783186 = 1 ∧ iter 127 43048673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4783186 ↔ P 43048673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 19658396. -/
theorem cell0_meet : iter 36 4783186 = iter 36 43048673 := by
  decide +kernel
/-- Cell 1 at j = 4152: u = 1 + 4152*4 = 16609, B = 9566866, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9566866 = 1 ∧ iter 90 86101793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9566866 ↔ P 86101793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 2424350. -/
theorem cell1_meet : iter 21 9566866 = iter 21 86101793 := by
  decide +kernel
/-- Cell 2 at j = 4152: u = 7 + 4152*8 = 33223, B = 19136530, arrivals 53/324. -/
theorem cell2_arrivals :
    iter 53 19136530 = 1 ∧ iter 324 172228769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19136530 ↔ P 172228769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19136530 ≠ iter k 172228769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4152: u = 11 + 4152*16 = 66443, B = 38271250, arrivals 157/138. -/
theorem cell3_arrivals :
    iter 157 38271250 = 1 ∧ iter 138 344441249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38271250 ↔ P 344441249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38271250 ≠ iter k 344441249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4152: u = 19 + 4152*32 = 132883, B = 76540690, arrivals 131/104. -/
theorem cell4_arrivals :
    iter 131 76540690 = 1 ∧ iter 104 688866209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76540690 ↔ P 688866209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76540690 ≠ iter k 688866209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4152: u = 3 + 4152*64 = 265731, B = 153061138, arrivals 281/159. -/
theorem cell5_arrivals :
    iter 281 153061138 = 1 ∧ iter 159 1377550241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153061138 ↔ P 1377550241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 280, value 2. -/
theorem cell5_meet : iter 280 153061138 = iter 280 1377550241 := by
  decide +kernel
/-- Cell 6 at j = 4152: u = 99 + 4152*128 = 531555, B = 306175762, arrivals 141/160. -/
theorem cell6_arrivals :
    iter 141 306175762 = 1 ∧ iter 160 2755581857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306175762 ↔ P 2755581857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 306175762 ≠ iter k 2755581857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4152: u = 35 + 4152*256 = 1062947, B = 612257554, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 612257554 = 1 ∧ iter 104 5510317985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612257554 ↔ P 5510317985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61294889. -/
theorem cell7_meet : iter 16 612257554 = iter 16 5510317985 := by
  decide +kernel
/-- Cell 8 at j = 4152: u = 419 + 4152*512 = 2126243, B = 1224716050, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1224716050 = 1 ∧ iter 108 11022444449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224716050 ↔ P 11022444449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 91957421. -/
theorem cell8_meet : iter 18 1224716050 = iter 18 11022444449 := by
  decide +kernel
/-- Cell 9 at j = 4152: u = 675 + 4152*1024 = 4252323, B = 2449338130, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2449338130 = 1 ∧ iter 144 22044043169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2449338130 ↔ P 22044043169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 11651060. -/
theorem cell9_meet : iter 41 2449338130 = iter 41 22044043169 := by
  decide +kernel
/-- Cell 10 at j = 4152: u = 163 + 4152*2048 = 8503459, B = 4897992466, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 4897992466 = 1 ∧ iter 145 44081932193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4897992466 ↔ P 44081932193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 249365. -/
theorem cell10_meet : iter 84 4897992466 = iter 84 44081932193 := by
  decide +kernel
/-- Cell 11 at j = 4152: u = 1187 + 4152*4096 = 17007779, B = 9796480786, arrivals 138/111. -/
theorem cell11_arrivals :
    iter 138 9796480786 = 1 ∧ iter 111 88168327073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9796480786 ↔ P 88168327073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9796480786 ≠ iter k 88168327073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4152: u = 7331 + 4152*8192 = 34020515, B = 19595816722, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 19595816722 = 1 ∧ iter 139 176362350497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19595816722 ↔ P 176362350497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 74909. -/
theorem cell12_meet : iter 102 19595816722 = iter 102 176362350497 := by
  decide +kernel
/-- Cell 13 at j = 4152: u = 3235 + 4152*16384 = 68029603, B = 39185051410, arrivals 178/186. -/
theorem cell13_arrivals :
    iter 178 39185051410 = 1 ∧ iter 186 352665462689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39185051410 ↔ P 352665462689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 39185051410 = iter 185 352665462689 := by
  decide +kernel
/-- Cell 14 at j = 4152: u = 11427 + 4152*32768 = 136064163, B = 78372957970, arrivals 168/111. -/
theorem cell14_arrivals :
    iter 168 78372957970 = 1 ∧ iter 111 705356621729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78372957970 ↔ P 705356621729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78372957970 ≠ iter k 705356621729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4152: u = 27811 + 4152*131072 = 544238755, B = 313481522962, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 313481522962 = 1 ∧ iter 151 2821333706657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313481522962 ↔ P 2821333706657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 196368662. -/
theorem cell16_meet : iter 36 313481522962 = iter 36 2821333706657 := by
  decide +kernel
/-- Cell 17 at j = 4152: u = 224419 + 4152*262144 = 1088646307, B = 627060272914, arrivals 247/166. -/
theorem cell17_arrivals :
    iter 247 627060272914 = 1 ∧ iter 166 5643542456225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627060272914 ↔ P 5643542456225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 627060272914 ≠ iter k 5643542456225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4152: u = 93347 + 4152*524288 = 2176937123, B = 1253915782930, arrivals 164/275. -/
theorem cell18_arrivals :
    iter 164 1253915782930 = 1 ∧ iter 275 11285242046369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253915782930 ↔ P 11285242046369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1253915782930 ≠ iter k 11285242046369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4152: u = 409824419 + 4152*452984832 = 1881202846883, B = 1083572839804690, arrivals 172/272. -/
theorem cell28_arrivals :
    iter 172 1083572839804690 = 1 ∧ iter 272 9752155558242209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083572839804690 ↔ P 9752155558242209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1083572839804690 = iter 271 9752155558242209 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4152: [2, 3, 4, 6, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19136530 ≠ iter k 172228769 ∧
    iter k 38271250 ≠ iter k 344441249 ∧
    iter k 76540690 ≠ iter k 688866209 ∧
    iter k 306175762 ≠ iter k 2755581857 ∧
    iter k 9796480786 ≠ iter k 88168327073 ∧
    iter k 78372957970 ≠ iter k 705356621729 ∧
    iter k 627060272914 ≠ iter k 5643542456225 ∧
    iter k 1253915782930 ≠ iter k 11285242046369 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4152
