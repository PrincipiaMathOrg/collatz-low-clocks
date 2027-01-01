set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4058.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4058, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4058 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4058.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4058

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










/-- Cell 0 at j = 4058: u = 0 + 4058*2 = 8116, B = 4674898, arrivals 135/119. -/
theorem cell0_arrivals :
    iter 135 4674898 = 1 ∧ iter 119 42074081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4674898 ↔ P 42074081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4674898 = iter 134 42074081 := by
  decide +kernel
/-- Cell 1 at j = 4058: u = 1 + 4058*4 = 16233, B = 9350290, arrivals 120/193. -/
theorem cell1_arrivals :
    iter 120 9350290 = 1 ∧ iter 193 84152609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9350290 ↔ P 84152609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9350290 ≠ iter k 84152609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4058: u = 7 + 4058*8 = 32471, B = 18703378, arrivals 102/137. -/
theorem cell2_arrivals :
    iter 102 18703378 = 1 ∧ iter 137 168330401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18703378 ↔ P 168330401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18703378 ≠ iter k 168330401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4058: u = 11 + 4058*16 = 64939, B = 37404946, arrivals 138/130. -/
theorem cell3_arrivals :
    iter 138 37404946 = 1 ∧ iter 130 336644513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37404946 ↔ P 336644513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 37404946 = iter 137 336644513 := by
  decide +kernel
/-- Cell 4 at j = 4058: u = 19 + 4058*32 = 129875, B = 74808082, arrivals 131/123. -/
theorem cell4_arrivals :
    iter 131 74808082 = 1 ∧ iter 123 673272737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74808082 ↔ P 673272737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 74808082 = iter 130 673272737 := by
  decide +kernel
/-- Cell 5 at j = 4058: u = 3 + 4058*64 = 259715, B = 149595922, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 149595922 = 1 ∧ iter 178 1346363297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149595922 ↔ P 1346363297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 8930. -/
theorem cell5_meet : iter 144 149595922 = iter 144 1346363297 := by
  decide +kernel
/-- Cell 6 at j = 4058: u = 99 + 4058*128 = 519523, B = 299245330, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 299245330 = 1 ∧ iter 125 2693207969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299245330 ↔ P 2693207969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 21327752. -/
theorem cell6_meet : iter 26 299245330 = iter 26 2693207969 := by
  decide +kernel
/-- Cell 7 at j = 4058: u = 35 + 4058*256 = 1038883, B = 598396690, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 598396690 = 1 ∧ iter 153 5385570209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598396690 ↔ P 5385570209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 21324404. -/
theorem cell7_meet : iter 27 598396690 = iter 27 5385570209 := by
  decide +kernel
/-- Cell 8 at j = 4058: u = 419 + 4058*512 = 2078115, B = 1196994322, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 1196994322 = 1 ∧ iter 200 10772948897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196994322 ↔ P 10772948897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 53986457. -/
theorem cell8_meet : iter 33 1196994322 = iter 33 10772948897 := by
  decide +kernel
/-- Cell 9 at j = 4058: u = 675 + 4058*1024 = 4156067, B = 2393894674, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 2393894674 = 1 ∧ iter 112 21545052065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2393894674 ↔ P 21545052065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 285005. -/
theorem cell9_meet : iter 59 2393894674 = iter 59 21545052065 := by
  decide +kernel
/-- Cell 10 at j = 4058: u = 163 + 4058*2048 = 8310947, B = 4787105554, arrivals 183/156. -/
theorem cell10_arrivals :
    iter 183 4787105554 = 1 ∧ iter 156 43083949985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4787105554 ↔ P 43083949985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4787105554 ≠ iter k 43083949985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4058: u = 1187 + 4058*4096 = 16622755, B = 9574706962, arrivals 149/260. -/
theorem cell11_arrivals :
    iter 149 9574706962 = 1 ∧ iter 260 86172362657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9574706962 ↔ P 86172362657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9574706962 ≠ iter k 86172362657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4058: u = 7331 + 4058*8192 = 33250467, B = 19152269074, arrivals 139/166. -/
theorem cell12_arrivals :
    iter 139 19152269074 = 1 ∧ iter 166 172370421665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19152269074 ↔ P 172370421665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19152269074 ≠ iter k 172370421665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4058: u = 3235 + 4058*16384 = 66489507, B = 38297956114, arrivals 186/216. -/
theorem cell13_arrivals :
    iter 186 38297956114 = 1 ∧ iter 216 344681605025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38297956114 ↔ P 344681605025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 38297956114 = iter 215 344681605025 := by
  decide +kernel
/-- Cell 14 at j = 4058: u = 11427 + 4058*32768 = 132983971, B = 76598767378, arrivals 160/225. -/
theorem cell14_arrivals :
    iter 160 76598767378 = 1 ∧ iter 225 689388906401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76598767378 ↔ P 689388906401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76598767378 ≠ iter k 689388906401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4058: u = 27811 + 4058*131072 = 531917987, B = 306384760594, arrivals 151/273. -/
theorem cell16_arrivals :
    iter 151 306384760594 = 1 ∧ iter 273 2757462845345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306384760594 ↔ P 2757462845345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 272, value 2. -/
theorem cell16_meet : iter 272 306384760594 = iter 272 2757462845345 := by
  decide +kernel
/-- Cell 17 at j = 4058: u = 224419 + 4058*262144 = 1064004771, B = 612866748178, arrivals 120/209. -/
theorem cell17_arrivals :
    iter 120 612866748178 = 1 ∧ iter 209 5515800733601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612866748178 ↔ P 5515800733601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 612866748178 ≠ iter k 5515800733601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4058: u = 93347 + 4058*524288 = 2127654051, B = 1225528733458, arrivals 210/229. -/
theorem cell18_arrivals :
    iter 210 1225528733458 = 1 ∧ iter 229 11029758601121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225528733458 ↔ P 11029758601121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1225528733458 ≠ iter k 11029758601121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4058: u = 409824419 + 4058*452984832 = 1838622272675, B = 1059046429060882, arrivals 177/318. -/
theorem cell28_arrivals :
    iter 177 1059046429060882 = 1 ∧ iter 318 9531417861547937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059046429060882 ↔ P 9531417861547937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1059046429060882 ≠ iter k 9531417861547937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4058: [1, 2, 10, 11, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9350290 ≠ iter k 84152609 ∧
    iter k 18703378 ≠ iter k 168330401 ∧
    iter k 4787105554 ≠ iter k 43083949985 ∧
    iter k 9574706962 ≠ iter k 86172362657 ∧
    iter k 19152269074 ≠ iter k 172370421665 ∧
    iter k 76598767378 ≠ iter k 689388906401 ∧
    iter k 612866748178 ≠ iter k 5515800733601 ∧
    iter k 1225528733458 ≠ iter k 11029758601121 ∧
    iter k 1059046429060882 ≠ iter k 9531417861547937 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4058
