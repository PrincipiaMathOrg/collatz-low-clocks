set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 881.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 881, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 881 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 881.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ881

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










/-- Cell 0 at j = 881: u = 0 + 881*2 = 1762, B = 1014994, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 1014994 = 1 ∧ iter 109 9134945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014994 ↔ P 9134945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 41249. -/
theorem cell0_meet : iter 49 1014994 = iter 49 9134945 := by
  decide +kernel
/-- Cell 1 at j = 881: u = 1 + 881*4 = 3525, B = 2030482, arrivals 59/148. -/
theorem cell1_arrivals :
    iter 59 2030482 = 1 ∧ iter 148 18274337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2030482 ↔ P 18274337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2030482 ≠ iter k 18274337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 881: u = 7 + 881*8 = 7055, B = 4063762, arrivals 130/60. -/
theorem cell2_arrivals :
    iter 130 4063762 = 1 ∧ iter 60 36573857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4063762 ↔ P 36573857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 4063762 = iter 129 36573857 := by
  decide +kernel
/-- Cell 3 at j = 881: u = 11 + 881*16 = 14107, B = 8125714, arrivals 66/66. -/
theorem cell3_arrivals :
    iter 66 8125714 = 1 ∧ iter 66 73131425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8125714 ↔ P 73131425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 13574. -/
theorem cell3_meet : iter 33 8125714 = iter 33 73131425 := by
  decide +kernel
/-- Cell 4 at j = 881: u = 19 + 881*32 = 28211, B = 16249618, arrivals 170/170. -/
theorem cell4_arrivals :
    iter 170 16249618 = 1 ∧ iter 170 146246561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16249618 ↔ P 146246561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 5565368. -/
theorem cell4_meet : iter 38 16249618 = iter 38 146246561 := by
  decide +kernel
/-- Cell 5 at j = 881: u = 3 + 881*64 = 56387, B = 32478994, arrivals 152/160. -/
theorem cell5_arrivals :
    iter 152 32478994 = 1 ∧ iter 160 292310945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32478994 ↔ P 292310945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 32478994 = iter 159 292310945 := by
  decide +kernel
/-- Cell 6 at j = 881: u = 99 + 881*128 = 112867, B = 65011474, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 65011474 = 1 ∧ iter 164 585103265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65011474 ↔ P 585103265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 5864258. -/
theorem cell6_meet : iter 32 65011474 = iter 32 585103265 := by
  decide +kernel
/-- Cell 7 at j = 881: u = 35 + 881*256 = 225571, B = 129928978, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 129928978 = 1 ∧ iter 116 1169360801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129928978 ↔ P 1169360801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 19511354. -/
theorem cell7_meet : iter 17 129928978 = iter 17 1169360801 := by
  decide +kernel
/-- Cell 8 at j = 881: u = 419 + 881*512 = 451491, B = 260058898, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 260058898 = 1 ∧ iter 155 2340530081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260058898 ↔ P 2340530081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 21967247. -/
theorem cell8_meet : iter 21 260058898 = iter 21 2340530081 := by
  decide +kernel
/-- Cell 9 at j = 881: u = 675 + 881*1024 = 902819, B = 520023826, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 520023826 = 1 ∧ iter 175 4680214433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520023826 ↔ P 4680214433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 21963278. -/
theorem cell9_meet : iter 22 520023826 = iter 22 4680214433 := by
  decide +kernel
/-- Cell 10 at j = 881: u = 163 + 881*2048 = 1804451, B = 1039363858, arrivals 157/103. -/
theorem cell10_arrivals :
    iter 157 1039363858 = 1 ∧ iter 103 9354274721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039363858 ↔ P 9354274721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 1039363858 = iter 156 9354274721 := by
  decide +kernel
/-- Cell 11 at j = 881: u = 1187 + 881*4096 = 3609763, B = 2079223570, arrivals 139/158. -/
theorem cell11_arrivals :
    iter 139 2079223570 = 1 ∧ iter 158 18713012129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2079223570 ↔ P 18713012129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2079223570 ≠ iter k 18713012129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 881: u = 7331 + 881*8192 = 7224483, B = 4161302290, arrivals 140/178. -/
theorem cell12_arrivals :
    iter 140 4161302290 = 1 ∧ iter 178 37451720609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4161302290 ↔ P 37451720609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 4161302290 = iter 177 37451720609 := by
  decide +kernel
/-- Cell 13 at j = 881: u = 3235 + 881*16384 = 14437539, B = 8316022546, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 8316022546 = 1 ∧ iter 141 74844202913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8316022546 ↔ P 74844202913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 53463341. -/
theorem cell13_meet : iter 58 8316022546 = iter 58 74844202913 := by
  decide +kernel
/-- Cell 14 at j = 881: u = 11427 + 881*32768 = 28880035, B = 16634900242, arrivals 207/142. -/
theorem cell14_arrivals :
    iter 207 16634900242 = 1 ∧ iter 142 149714102177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16634900242 ↔ P 149714102177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16634900242 ≠ iter k 149714102177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 881: u = 27811 + 881*131072 = 115502243, B = 66529292050, arrivals 171/201. -/
theorem cell16_arrivals :
    iter 171 66529292050 = 1 ∧ iter 201 598763628449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66529292050 ↔ P 598763628449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 66529292050 = iter 200 598763628449 := by
  decide +kernel
/-- Cell 17 at j = 881: u = 224419 + 881*262144 = 231173283, B = 133155811090, arrivals 164/164. -/
theorem cell17_arrivals :
    iter 164 133155811090 = 1 ∧ iter 164 1198402299809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133155811090 ↔ P 1198402299809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 776. -/
theorem cell17_meet : iter 86 133155811090 = iter 86 1198402299809 := by
  decide +kernel
/-- Cell 18 at j = 881: u = 93347 + 881*524288 = 461991075, B = 266106859282, arrivals 184/165. -/
theorem cell18_arrivals :
    iter 184 266106859282 = 1 ∧ iter 165 2394961733537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266106859282 ↔ P 2394961733537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 266106859282 ≠ iter k 2394961733537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 881: u = 409824419 + 881*452984832 = 399489461411, B = 230105929772818, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 230105929772818 = 1 ∧ iter 189 2070953367955361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230105929772818 ↔ P 2070953367955361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 36035292431. -/
theorem cell28_meet : iter 38 230105929772818 = iter 38 2070953367955361 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 881: [1, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2030482 ≠ iter k 18274337 ∧
    iter k 2079223570 ≠ iter k 18713012129 ∧
    iter k 16634900242 ≠ iter k 149714102177 ∧
    iter k 266106859282 ≠ iter k 2394961733537 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ881
