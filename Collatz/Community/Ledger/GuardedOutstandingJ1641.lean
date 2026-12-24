set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1641.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1641, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1641 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1641.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1641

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










/-- Cell 0 at j = 1641: u = 0 + 1641*2 = 3282, B = 1890514, arrivals 113/113. -/
theorem cell0_arrivals :
    iter 113 1890514 = 1 ∧ iter 113 17014625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1890514 ↔ P 17014625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 359309. -/
theorem cell0_meet : iter 23 1890514 = iter 23 17014625 := by
  decide +kernel
/-- Cell 1 at j = 1641: u = 1 + 1641*4 = 6565, B = 3781522, arrivals 76/160. -/
theorem cell1_arrivals :
    iter 76 3781522 = 1 ∧ iter 160 34033697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3781522 ↔ P 34033697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 159, value 2. -/
theorem cell1_meet : iter 159 3781522 = iter 159 34033697 := by
  decide +kernel
/-- Cell 2 at j = 1641: u = 7 + 1641*8 = 13135, B = 7565842, arrivals 77/161. -/
theorem cell2_arrivals :
    iter 77 7565842 = 1 ∧ iter 161 68092577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7565842 ↔ P 68092577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 7565842 = iter 160 68092577 := by
  decide +kernel
/-- Cell 3 at j = 1641: u = 11 + 1641*16 = 26267, B = 15129874, arrivals 162/189. -/
theorem cell3_arrivals :
    iter 162 15129874 = 1 ∧ iter 189 136168865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15129874 ↔ P 136168865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15129874 ≠ iter k 136168865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1641: u = 19 + 1641*32 = 52531, B = 30257938, arrivals 220/136. -/
theorem cell4_arrivals :
    iter 220 30257938 = 1 ∧ iter 136 272321441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30257938 ↔ P 272321441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 219, value 2. -/
theorem cell4_meet : iter 219 30257938 = iter 219 272321441 := by
  decide +kernel
/-- Cell 5 at j = 1641: u = 3 + 1641*64 = 105027, B = 60495634, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 60495634 = 1 ∧ iter 110 544460705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60495634 ↔ P 544460705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 9701174. -/
theorem cell5_meet : iter 28 60495634 = iter 28 544460705 := by
  decide +kernel
/-- Cell 6 at j = 1641: u = 99 + 1641*128 = 210147, B = 121044754, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 121044754 = 1 ∧ iter 146 1089402785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121044754 ↔ P 1089402785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 155287388. -/
theorem cell6_meet : iter 25 121044754 = iter 25 1089402785 := by
  decide +kernel
/-- Cell 7 at j = 1641: u = 35 + 1641*256 = 420131, B = 241995538, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 241995538 = 1 ∧ iter 166 2177959841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241995538 ↔ P 2177959841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 36340319. -/
theorem cell7_meet : iter 17 241995538 = iter 17 2177959841 := by
  decide +kernel
/-- Cell 8 at j = 1641: u = 419 + 1641*512 = 840611, B = 484192018, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 484192018 = 1 ∧ iter 186 4357728161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484192018 ↔ P 4357728161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 27266555. -/
theorem cell8_meet : iter 20 484192018 = iter 20 4357728161 := by
  decide +kernel
/-- Cell 9 at j = 1641: u = 675 + 1641*1024 = 1681059, B = 968290066, arrivals 149/149. -/
theorem cell9_arrivals :
    iter 149 968290066 = 1 ∧ iter 149 8714610593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968290066 ↔ P 8714610593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 27263909. -/
theorem cell9_meet : iter 21 968290066 = iter 21 8714610593 := by
  decide +kernel
/-- Cell 10 at j = 1641: u = 163 + 1641*2048 = 3360931, B = 1935896338, arrivals 169/188. -/
theorem cell10_arrivals :
    iter 169 1935896338 = 1 ∧ iter 188 17423067041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1935896338 ↔ P 17423067041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1935896338 ≠ iter k 17423067041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1641: u = 1187 + 1641*4096 = 6722723, B = 3872288530, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 3872288530 = 1 ∧ iter 170 34850596769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3872288530 ↔ P 34850596769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 45533. -/
theorem cell11_meet : iter 56 3872288530 = iter 56 34850596769 := by
  decide +kernel
/-- Cell 12 at j = 1641: u = 7331 + 1641*8192 = 13450403, B = 7747432210, arrivals 190/190. -/
theorem cell12_arrivals :
    iter 190 7747432210 = 1 ∧ iter 190 69726889889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7747432210 ↔ P 69726889889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 113, value 1172. -/
theorem cell12_meet : iter 113 7747432210 = iter 113 69726889889 := by
  decide +kernel
/-- Cell 13 at j = 1641: u = 3235 + 1641*16384 = 26889379, B = 15488282386, arrivals 237/237. -/
theorem cell13_arrivals :
    iter 237 15488282386 = 1 ∧ iter 237 139394541473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15488282386 ↔ P 139394541473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 1843955. -/
theorem cell13_meet : iter 59 15488282386 = iter 59 139394541473 := by
  decide +kernel
/-- Cell 14 at j = 1641: u = 11427 + 1641*32768 = 53783715, B = 30979419922, arrivals 173/154. -/
theorem cell14_arrivals :
    iter 173 30979419922 = 1 ∧ iter 154 278814779297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30979419922 ↔ P 278814779297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30979419922 ≠ iter k 278814779297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1641: u = 27811 + 1641*131072 = 215116963, B = 123907370770, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 123907370770 = 1 ∧ iter 118 1115166336929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123907370770 ↔ P 1115166336929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 77, value 41024. -/
theorem cell16_meet : iter 77 123907370770 = iter 77 1115166336929 := by
  decide +kernel
/-- Cell 17 at j = 1641: u = 224419 + 1641*262144 = 430402723, B = 247911968530, arrivals 157/157. -/
theorem cell17_arrivals :
    iter 157 247911968530 = 1 ∧ iter 157 2231207716769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247911968530 ↔ P 2231207716769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 27639191. -/
theorem cell17_meet : iter 48 247911968530 = iter 48 2231207716769 := by
  decide +kernel
/-- Cell 18 at j = 1641: u = 93347 + 1641*524288 = 860449955, B = 495619174162, arrivals 158/172. -/
theorem cell18_arrivals :
    iter 158 495619174162 = 1 ∧ iter 172 4460572567457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495619174162 ↔ P 4460572567457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 495619174162 = iter 171 4460572567457 := by
  decide +kernel
/-- Cell 28 at j = 1641: u = 409824419 + 1641*452984832 = 743757933731, B = 428404569829138, arrivals 193/277. -/
theorem cell28_arrivals :
    iter 193 428404569829138 = 1 ∧ iter 277 3855641128462241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428404569829138 ↔ P 3855641128462241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 428404569829138 = iter 276 3855641128462241 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1641: [3, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15129874 ≠ iter k 136168865 ∧
    iter k 1935896338 ≠ iter k 17423067041 ∧
    iter k 30979419922 ≠ iter k 278814779297 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1641
