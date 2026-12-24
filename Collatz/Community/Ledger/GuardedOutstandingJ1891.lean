set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1891.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1891, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1891 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1891.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1891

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










/-- Cell 0 at j = 1891: u = 0 + 1891*2 = 3782, B = 2178514, arrivals 80/118. -/
theorem cell0_arrivals :
    iter 80 2178514 = 1 ∧ iter 118 19606625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2178514 ↔ P 19606625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2178514 = iter 117 19606625 := by
  decide +kernel
/-- Cell 1 at j = 1891: u = 1 + 1891*4 = 7565, B = 4357522, arrivals 203/84. -/
theorem cell1_arrivals :
    iter 203 4357522 = 1 ∧ iter 84 39217697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4357522 ↔ P 39217697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4357522 ≠ iter k 39217697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1891: u = 7 + 1891*8 = 15135, B = 8717842, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 8717842 = 1 ∧ iter 139 78460577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8717842 ↔ P 78460577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 5690. -/
theorem cell2_meet : iter 93 8717842 = iter 93 78460577 := by
  decide +kernel
/-- Cell 3 at j = 1891: u = 11 + 1891*16 = 30267, B = 17433874, arrivals 121/148. -/
theorem cell3_arrivals :
    iter 121 17433874 = 1 ∧ iter 148 156904865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17433874 ↔ P 156904865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17433874 ≠ iter k 156904865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1891: u = 19 + 1891*32 = 60531, B = 34865938, arrivals 141/122. -/
theorem cell4_arrivals :
    iter 141 34865938 = 1 ∧ iter 122 313793441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34865938 ↔ P 313793441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34865938 ≠ iter k 313793441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1891: u = 3 + 1891*64 = 121027, B = 69711634, arrivals 161/161. -/
theorem cell5_arrivals :
    iter 161 69711634 = 1 ∧ iter 161 627404705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69711634 ↔ P 627404705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 294761. -/
theorem cell5_meet : iter 38 69711634 = iter 38 627404705 := by
  decide +kernel
/-- Cell 6 at j = 1891: u = 99 + 1891*128 = 242147, B = 139476754, arrivals 124/162. -/
theorem cell6_arrivals :
    iter 124 139476754 = 1 ∧ iter 162 1255290785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139476754 ↔ P 1255290785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 139476754 = iter 161 1255290785 := by
  decide +kernel
/-- Cell 7 at j = 1891: u = 35 + 1891*256 = 484131, B = 278859538, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 278859538 = 1 ∧ iter 79 2509735841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278859538 ↔ P 2509735841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 93269. -/
theorem cell7_meet : iter 48 278859538 = iter 48 2509735841 := by
  decide +kernel
/-- Cell 8 at j = 1891: u = 419 + 1891*512 = 968611, B = 557920018, arrivals 145/126. -/
theorem cell8_arrivals :
    iter 145 557920018 = 1 ∧ iter 126 5021280161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557920018 ↔ P 5021280161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 557920018 ≠ iter k 5021280161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1891: u = 675 + 1891*1024 = 1937059, B = 1115746066, arrivals 138/184. -/
theorem cell9_arrivals :
    iter 138 1115746066 = 1 ∧ iter 184 10041714593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115746066 ↔ P 10041714593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1115746066 = iter 183 10041714593 := by
  decide +kernel
/-- Cell 10 at j = 1891: u = 163 + 1891*2048 = 3872931, B = 2230808338, arrivals 128/155. -/
theorem cell10_arrivals :
    iter 128 2230808338 = 1 ∧ iter 155 20077275041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2230808338 ↔ P 20077275041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2230808338 ≠ iter k 20077275041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1891: u = 1187 + 1891*4096 = 7746723, B = 4462112530, arrivals 94/232. -/
theorem cell11_arrivals :
    iter 94 4462112530 = 1 ∧ iter 232 40159012769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4462112530 ↔ P 40159012769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 231, value 2. -/
theorem cell11_meet : iter 231 4462112530 = iter 231 40159012769 := by
  decide +kernel
/-- Cell 12 at j = 1891: u = 7331 + 1891*8192 = 15498403, B = 8927080210, arrivals 187/149. -/
theorem cell12_arrivals :
    iter 187 8927080210 = 1 ∧ iter 149 80343721889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8927080210 ↔ P 80343721889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8927080210 = iter 186 80343721889 := by
  decide +kernel
/-- Cell 13 at j = 1891: u = 3235 + 1891*16384 = 30985379, B = 17847578386, arrivals 215/226. -/
theorem cell13_arrivals :
    iter 215 17847578386 = 1 ∧ iter 226 160628205473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17847578386 ↔ P 160628205473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17847578386 ≠ iter k 160628205473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1891: u = 11427 + 1891*32768 = 61975715, B = 35698011922, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 35698011922 = 1 ∧ iter 216 321282107297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35698011922 ↔ P 321282107297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 15919589. -/
theorem cell14_meet : iter 46 35698011922 = iter 46 321282107297 := by
  decide +kernel
/-- Cell 16 at j = 1891: u = 27811 + 1891*131072 = 247884963, B = 142781738770, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 142781738770 = 1 ∧ iter 172 1285035648929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142781738770 ↔ P 1285035648929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 424012934. -/
theorem cell16_meet : iter 29 142781738770 = iter 29 1285035648929 := by
  decide +kernel
/-- Cell 17 at j = 1891: u = 224419 + 1891*262144 = 495938723, B = 285660704530, arrivals 238/173. -/
theorem cell17_arrivals :
    iter 238 285660704530 = 1 ∧ iter 173 2570946340769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285660704530 ↔ P 2570946340769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 285660704530 ≠ iter k 2570946340769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1891: u = 93347 + 1891*524288 = 991521955, B = 571116646162, arrivals 101/299. -/
theorem cell18_arrivals :
    iter 101 571116646162 = 1 ∧ iter 299 5140049815457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571116646162 ↔ P 5140049815457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 298, value 2. -/
theorem cell18_meet : iter 298 571116646162 = iter 298 5140049815457 := by
  decide +kernel
/-- Cell 28 at j = 1891: u = 409824419 + 1891*452984832 = 857004141731, B = 493634385637138, arrivals 141/168. -/
theorem cell28_arrivals :
    iter 141 493634385637138 = 1 ∧ iter 168 4442709470734241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493634385637138 ↔ P 4442709470734241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 493634385637138 ≠ iter k 4442709470734241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1891: [1, 3, 4, 8, 10, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4357522 ≠ iter k 39217697 ∧
    iter k 17433874 ≠ iter k 156904865 ∧
    iter k 34865938 ≠ iter k 313793441 ∧
    iter k 557920018 ≠ iter k 5021280161 ∧
    iter k 2230808338 ≠ iter k 20077275041 ∧
    iter k 17847578386 ≠ iter k 160628205473 ∧
    iter k 285660704530 ≠ iter k 2570946340769 ∧
    iter k 493634385637138 ≠ iter k 4442709470734241 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1891
