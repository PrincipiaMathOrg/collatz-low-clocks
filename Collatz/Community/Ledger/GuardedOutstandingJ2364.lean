set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2364.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2364, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2364 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2364.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2364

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










/-- Cell 0 at j = 2364: u = 0 + 2364*2 = 4728, B = 2723410, arrivals 104/85. -/
theorem cell0_arrivals :
    iter 104 2723410 = 1 ∧ iter 85 24510689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2723410 ↔ P 24510689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2723410 ≠ iter k 24510689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2364: u = 1 + 2364*4 = 9457, B = 5447314, arrivals 51/113. -/
theorem cell1_arrivals :
    iter 51 5447314 = 1 ∧ iter 113 49025825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5447314 ↔ P 49025825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5447314 = iter 112 49025825 := by
  decide +kernel
/-- Cell 2 at j = 2364: u = 7 + 2364*8 = 18919, B = 10897426, arrivals 114/144. -/
theorem cell2_arrivals :
    iter 114 10897426 = 1 ∧ iter 144 98076833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10897426 ↔ P 98076833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10897426 = iter 143 98076833 := by
  decide +kernel
/-- Cell 3 at j = 2364: u = 11 + 2364*16 = 37835, B = 21793042, arrivals 115/134. -/
theorem cell3_arrivals :
    iter 115 21793042 = 1 ∧ iter 134 196137377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21793042 ↔ P 196137377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21793042 ≠ iter k 196137377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2364: u = 19 + 2364*32 = 75667, B = 43584274, arrivals 81/146. -/
theorem cell4_arrivals :
    iter 81 43584274 = 1 ∧ iter 146 392258465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43584274 ↔ P 392258465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43584274 ≠ iter k 392258465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2364: u = 3 + 2364*64 = 151299, B = 87148306, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 87148306 = 1 ∧ iter 117 784334753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87148306 ↔ P 784334753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 3930536. -/
theorem cell5_meet : iter 33 87148306 = iter 33 784334753 := by
  decide +kernel
/-- Cell 6 at j = 2364: u = 99 + 2364*128 = 302691, B = 174350098, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 174350098 = 1 ∧ iter 129 1569150881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174350098 ↔ P 1569150881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 16568327. -/
theorem cell6_meet : iter 24 174350098 = iter 24 1569150881 := by
  decide +kernel
/-- Cell 7 at j = 2364: u = 35 + 2364*256 = 605219, B = 348606226, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 348606226 = 1 ∧ iter 92 3137456033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348606226 ↔ P 3137456033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34899986. -/
theorem cell7_meet : iter 16 348606226 = iter 16 3137456033 := by
  decide +kernel
/-- Cell 8 at j = 2364: u = 419 + 2364*512 = 1210787, B = 697413394, arrivals 223/223. -/
theorem cell8_arrivals :
    iter 223 697413394 = 1 ∧ iter 223 6276720545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697413394 ↔ P 6276720545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 7363838. -/
theorem cell8_meet : iter 24 697413394 = iter 24 6276720545 := by
  decide +kernel
/-- Cell 9 at j = 2364: u = 675 + 2364*1024 = 2421411, B = 1394732818, arrivals 243/121. -/
theorem cell9_arrivals :
    iter 243 1394732818 = 1 ∧ iter 121 12552595361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1394732818 ↔ P 12552595361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 242, value 2. -/
theorem cell9_meet : iter 242 1394732818 = iter 242 12552595361 := by
  decide +kernel
/-- Cell 10 at j = 2364: u = 163 + 2364*2048 = 4841635, B = 2788781842, arrivals 133/106. -/
theorem cell10_arrivals :
    iter 133 2788781842 = 1 ∧ iter 106 25099036577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2788781842 ↔ P 25099036577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2788781842 ≠ iter k 25099036577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2364: u = 1187 + 2364*4096 = 9684131, B = 5578059538, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5578059538 = 1 ∧ iter 134 50202535841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5578059538 ↔ P 50202535841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 44173145. -/
theorem cell11_meet : iter 26 5578059538 = iter 26 50202535841 := by
  decide +kernel
/-- Cell 12 at j = 2364: u = 7331 + 2364*8192 = 19373219, B = 11158974226, arrivals 200/154. -/
theorem cell12_arrivals :
    iter 200 11158974226 = 1 ∧ iter 154 100430768033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11158974226 ↔ P 100430768033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11158974226 = iter 199 100430768033 := by
  decide +kernel
/-- Cell 13 at j = 2364: u = 3235 + 2364*16384 = 38735011, B = 22311366418, arrivals 144/285. -/
theorem cell13_arrivals :
    iter 144 22311366418 = 1 ∧ iter 285 200802297761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22311366418 ↔ P 200802297761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22311366418 ≠ iter k 200802297761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2364: u = 11427 + 2364*32768 = 77474979, B = 44625587986, arrivals 183/156. -/
theorem cell14_arrivals :
    iter 183 44625587986 = 1 ∧ iter 156 401630291873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44625587986 ↔ P 401630291873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44625587986 ≠ iter k 401630291873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2364: u = 27811 + 2364*131072 = 309882019, B = 178492043026, arrivals 288/128. -/
theorem cell16_arrivals :
    iter 288 178492043026 = 1 ∧ iter 128 1606428387233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178492043026 ↔ P 1606428387233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 287, value 2. -/
theorem cell16_meet : iter 287 178492043026 = iter 287 1606428387233 := by
  decide +kernel
/-- Cell 17 at j = 2364: u = 224419 + 2364*262144 = 619932835, B = 357081313042, arrivals 102/232. -/
theorem cell17_arrivals :
    iter 102 357081313042 = 1 ∧ iter 232 3213731817377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357081313042 ↔ P 3213731817377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 357081313042 = iter 231 3213731817377 := by
  decide +kernel
/-- Cell 18 at j = 2364: u = 93347 + 2364*524288 = 1239510179, B = 713957863186, arrivals 290/290. -/
theorem cell18_arrivals :
    iter 290 713957863186 = 1 ∧ iter 290 6425620768673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713957863186 ↔ P 6425620768673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 477586064. -/
theorem cell18_meet : iter 47 713957863186 = iter 47 6425620768673 := by
  decide +kernel
/-- Cell 28 at j = 2364: u = 409824419 + 2364*452984832 = 1071265967267, B = 617049197145874, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 617049197145874 = 1 ∧ iter 238 5553442774312865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617049197145874 ↔ P 5553442774312865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 366898833920. -/
theorem cell28_meet : iter 44 617049197145874 = iter 44 5553442774312865 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2364: [0, 3, 4, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2723410 ≠ iter k 24510689 ∧
    iter k 21793042 ≠ iter k 196137377 ∧
    iter k 43584274 ≠ iter k 392258465 ∧
    iter k 2788781842 ≠ iter k 25099036577 ∧
    iter k 22311366418 ≠ iter k 200802297761 ∧
    iter k 44625587986 ≠ iter k 401630291873 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2364
