set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 775.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 775, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 775 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 775.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ775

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










/-- Cell 0 at j = 775: u = 0 + 775*2 = 1550, B = 892882, arrivals 169/93. -/
theorem cell0_arrivals :
    iter 169 892882 = 1 ∧ iter 93 8035937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892882 ↔ P 8035937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 892882 = iter 168 8035937 := by
  decide +kernel
/-- Cell 1 at j = 775: u = 1 + 775*4 = 3101, B = 1786258, arrivals 94/51. -/
theorem cell1_arrivals :
    iter 94 1786258 = 1 ∧ iter 51 16076321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1786258 ↔ P 16076321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1786258 ≠ iter k 16076321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 775: u = 7 + 775*8 = 6207, B = 3575314, arrivals 117/114. -/
theorem cell2_arrivals :
    iter 117 3575314 = 1 ∧ iter 114 32177825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3575314 ↔ P 32177825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3575314 ≠ iter k 32177825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 775: u = 11 + 775*16 = 12411, B = 7148818, arrivals 99/96. -/
theorem cell3_arrivals :
    iter 99 7148818 = 1 ∧ iter 96 64339361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7148818 ↔ P 64339361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7148818 ≠ iter k 64339361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 775: u = 19 + 775*32 = 24819, B = 14295826, arrivals 100/219. -/
theorem cell4_arrivals :
    iter 100 14295826 = 1 ∧ iter 219 128662433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14295826 ↔ P 128662433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14295826 ≠ iter k 128662433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 775: u = 3 + 775*64 = 49603, B = 28571410, arrivals 174/117. -/
theorem cell5_arrivals :
    iter 174 28571410 = 1 ∧ iter 117 257142689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28571410 ↔ P 257142689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28571410 ≠ iter k 257142689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 775: u = 99 + 775*128 = 99299, B = 57196306, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 57196306 = 1 ∧ iter 156 514766753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57196306 ↔ P 514766753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 38. -/
theorem cell6_meet : iter 141 57196306 = iter 141 514766753 := by
  decide +kernel
/-- Cell 7 at j = 775: u = 35 + 775*256 = 198435, B = 114298642, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 114298642 = 1 ∧ iter 176 1028687777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114298642 ↔ P 1028687777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 8146271. -/
theorem cell7_meet : iter 26 114298642 = iter 26 1028687777 := by
  decide +kernel
/-- Cell 8 at j = 775: u = 419 + 775*512 = 397219, B = 228798226, arrivals 123/101. -/
theorem cell8_arrivals :
    iter 123 228798226 = 1 ∧ iter 101 2059184033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228798226 ↔ P 2059184033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 228798226 = iter 122 2059184033 := by
  decide +kernel
/-- Cell 9 at j = 775: u = 675 + 775*1024 = 794275, B = 457502482, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 457502482 = 1 ∧ iter 105 4117522337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457502482 ↔ P 4117522337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 6113819. -/
theorem cell9_meet : iter 30 457502482 = iter 30 4117522337 := by
  decide +kernel
/-- Cell 10 at j = 775: u = 163 + 775*2048 = 1587363, B = 914321170, arrivals 114/179. -/
theorem cell10_arrivals :
    iter 114 914321170 = 1 ∧ iter 179 8228890529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914321170 ↔ P 8228890529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 914321170 ≠ iter k 8228890529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 775: u = 1187 + 775*4096 = 3175587, B = 1829138194, arrivals 161/199. -/
theorem cell11_arrivals :
    iter 161 1829138194 = 1 ∧ iter 199 16462243745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1829138194 ↔ P 16462243745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 1829138194 = iter 198 16462243745 := by
  decide +kernel
/-- Cell 12 at j = 775: u = 7331 + 775*8192 = 6356131, B = 3661131538, arrivals 116/181. -/
theorem cell12_arrivals :
    iter 116 3661131538 = 1 ∧ iter 181 32950183841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3661131538 ↔ P 32950183841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3661131538 ≠ iter k 32950183841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 775: u = 3235 + 775*16384 = 12700835, B = 7315681042, arrivals 144/182. -/
theorem cell13_arrivals :
    iter 144 7315681042 = 1 ∧ iter 182 65841129377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7315681042 ↔ P 65841129377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 7315681042 = iter 181 65841129377 := by
  decide +kernel
/-- Cell 14 at j = 775: u = 11427 + 775*32768 = 25406627, B = 14634217234, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 14634217234 = 1 ∧ iter 126 131707955105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14634217234 ↔ P 131707955105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 46408205. -/
theorem cell14_meet : iter 40 14634217234 = iter 40 131707955105 := by
  decide +kernel
/-- Cell 16 at j = 775: u = 27811 + 775*131072 = 101608611, B = 58526560018, arrivals 158/169. -/
theorem cell16_arrivals :
    iter 158 58526560018 = 1 ∧ iter 169 526739040161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58526560018 ↔ P 526739040161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 58526560018 ≠ iter k 526739040161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 775: u = 224419 + 775*262144 = 203386019, B = 117150347026, arrivals 194/186. -/
theorem cell17_arrivals :
    iter 194 117150347026 = 1 ∧ iter 186 1054353123233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117150347026 ↔ P 1054353123233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 117150347026 = iter 193 1054353123233 := by
  decide +kernel
/-- Cell 18 at j = 775: u = 93347 + 775*524288 = 406416547, B = 234095931154, arrivals 130/160. -/
theorem cell18_arrivals :
    iter 130 234095931154 = 1 ∧ iter 160 2106863380385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234095931154 ↔ P 2106863380385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 234095931154 = iter 159 2106863380385 := by
  decide +kernel
/-- Cell 28 at j = 775: u = 409824419 + 775*452984832 = 351473069219, B = 202448487870226, arrivals 173/276. -/
theorem cell28_arrivals :
    iter 173 202448487870226 = 1 ∧ iter 276 1822036390832033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202448487870226 ↔ P 1822036390832033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 202448487870226 ≠ iter k 1822036390832033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 775: [1, 2, 3, 4, 5, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1786258 ≠ iter k 16076321 ∧
    iter k 3575314 ≠ iter k 32177825 ∧
    iter k 7148818 ≠ iter k 64339361 ∧
    iter k 14295826 ≠ iter k 128662433 ∧
    iter k 28571410 ≠ iter k 257142689 ∧
    iter k 914321170 ≠ iter k 8228890529 ∧
    iter k 3661131538 ≠ iter k 32950183841 ∧
    iter k 58526560018 ≠ iter k 526739040161 ∧
    iter k 202448487870226 ≠ iter k 1822036390832033 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ775
