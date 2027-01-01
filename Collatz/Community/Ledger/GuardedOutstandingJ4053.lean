set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4053.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4053, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4053 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4053.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4053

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










/-- Cell 0 at j = 4053: u = 0 + 4053*2 = 8106, B = 4669138, arrivals 89/184. -/
theorem cell0_arrivals :
    iter 89 4669138 = 1 ∧ iter 184 42022241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4669138 ↔ P 42022241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4669138 ≠ iter k 42022241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4053: u = 1 + 4053*4 = 16213, B = 9338770, arrivals 55/174. -/
theorem cell1_arrivals :
    iter 55 9338770 = 1 ∧ iter 174 84048929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9338770 ↔ P 84048929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9338770 ≠ iter k 84048929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4053: u = 7 + 4053*8 = 32431, B = 18680338, arrivals 140/167. -/
theorem cell2_arrivals :
    iter 140 18680338 = 1 ∧ iter 167 168123041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18680338 ↔ P 168123041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18680338 ≠ iter k 168123041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4053: u = 11 + 4053*16 = 64859, B = 37358866, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 37358866 = 1 ∧ iter 168 336229793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37358866 ↔ P 336229793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 2366786. -/
theorem cell3_meet : iter 23 37358866 = iter 23 336229793 := by
  decide +kernel
/-- Cell 4 at j = 4053: u = 19 + 4053*32 = 129715, B = 74715922, arrivals 139/93. -/
theorem cell4_arrivals :
    iter 139 74715922 = 1 ∧ iter 93 672443297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74715922 ↔ P 672443297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 74715922 = iter 138 672443297 := by
  decide +kernel
/-- Cell 5 at j = 4053: u = 3 + 4053*64 = 259395, B = 149411602, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 149411602 = 1 ∧ iter 178 1344704417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149411602 ↔ P 1344704417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 4264346. -/
theorem cell5_meet : iter 40 149411602 = iter 40 1344704417 := by
  decide +kernel
/-- Cell 6 at j = 4053: u = 99 + 4053*128 = 518883, B = 298876690, arrivals 95/109. -/
theorem cell6_arrivals :
    iter 95 298876690 = 1 ∧ iter 109 2689890209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298876690 ↔ P 2689890209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 108, value 2. -/
theorem cell6_meet : iter 108 298876690 = iter 108 2689890209 := by
  decide +kernel
/-- Cell 7 at j = 4053: u = 35 + 4053*256 = 1037603, B = 597659410, arrivals 180/142. -/
theorem cell7_arrivals :
    iter 180 597659410 = 1 ∧ iter 142 5378934689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597659410 ↔ P 5378934689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 597659410 = iter 179 5378934689 := by
  decide +kernel
/-- Cell 8 at j = 4053: u = 419 + 4053*512 = 2075555, B = 1195519762, arrivals 143/135. -/
theorem cell8_arrivals :
    iter 143 1195519762 = 1 ∧ iter 135 10759677857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195519762 ↔ P 10759677857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 1195519762 = iter 142 10759677857 := by
  decide +kernel
/-- Cell 9 at j = 4053: u = 675 + 4053*1024 = 4150947, B = 2390945554, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2390945554 = 1 ∧ iter 136 21518509985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2390945554 ↔ P 21518509985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 50490956. -/
theorem cell9_meet : iter 23 2390945554 = iter 23 21518509985 := by
  decide +kernel
/-- Cell 10 at j = 4053: u = 163 + 4053*2048 = 8300707, B = 4781207314, arrivals 194/194. -/
theorem cell10_arrivals :
    iter 194 4781207314 = 1 ∧ iter 194 43030865825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4781207314 ↔ P 43030865825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 9107606. -/
theorem cell10_meet : iter 55 4781207314 = iter 55 43030865825 := by
  decide +kernel
/-- Cell 11 at j = 4053: u = 1187 + 4053*4096 = 16602275, B = 9562910482, arrivals 184/176. -/
theorem cell11_arrivals :
    iter 184 9562910482 = 1 ∧ iter 176 86066194337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9562910482 ↔ P 86066194337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9562910482 = iter 183 86066194337 := by
  decide +kernel
/-- Cell 12 at j = 4053: u = 7331 + 4053*8192 = 33209507, B = 19128676114, arrivals 150/115. -/
theorem cell12_arrivals :
    iter 150 19128676114 = 1 ∧ iter 115 172158085025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19128676114 ↔ P 172158085025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19128676114 ≠ iter k 172158085025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4053: u = 3235 + 4053*16384 = 66407587, B = 38250770194, arrivals 178/216. -/
theorem cell13_arrivals :
    iter 178 38250770194 = 1 ∧ iter 216 344256931745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38250770194 ↔ P 344256931745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 38250770194 = iter 215 344256931745 := by
  decide +kernel
/-- Cell 14 at j = 4053: u = 11427 + 4053*32768 = 132820131, B = 76504395538, arrivals 201/187. -/
theorem cell14_arrivals :
    iter 201 76504395538 = 1 ∧ iter 187 688539559841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76504395538 ↔ P 688539559841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 76504395538 = iter 200 688539559841 := by
  decide +kernel
/-- Cell 16 at j = 4053: u = 27811 + 4053*131072 = 531262627, B = 306007273234, arrivals 124/203. -/
theorem cell16_arrivals :
    iter 124 306007273234 = 1 ∧ iter 203 2754065459105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306007273234 ↔ P 2754065459105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 306007273234 ≠ iter k 2754065459105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4053: u = 224419 + 4053*262144 = 1062694051, B = 612111773458, arrivals 120/220. -/
theorem cell17_arrivals :
    iter 120 612111773458 = 1 ∧ iter 220 5509005961121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612111773458 ↔ P 5509005961121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 612111773458 = iter 219 5509005961121 := by
  decide +kernel
/-- Cell 18 at j = 4053: u = 93347 + 4053*524288 = 2125032611, B = 1224018784018, arrivals 229/221. -/
theorem cell18_arrivals :
    iter 229 1224018784018 = 1 ∧ iter 221 11016169056161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224018784018 ↔ P 11016169056161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 1224018784018 = iter 228 11016169056161 := by
  decide +kernel
/-- Cell 28 at j = 4053: u = 409824419 + 4053*452984832 = 1836357348515, B = 1057741832744722, arrivals 207/161. -/
theorem cell28_arrivals :
    iter 207 1057741832744722 = 1 ∧ iter 161 9519676494702497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057741832744722 ↔ P 9519676494702497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 1057741832744722 = iter 206 9519676494702497 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4053: [0, 1, 2, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4669138 ≠ iter k 42022241 ∧
    iter k 9338770 ≠ iter k 84048929 ∧
    iter k 18680338 ≠ iter k 168123041 ∧
    iter k 19128676114 ≠ iter k 172158085025 ∧
    iter k 306007273234 ≠ iter k 2754065459105 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4053
