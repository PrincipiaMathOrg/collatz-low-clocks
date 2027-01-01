set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 835.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 835, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 835 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 835.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ835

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










/-- Cell 0 at j = 835: u = 0 + 835*2 = 1670, B = 962002, arrivals 50/101. -/
theorem cell0_arrivals :
    iter 50 962002 = 1 ∧ iter 101 8658017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962002 ↔ P 8658017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 962002 ≠ iter k 8658017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 835: u = 1 + 835*4 = 3341, B = 1924498, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 1924498 = 1 ∧ iter 140 17320481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1924498 ↔ P 17320481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 43400. -/
theorem cell1_meet : iter 34 1924498 = iter 34 17320481 := by
  decide +kernel
/-- Cell 2 at j = 835: u = 7 + 835*8 = 6687, B = 3851794, arrivals 168/168. -/
theorem cell2_arrivals :
    iter 168 3851794 = 1 ∧ iter 168 34666145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3851794 ↔ P 34666145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 23510. -/
theorem cell2_meet : iter 66 3851794 = iter 66 34666145 := by
  decide +kernel
/-- Cell 3 at j = 835: u = 11 + 835*16 = 13371, B = 7701778, arrivals 169/169. -/
theorem cell3_arrivals :
    iter 169 7701778 = 1 ∧ iter 169 69316001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7701778 ↔ P 69316001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 178454. -/
theorem cell3_meet : iter 72 7701778 = iter 72 69316001 := by
  decide +kernel
/-- Cell 4 at j = 835: u = 19 + 835*32 = 26739, B = 15401746, arrivals 116/108. -/
theorem cell4_arrivals :
    iter 116 15401746 = 1 ∧ iter 108 138615713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15401746 ↔ P 138615713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 15401746 = iter 115 138615713 := by
  decide +kernel
/-- Cell 5 at j = 835: u = 3 + 835*64 = 53443, B = 30783250, arrivals 144/139. -/
theorem cell5_arrivals :
    iter 144 30783250 = 1 ∧ iter 139 277049249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30783250 ↔ P 277049249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30783250 ≠ iter k 277049249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 835: u = 99 + 835*128 = 106979, B = 61619986, arrivals 126/110. -/
theorem cell6_arrivals :
    iter 126 61619986 = 1 ∧ iter 110 554579873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61619986 ↔ P 554579873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 61619986 = iter 125 554579873 := by
  decide +kernel
/-- Cell 7 at j = 835: u = 35 + 835*256 = 213795, B = 123146002, arrivals 141/127. -/
theorem cell7_arrivals :
    iter 141 123146002 = 1 ∧ iter 127 1108314017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123146002 ↔ P 1108314017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 140, value 2. -/
theorem cell7_meet : iter 140 123146002 = iter 140 1108314017 := by
  decide +kernel
/-- Cell 8 at j = 835: u = 419 + 835*512 = 427939, B = 246492946, arrivals 147/174. -/
theorem cell8_arrivals :
    iter 147 246492946 = 1 ∧ iter 174 2218436513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246492946 ↔ P 2218436513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 246492946 ≠ iter k 2218436513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 835: u = 675 + 835*1024 = 855715, B = 492891922, arrivals 59/113. -/
theorem cell9_arrivals :
    iter 59 492891922 = 1 ∧ iter 113 4436027297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492891922 ↔ P 4436027297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 492891922 = iter 112 4436027297 := by
  decide +kernel
/-- Cell 10 at j = 835: u = 163 + 835*2048 = 1710243, B = 985100050, arrivals 241/241. -/
theorem cell10_arrivals :
    iter 241 985100050 = 1 ∧ iter 241 8865900449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985100050 ↔ P 8865900449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 17791937. -/
theorem cell10_meet : iter 47 985100050 = iter 47 8865900449 := by
  decide +kernel
/-- Cell 11 at j = 835: u = 1187 + 835*4096 = 3421347, B = 1970695954, arrivals 93/161. -/
theorem cell11_arrivals :
    iter 93 1970695954 = 1 ∧ iter 161 17736263585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1970695954 ↔ P 17736263585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 1970695954 = iter 160 17736263585 := by
  decide +kernel
/-- Cell 12 at j = 835: u = 7331 + 835*8192 = 6847651, B = 3944247058, arrivals 178/170. -/
theorem cell12_arrivals :
    iter 178 3944247058 = 1 ∧ iter 170 35498223521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3944247058 ↔ P 35498223521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 3944247058 = iter 177 35498223521 := by
  decide +kernel
/-- Cell 13 at j = 835: u = 3235 + 835*16384 = 13683875, B = 7881912082, arrivals 179/255. -/
theorem cell13_arrivals :
    iter 179 7881912082 = 1 ∧ iter 255 70937208737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7881912082 ↔ P 70937208737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 254, value 2. -/
theorem cell13_meet : iter 254 7881912082 = iter 254 70937208737 := by
  decide +kernel
/-- Cell 14 at j = 835: u = 11427 + 835*32768 = 27372707, B = 15766679314, arrivals 134/180. -/
theorem cell14_arrivals :
    iter 134 15766679314 = 1 ∧ iter 180 141900113825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15766679314 ↔ P 141900113825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 15766679314 = iter 179 141900113825 := by
  decide +kernel
/-- Cell 16 at j = 835: u = 27811 + 835*131072 = 109472931, B = 63056408338, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 63056408338 = 1 ∧ iter 155 567507675041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63056408338 ↔ P 567507675041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 260372. -/
theorem cell16_meet : iter 48 63056408338 = iter 48 567507675041 := by
  decide +kernel
/-- Cell 17 at j = 835: u = 224419 + 835*262144 = 219114659, B = 126210043666, arrivals 183/151. -/
theorem cell17_arrivals :
    iter 183 126210043666 = 1 ∧ iter 151 1135890392993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126210043666 ↔ P 1135890392993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 126210043666 = iter 182 1135890392993 := by
  decide +kernel
/-- Cell 18 at j = 835: u = 93347 + 835*524288 = 437873827, B = 252215324434, arrivals 176/157. -/
theorem cell18_arrivals :
    iter 176 252215324434 = 1 ∧ iter 157 2269937919905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252215324434 ↔ P 2269937919905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 252215324434 ≠ iter k 2269937919905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 835: u = 409824419 + 835*452984832 = 378652159139, B = 218103643664146, arrivals 173/257. -/
theorem cell28_arrivals :
    iter 173 218103643664146 = 1 ∧ iter 257 1962932792977313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218103643664146 ↔ P 1962932792977313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 218103643664146 = iter 256 1962932792977313 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 835: [0, 5, 8, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 962002 ≠ iter k 8658017 ∧
    iter k 30783250 ≠ iter k 277049249 ∧
    iter k 246492946 ≠ iter k 2218436513 ∧
    iter k 252215324434 ≠ iter k 2269937919905 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ835
