set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2642.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2642, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2642 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2642.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2642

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










/-- Cell 0 at j = 2642: u = 0 + 2642*2 = 5284, B = 3043666, arrivals 166/90. -/
theorem cell0_arrivals :
    iter 166 3043666 = 1 ∧ iter 90 27392993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3043666 ↔ P 27392993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 3043666 = iter 165 27392993 := by
  decide +kernel
/-- Cell 1 at j = 2642: u = 1 + 2642*4 = 10569, B = 6087826, arrivals 270/148. -/
theorem cell1_arrivals :
    iter 270 6087826 = 1 ∧ iter 148 54790433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6087826 ↔ P 54790433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 269, value 2. -/
theorem cell1_meet : iter 269 6087826 = iter 269 54790433 := by
  decide +kernel
/-- Cell 2 at j = 2642: u = 7 + 2642*8 = 21143, B = 12178450, arrivals 76/214. -/
theorem cell2_arrivals :
    iter 76 12178450 = 1 ∧ iter 214 109606049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12178450 ↔ P 109606049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12178450 = iter 213 109606049 := by
  decide +kernel
/-- Cell 3 at j = 2642: u = 11 + 2642*16 = 42283, B = 24355090, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 24355090 = 1 ∧ iter 112 219195809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24355090 ↔ P 219195809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 68654. -/
theorem cell3_meet : iter 37 24355090 = iter 37 219195809 := by
  decide +kernel
/-- Cell 4 at j = 2642: u = 19 + 2642*32 = 84563, B = 48708370, arrivals 51/151. -/
theorem cell4_arrivals :
    iter 51 48708370 = 1 ∧ iter 151 438375329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48708370 ↔ P 438375329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48708370 = iter 150 438375329 := by
  decide +kernel
/-- Cell 5 at j = 2642: u = 3 + 2642*64 = 169091, B = 97396498, arrivals 171/87. -/
theorem cell5_arrivals :
    iter 171 97396498 = 1 ∧ iter 87 876568481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97396498 ↔ P 876568481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 97396498 = iter 170 876568481 := by
  decide +kernel
/-- Cell 6 at j = 2642: u = 99 + 2642*128 = 338275, B = 194846482, arrivals 164/134. -/
theorem cell6_arrivals :
    iter 164 194846482 = 1 ∧ iter 134 1753618337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194846482 ↔ P 1753618337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 194846482 = iter 163 1753618337 := by
  decide +kernel
/-- Cell 7 at j = 2642: u = 35 + 2642*256 = 676387, B = 389598994, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 389598994 = 1 ∧ iter 173 3506390945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389598994 ↔ P 3506390945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 51, value 1319357. -/
theorem cell7_meet : iter 51 389598994 = iter 51 3506390945 := by
  decide +kernel
/-- Cell 8 at j = 2642: u = 419 + 2642*512 = 1353123, B = 779398930, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 779398930 = 1 ∧ iter 193 7014590369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779398930 ↔ P 7014590369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 131672081. -/
theorem cell8_meet : iter 20 779398930 = iter 20 7014590369 := by
  decide +kernel
/-- Cell 9 at j = 2642: u = 675 + 2642*1024 = 2706083, B = 1558703890, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1558703890 = 1 ∧ iter 137 14028335009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1558703890 ↔ P 14028335009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 166637432. -/
theorem cell9_meet : iter 27 1558703890 = iter 27 14028335009 := by
  decide +kernel
/-- Cell 10 at j = 2642: u = 163 + 2642*2048 = 5410979, B = 3116723986, arrivals 195/325. -/
theorem cell10_arrivals :
    iter 195 3116723986 = 1 ∧ iter 325 28050515873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3116723986 ↔ P 28050515873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 324, value 2. -/
theorem cell10_meet : iter 324 3116723986 = iter 324 28050515873 := by
  decide +kernel
/-- Cell 11 at j = 2642: u = 1187 + 2642*4096 = 10822819, B = 6233943826, arrivals 123/101. -/
theorem cell11_arrivals :
    iter 123 6233943826 = 1 ∧ iter 101 56105494433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6233943826 ↔ P 56105494433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 2. -/
theorem cell11_meet : iter 122 6233943826 = iter 122 56105494433 := by
  decide +kernel
/-- Cell 12 at j = 2642: u = 7331 + 2642*8192 = 21650595, B = 12470742802, arrivals 86/124. -/
theorem cell12_arrivals :
    iter 86 12470742802 = 1 ∧ iter 124 112236685217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12470742802 ↔ P 112236685217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 2. -/
theorem cell12_meet : iter 123 12470742802 = iter 123 112236685217 := by
  decide +kernel
/-- Cell 13 at j = 2642: u = 3235 + 2642*16384 = 43289763, B = 24934903570, arrivals 198/187. -/
theorem cell13_arrivals :
    iter 198 24934903570 = 1 ∧ iter 187 224414132129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24934903570 ↔ P 224414132129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24934903570 ≠ iter k 224414132129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2642: u = 11427 + 2642*32768 = 86584483, B = 49872662290, arrivals 188/126. -/
theorem cell14_arrivals :
    iter 188 49872662290 = 1 ∧ iter 126 448853960609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49872662290 ↔ P 448853960609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 49872662290 = iter 187 448853960609 := by
  decide +kernel
/-- Cell 16 at j = 2642: u = 27811 + 2642*131072 = 346320035, B = 199480340242, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 199480340242 = 1 ∧ iter 201 1795323062177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199480340242 ↔ P 1795323062177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 166609235. -/
theorem cell16_meet : iter 34 199480340242 = iter 34 1795323062177 := by
  decide +kernel
/-- Cell 17 at j = 2642: u = 224419 + 2642*262144 = 692808867, B = 399057907474, arrivals 159/286. -/
theorem cell17_arrivals :
    iter 159 399057907474 = 1 ∧ iter 286 3591521167265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399057907474 ↔ P 3591521167265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 399057907474 ≠ iter k 3591521167265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2642: u = 93347 + 2642*524288 = 1385262243, B = 797911052050, arrivals 249/249. -/
theorem cell18_arrivals :
    iter 249 797911052050 = 1 ∧ iter 249 7181199468449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797911052050 ↔ P 7181199468449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 1623080045. -/
theorem cell18_meet : iter 66 797911052050 = iter 66 7181199468449 := by
  decide +kernel
/-- Cell 28 at j = 2642: u = 409824419 + 2642*452984832 = 1197195750563, B = 689584752324370, arrivals 189/165. -/
theorem cell28_arrivals :
    iter 189 689584752324370 = 1 ∧ iter 165 6206262770919329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689584752324370 ↔ P 6206262770919329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 188, value 2. -/
theorem cell28_meet : iter 188 689584752324370 = iter 188 6206262770919329 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2642: [13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24934903570 ≠ iter k 224414132129 ∧
    iter k 399057907474 ≠ iter k 3591521167265 :=
  ⟨cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2642
