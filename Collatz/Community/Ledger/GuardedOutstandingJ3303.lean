set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3303.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3303, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3303 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3303.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3303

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










/-- Cell 0 at j = 3303: u = 0 + 3303*2 = 6606, B = 3805138, arrivals 160/160. -/
theorem cell0_arrivals :
    iter 160 3805138 = 1 ∧ iter 160 34246241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3805138 ↔ P 34246241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 4339190. -/
theorem cell0_meet : iter 22 3805138 = iter 22 34246241 := by
  decide +kernel
/-- Cell 1 at j = 3303: u = 1 + 3303*4 = 13213, B = 7610770, arrivals 58/104. -/
theorem cell1_arrivals :
    iter 58 7610770 = 1 ∧ iter 104 68496929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7610770 ↔ P 68496929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 7610770 = iter 103 68496929 := by
  decide +kernel
/-- Cell 2 at j = 3303: u = 7 + 3303*8 = 26431, B = 15224338, arrivals 73/73. -/
theorem cell2_arrivals :
    iter 73 15224338 = 1 ∧ iter 73 137019041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15224338 ↔ P 137019041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 6446. -/
theorem cell2_meet : iter 54 15224338 = iter 54 137019041 := by
  decide +kernel
/-- Cell 3 at j = 3303: u = 11 + 3303*16 = 52859, B = 30446866, arrivals 74/106. -/
theorem cell3_arrivals :
    iter 74 30446866 = 1 ∧ iter 106 274021793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30446866 ↔ P 274021793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 30446866 = iter 105 274021793 := by
  decide +kernel
/-- Cell 4 at j = 3303: u = 19 + 3303*32 = 105715, B = 60891922, arrivals 164/172. -/
theorem cell4_arrivals :
    iter 164 60891922 = 1 ∧ iter 172 548027297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60891922 ↔ P 548027297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 60891922 = iter 171 548027297 := by
  decide +kernel
/-- Cell 5 at j = 3303: u = 3 + 3303*64 = 211395, B = 121763602, arrivals 76/127. -/
theorem cell5_arrivals :
    iter 76 121763602 = 1 ∧ iter 127 1095872417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121763602 ↔ P 1095872417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121763602 ≠ iter k 1095872417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3303: u = 99 + 3303*128 = 422883, B = 243580690, arrivals 174/166. -/
theorem cell6_arrivals :
    iter 174 243580690 = 1 ∧ iter 166 2192226209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243580690 ↔ P 2192226209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 243580690 = iter 173 2192226209 := by
  decide +kernel
/-- Cell 7 at j = 3303: u = 35 + 3303*256 = 845603, B = 487067410, arrivals 175/110. -/
theorem cell7_arrivals :
    iter 175 487067410 = 1 ∧ iter 110 4383606689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487067410 ↔ P 4383606689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 487067410 ≠ iter k 4383606689 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3303: u = 419 + 3303*512 = 1691555, B = 974335762, arrivals 79/111. -/
theorem cell8_arrivals :
    iter 79 974335762 = 1 ∧ iter 111 8769021857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974335762 ↔ P 8769021857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 2. -/
theorem cell8_meet : iter 110 974335762 = iter 110 8769021857 := by
  decide +kernel
/-- Cell 9 at j = 3303: u = 675 + 3303*1024 = 3382947, B = 1948577554, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1948577554 = 1 ∧ iter 112 17537197985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1948577554 ↔ P 17537197985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 6509936. -/
theorem cell9_meet : iter 32 1948577554 = iter 32 17537197985 := by
  decide +kernel
/-- Cell 10 at j = 3303: u = 163 + 3303*2048 = 6764707, B = 3896471314, arrivals 151/151. -/
theorem cell10_arrivals :
    iter 151 3896471314 = 1 ∧ iter 151 35068241825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3896471314 ↔ P 35068241825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 502139. -/
theorem cell10_meet : iter 89 3896471314 = iter 89 35068241825 := by
  decide +kernel
/-- Cell 11 at j = 3303: u = 1187 + 3303*4096 = 13530275, B = 7793438482, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7793438482 = 1 ∧ iter 171 70140946337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7793438482 ↔ P 70140946337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 58582865. -/
theorem cell11_meet : iter 34 7793438482 = iter 34 70140946337 := by
  decide +kernel
/-- Cell 12 at j = 3303: u = 7331 + 3303*8192 = 27065507, B = 15589732114, arrivals 210/153. -/
theorem cell12_arrivals :
    iter 210 15589732114 = 1 ∧ iter 153 140307589025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15589732114 ↔ P 140307589025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15589732114 ≠ iter k 140307589025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3303: u = 3235 + 3303*16384 = 54119587, B = 31172882194, arrivals 181/211. -/
theorem cell13_arrivals :
    iter 181 31172882194 = 1 ∧ iter 211 280555939745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31172882194 ↔ P 280555939745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 31172882194 = iter 210 280555939745 := by
  decide +kernel
/-- Cell 14 at j = 3303: u = 11427 + 3303*32768 = 108244131, B = 62348619538, arrivals 239/212. -/
theorem cell14_arrivals :
    iter 239 62348619538 = 1 ∧ iter 212 561137575841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62348619538 ↔ P 561137575841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62348619538 ≠ iter k 561137575841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3303: u = 27811 + 3303*131072 = 432958627, B = 249384169234, arrivals 157/176. -/
theorem cell16_arrivals :
    iter 157 249384169234 = 1 ∧ iter 176 2244457523105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249384169234 ↔ P 2244457523105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 249384169234 ≠ iter k 2244457523105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3303: u = 224419 + 3303*262144 = 866086051, B = 498865565458, arrivals 88/120. -/
theorem cell17_arrivals :
    iter 88 498865565458 = 1 ∧ iter 120 4489790089121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498865565458 ↔ P 4489790089121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 2. -/
theorem cell17_meet : iter 119 498865565458 = iter 119 4489790089121 := by
  decide +kernel
/-- Cell 18 at j = 3303: u = 93347 + 3303*524288 = 1731816611, B = 997526368018, arrivals 159/186. -/
theorem cell18_arrivals :
    iter 159 997526368018 = 1 ∧ iter 186 8977737312161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997526368018 ↔ P 8977737312161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 997526368018 ≠ iter k 8977737312161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3303: u = 409824419 + 3303*452984832 = 1496618724515, B = 862052385320722, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 862052385320722 = 1 ∧ iter 267 7758471467886497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862052385320722 ↔ P 7758471467886497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 15412094633. -/
theorem cell28_meet : iter 76 862052385320722 = iter 76 7758471467886497 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3303: [5, 7, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 121763602 ≠ iter k 1095872417 ∧
    iter k 487067410 ≠ iter k 4383606689 ∧
    iter k 15589732114 ≠ iter k 140307589025 ∧
    iter k 62348619538 ≠ iter k 561137575841 ∧
    iter k 249384169234 ≠ iter k 2244457523105 ∧
    iter k 997526368018 ≠ iter k 8977737312161 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3303
