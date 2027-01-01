set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3851.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3851, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3851 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3851.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3851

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










/-- Cell 0 at j = 3851: u = 0 + 3851*2 = 7702, B = 4436434, arrivals 81/95. -/
theorem cell0_arrivals :
    iter 81 4436434 = 1 ∧ iter 95 39927905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4436434 ↔ P 39927905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 4436434 = iter 94 39927905 := by
  decide +kernel
/-- Cell 1 at j = 3851: u = 1 + 3851*4 = 15405, B = 8873362, arrivals 185/158. -/
theorem cell1_arrivals :
    iter 185 8873362 = 1 ∧ iter 158 79860257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8873362 ↔ P 79860257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8873362 ≠ iter k 79860257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3851: u = 7 + 3851*8 = 30815, B = 17749522, arrivals 97/140. -/
theorem cell2_arrivals :
    iter 97 17749522 = 1 ∧ iter 140 159745697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17749522 ↔ P 159745697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17749522 ≠ iter k 159745697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3851: u = 11 + 3851*16 = 61627, B = 35497234, arrivals 122/187. -/
theorem cell3_arrivals :
    iter 122 35497234 = 1 ∧ iter 187 319475105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35497234 ↔ P 319475105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35497234 ≠ iter k 319475105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3851: u = 19 + 3851*32 = 123251, B = 70992658, arrivals 123/115. -/
theorem cell4_arrivals :
    iter 123 70992658 = 1 ∧ iter 115 638933921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70992658 ↔ P 638933921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 70992658 = iter 122 638933921 := by
  decide +kernel
/-- Cell 5 at j = 3851: u = 3 + 3851*64 = 246467, B = 141965074, arrivals 170/235. -/
theorem cell5_arrivals :
    iter 170 141965074 = 1 ∧ iter 235 1277685665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141965074 ↔ P 1277685665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141965074 ≠ iter k 1277685665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3851: u = 99 + 3851*128 = 493027, B = 283983634, arrivals 320/190. -/
theorem cell6_arrivals :
    iter 320 283983634 = 1 ∧ iter 190 2555852705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283983634 ↔ P 2555852705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 319, value 2. -/
theorem cell6_meet : iter 319 283983634 = iter 319 2555852705 := by
  decide +kernel
/-- Cell 7 at j = 3851: u = 35 + 3851*256 = 985891, B = 567873298, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 567873298 = 1 ∧ iter 164 5110859681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567873298 ↔ P 5110859681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 78, value 22844. -/
theorem cell7_meet : iter 78 567873298 = iter 78 5110859681 := by
  decide +kernel
/-- Cell 8 at j = 3851: u = 419 + 3851*512 = 1972131, B = 1135947538, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1135947538 = 1 ∧ iter 173 10223527841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135947538 ↔ P 10223527841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 101, value 8687. -/
theorem cell8_meet : iter 101 1135947538 = iter 101 10223527841 := by
  decide +kernel
/-- Cell 9 at j = 3851: u = 675 + 3851*1024 = 3944099, B = 2271801106, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2271801106 = 1 ∧ iter 120 20446209953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2271801106 ↔ P 20446209953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 6403880. -/
theorem cell9_meet : iter 37 2271801106 = iter 37 20446209953 := by
  decide +kernel
/-- Cell 10 at j = 3851: u = 163 + 3851*2048 = 7887011, B = 4542918418, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4542918418 = 1 ∧ iter 167 40886265761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4542918418 ↔ P 40886265761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 2711. -/
theorem cell10_meet : iter 92 4542918418 = iter 92 40886265761 := by
  decide +kernel
/-- Cell 11 at j = 3851: u = 1187 + 3851*4096 = 15774883, B = 9086332690, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 9086332690 = 1 ∧ iter 168 81776994209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9086332690 ↔ P 81776994209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 12981251. -/
theorem cell11_meet : iter 57 9086332690 = iter 57 81776994209 := by
  decide +kernel
/-- Cell 12 at j = 3851: u = 7331 + 3851*8192 = 31554723, B = 18175520530, arrivals 215/150. -/
theorem cell12_arrivals :
    iter 215 18175520530 = 1 ∧ iter 150 163579684769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18175520530 ↔ P 163579684769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18175520530 ≠ iter k 163579684769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3851: u = 3235 + 3851*16384 = 63098019, B = 36344459026, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 36344459026 = 1 ∧ iter 178 327100131233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36344459026 ↔ P 327100131233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 10805249. -/
theorem cell13_meet : iter 45 36344459026 = iter 45 327100131233 := by
  decide +kernel
/-- Cell 14 at j = 3851: u = 11427 + 3851*32768 = 126200995, B = 72691773202, arrivals 179/244. -/
theorem cell14_arrivals :
    iter 179 72691773202 = 1 ∧ iter 244 654225958817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72691773202 ↔ P 654225958817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72691773202 ≠ iter k 654225958817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3851: u = 27811 + 3851*131072 = 504786083, B = 290756783890, arrivals 211/127. -/
theorem cell16_arrivals :
    iter 211 290756783890 = 1 ∧ iter 127 2616811055009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290756783890 ↔ P 2616811055009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 290756783890 = iter 210 2616811055009 := by
  decide +kernel
/-- Cell 17 at j = 3851: u = 224419 + 3851*262144 = 1009740963, B = 581610794770, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 581610794770 = 1 ∧ iter 182 5234497152929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581610794770 ↔ P 5234497152929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 11. -/
theorem cell17_meet : iter 172 581610794770 = iter 172 5234497152929 := by
  decide +kernel
/-- Cell 18 at j = 3851: u = 93347 + 3851*524288 = 2019126435, B = 1163016826642, arrivals 118/164. -/
theorem cell18_arrivals :
    iter 118 1163016826642 = 1 ∧ iter 164 10467151439777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163016826642 ↔ P 10467151439777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1163016826642 = iter 163 10467151439777 := by
  decide +kernel
/-- Cell 28 at j = 3851: u = 409824419 + 3851*452984832 = 1744854412451, B = 1005036141571858, arrivals 264/234. -/
theorem cell28_arrivals :
    iter 264 1005036141571858 = 1 ∧ iter 234 9045325274146721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005036141571858 ↔ P 9045325274146721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 1005036141571858 = iter 263 9045325274146721 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3851: [1, 2, 3, 5, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8873362 ≠ iter k 79860257 ∧
    iter k 17749522 ≠ iter k 159745697 ∧
    iter k 35497234 ≠ iter k 319475105 ∧
    iter k 141965074 ≠ iter k 1277685665 ∧
    iter k 18175520530 ≠ iter k 163579684769 ∧
    iter k 72691773202 ≠ iter k 654225958817 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3851
