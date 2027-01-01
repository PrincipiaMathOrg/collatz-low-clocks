set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2017.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2017, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2017 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2017.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2017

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










/-- Cell 0 at j = 2017: u = 0 + 2017*2 = 4034, B = 2323666, arrivals 72/107. -/
theorem cell0_arrivals :
    iter 72 2323666 = 1 ∧ iter 107 20912993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2323666 ↔ P 20912993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2323666 ≠ iter k 20912993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2017: u = 1 + 2017*4 = 8069, B = 4647826, arrivals 127/73. -/
theorem cell1_arrivals :
    iter 127 4647826 = 1 ∧ iter 73 41830433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4647826 ↔ P 41830433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4647826 = iter 126 41830433 := by
  decide +kernel
/-- Cell 2 at j = 2017: u = 7 + 2017*8 = 16143, B = 9298450, arrivals 109/204. -/
theorem cell2_arrivals :
    iter 109 9298450 = 1 ∧ iter 204 83686049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9298450 ↔ P 83686049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9298450 ≠ iter k 83686049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2017: u = 11 + 2017*16 = 32283, B = 18595090, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 18595090 = 1 ∧ iter 129 167355809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18595090 ↔ P 167355809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 1325306. -/
theorem cell3_meet : iter 26 18595090 = iter 26 167355809 := by
  decide +kernel
/-- Cell 4 at j = 2017: u = 19 + 2017*32 = 64563, B = 37188370, arrivals 111/176. -/
theorem cell4_arrivals :
    iter 111 37188370 = 1 ∧ iter 176 334695329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37188370 ↔ P 334695329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37188370 ≠ iter k 334695329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2017: u = 3 + 2017*64 = 129091, B = 74356498, arrivals 123/112. -/
theorem cell5_arrivals :
    iter 123 74356498 = 1 ∧ iter 112 669208481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74356498 ↔ P 669208481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74356498 ≠ iter k 669208481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2017: u = 99 + 2017*128 = 258275, B = 148766482, arrivals 124/113. -/
theorem cell6_arrivals :
    iter 124 148766482 = 1 ∧ iter 113 1338898337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148766482 ↔ P 1338898337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 148766482 ≠ iter k 1338898337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2017: u = 35 + 2017*256 = 516387, B = 297438994, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 297438994 = 1 ∧ iter 117 2676950945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297438994 ↔ P 2676950945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 44666228. -/
theorem cell7_meet : iter 17 297438994 = iter 17 2676950945 := by
  decide +kernel
/-- Cell 8 at j = 2017: u = 419 + 2017*512 = 1033123, B = 595078930, arrivals 115/80. -/
theorem cell8_arrivals :
    iter 115 595078930 = 1 ∧ iter 80 5355710369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595078930 ↔ P 5355710369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 595078930 ≠ iter k 5355710369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2017: u = 675 + 2017*1024 = 2066083, B = 1190063890, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 1190063890 = 1 ∧ iter 173 10710575009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190063890 ↔ P 10710575009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 75393767. -/
theorem cell9_meet : iter 23 1190063890 = iter 23 10710575009 := by
  decide +kernel
/-- Cell 10 at j = 2017: u = 163 + 2017*2048 = 4130979, B = 2379443986, arrivals 82/182. -/
theorem cell10_arrivals :
    iter 82 2379443986 = 1 ∧ iter 182 21414995873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2379443986 ↔ P 21414995873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 2379443986 = iter 181 21414995873 := by
  decide +kernel
/-- Cell 11 at j = 2017: u = 1187 + 2017*4096 = 8262819, B = 4759383826, arrivals 183/175. -/
theorem cell11_arrivals :
    iter 183 4759383826 = 1 ∧ iter 175 42834454433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4759383826 ↔ P 42834454433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4759383826 = iter 182 42834454433 := by
  decide +kernel
/-- Cell 12 at j = 2017: u = 7331 + 2017*8192 = 16530595, B = 9521622802, arrivals 84/195. -/
theorem cell12_arrivals :
    iter 84 9521622802 = 1 ∧ iter 195 85694605217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9521622802 ↔ P 85694605217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9521622802 ≠ iter k 85694605217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2017: u = 3235 + 2017*16384 = 33049763, B = 19036663570, arrivals 185/139. -/
theorem cell13_arrivals :
    iter 185 19036663570 = 1 ∧ iter 139 171329972129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19036663570 ↔ P 171329972129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 19036663570 = iter 184 171329972129 := by
  decide +kernel
/-- Cell 14 at j = 2017: u = 11427 + 2017*32768 = 66104483, B = 38076182290, arrivals 121/224. -/
theorem cell14_arrivals :
    iter 121 38076182290 = 1 ∧ iter 224 342685640609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38076182290 ↔ P 342685640609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38076182290 ≠ iter k 342685640609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2017: u = 27811 + 2017*131072 = 264400035, B = 152294420242, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 152294420242 = 1 ∧ iter 226 1370649782177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152294420242 ↔ P 1370649782177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 84799190. -/
theorem cell16_meet : iter 33 152294420242 = iter 33 1370649782177 := by
  decide +kernel
/-- Cell 17 at j = 2017: u = 224419 + 2017*262144 = 528968867, B = 304686067474, arrivals 124/124. -/
theorem cell17_arrivals :
    iter 124 304686067474 = 1 ∧ iter 124 2742174607265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304686067474 ↔ P 2742174607265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 38, value 47714771. -/
theorem cell17_meet : iter 38 304686067474 = iter 38 2742174607265 := by
  decide +kernel
/-- Cell 18 at j = 2017: u = 93347 + 2017*524288 = 1057582243, B = 609167372050, arrivals 125/266. -/
theorem cell18_arrivals :
    iter 125 609167372050 = 1 ∧ iter 266 5482506348449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609167372050 ↔ P 5482506348449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 609167372050 ≠ iter k 5482506348449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2017: u = 409824419 + 2017*452984832 = 914080230563, B = 526510212804370, arrivals 130/225. -/
theorem cell28_arrivals :
    iter 130 526510212804370 = 1 ∧ iter 225 4738591915239329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526510212804370 ↔ P 4738591915239329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 526510212804370 ≠ iter k 4738591915239329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2017: [0, 2, 4, 5, 6, 8, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2323666 ≠ iter k 20912993 ∧
    iter k 9298450 ≠ iter k 83686049 ∧
    iter k 37188370 ≠ iter k 334695329 ∧
    iter k 74356498 ≠ iter k 669208481 ∧
    iter k 148766482 ≠ iter k 1338898337 ∧
    iter k 595078930 ≠ iter k 5355710369 ∧
    iter k 9521622802 ≠ iter k 85694605217 ∧
    iter k 38076182290 ≠ iter k 342685640609 ∧
    iter k 609167372050 ≠ iter k 5482506348449 ∧
    iter k 526510212804370 ≠ iter k 4738591915239329 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2017
