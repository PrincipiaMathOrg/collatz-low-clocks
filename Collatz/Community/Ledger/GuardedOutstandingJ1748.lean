set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1748.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1748, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1748 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1748.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1748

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










/-- Cell 0 at j = 1748: u = 0 + 1748*2 = 3496, B = 2013778, arrivals 64/140. -/
theorem cell0_arrivals :
    iter 64 2013778 = 1 ∧ iter 140 18124001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2013778 ↔ P 18124001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 2013778 = iter 139 18124001 := by
  decide +kernel
/-- Cell 1 at j = 1748: u = 1 + 1748*4 = 6993, B = 4028050, arrivals 122/103. -/
theorem cell1_arrivals :
    iter 122 4028050 = 1 ∧ iter 103 36252449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4028050 ↔ P 36252449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4028050 ≠ iter k 36252449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1748: u = 7 + 1748*8 = 13991, B = 8058898, arrivals 66/169. -/
theorem cell2_arrivals :
    iter 66 8058898 = 1 ∧ iter 169 72530081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8058898 ↔ P 72530081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8058898 ≠ iter k 72530081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1748: u = 11 + 1748*16 = 27979, B = 16115986, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 16115986 = 1 ∧ iter 151 145043873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16115986 ↔ P 145043873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 4139687. -/
theorem cell3_meet : iter 40 16115986 = iter 40 145043873 := by
  decide +kernel
/-- Cell 4 at j = 1748: u = 19 + 1748*32 = 55955, B = 32230162, arrivals 68/152. -/
theorem cell4_arrivals :
    iter 68 32230162 = 1 ∧ iter 152 290071457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32230162 ↔ P 290071457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 32230162 = iter 151 290071457 := by
  decide +kernel
/-- Cell 5 at j = 1748: u = 3 + 1748*64 = 111875, B = 64440082, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 64440082 = 1 ∧ iter 107 579960737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64440082 ↔ P 579960737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 86, value 821. -/
theorem cell5_meet : iter 86 64440082 = iter 86 579960737 := by
  decide +kernel
/-- Cell 6 at j = 1748: u = 99 + 1748*128 = 223843, B = 128933650, arrivals 173/173. -/
theorem cell6_arrivals :
    iter 173 128933650 = 1 ∧ iter 173 1160402849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128933650 ↔ P 1160402849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 20. -/
theorem cell6_meet : iter 167 128933650 = iter 167 1160402849 := by
  decide +kernel
/-- Cell 7 at j = 1748: u = 35 + 1748*256 = 447523, B = 257773330, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 257773330 = 1 ∧ iter 147 2319959969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257773330 ↔ P 2319959969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25806440. -/
theorem cell7_meet : iter 16 257773330 = iter 16 2319959969 := by
  decide +kernel
/-- Cell 8 at j = 1748: u = 419 + 1748*512 = 895395, B = 515747602, arrivals 221/213. -/
theorem cell8_arrivals :
    iter 221 515747602 = 1 ∧ iter 213 4641728417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515747602 ↔ P 4641728417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 220, value 2. -/
theorem cell8_meet : iter 220 515747602 = iter 220 4641728417 := by
  decide +kernel
/-- Cell 9 at j = 1748: u = 675 + 1748*1024 = 1790627, B = 1031401234, arrivals 100/138. -/
theorem cell9_arrivals :
    iter 100 1031401234 = 1 ∧ iter 138 9282611105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031401234 ↔ P 9282611105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1031401234 = iter 137 9282611105 := by
  decide +kernel
/-- Cell 10 at j = 1748: u = 163 + 1748*2048 = 3580067, B = 2062118674, arrivals 150/242. -/
theorem cell10_arrivals :
    iter 150 2062118674 = 1 ∧ iter 242 18559068065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2062118674 ↔ P 18559068065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 241, value 2. -/
theorem cell10_meet : iter 241 2062118674 = iter 241 18559068065 := by
  decide +kernel
/-- Cell 11 at j = 1748: u = 1187 + 1748*4096 = 7160995, B = 4124733202, arrivals 102/151. -/
theorem cell11_arrivals :
    iter 102 4124733202 = 1 ∧ iter 151 37122598817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4124733202 ↔ P 37122598817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4124733202 ≠ iter k 37122598817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1748: u = 7331 + 1748*8192 = 14326947, B = 8252321554, arrivals 76/225. -/
theorem cell12_arrivals :
    iter 76 8252321554 = 1 ∧ iter 225 74270893985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8252321554 ↔ P 74270893985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8252321554 ≠ iter k 74270893985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1748: u = 3235 + 1748*16384 = 28642467, B = 16498061074, arrivals 115/180. -/
theorem cell13_arrivals :
    iter 115 16498061074 = 1 ∧ iter 180 148482549665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16498061074 ↔ P 148482549665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16498061074 ≠ iter k 148482549665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1748: u = 11427 + 1748*32768 = 57289891, B = 32998977298, arrivals 108/143. -/
theorem cell14_arrivals :
    iter 108 32998977298 = 1 ∧ iter 143 296990795681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32998977298 ↔ P 296990795681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32998977298 ≠ iter k 296990795681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1748: u = 27811 + 1748*131072 = 229141667, B = 131985600274, arrivals 183/110. -/
theorem cell16_arrivals :
    iter 183 131985600274 = 1 ∧ iter 110 1187870402465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131985600274 ↔ P 1187870402465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 131985600274 ≠ iter k 1187870402465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1748: u = 224419 + 1748*262144 = 458452131, B = 264068427538, arrivals 249/268. -/
theorem cell17_arrivals :
    iter 249 264068427538 = 1 ∧ iter 268 2376615847841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264068427538 ↔ P 2376615847841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 264068427538 ≠ iter k 2376615847841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1748: u = 93347 + 1748*524288 = 916548771, B = 527932092178, arrivals 185/223. -/
theorem cell18_arrivals :
    iter 185 527932092178 = 1 ∧ iter 223 4751388829601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527932092178 ↔ P 4751388829601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 527932092178 = iter 222 4751388829601 := by
  decide +kernel
/-- Cell 28 at j = 1748: u = 409824419 + 1748*452984832 = 792227310755, B = 456322930994962, arrivals 236/274. -/
theorem cell28_arrivals :
    iter 236 456322930994962 = 1 ∧ iter 274 4106906378954657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456322930994962 ↔ P 4106906378954657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 273, value 2. -/
theorem cell28_meet : iter 273 456322930994962 = iter 273 4106906378954657 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1748: [1, 2, 11, 12, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4028050 ≠ iter k 36252449 ∧
    iter k 8058898 ≠ iter k 72530081 ∧
    iter k 4124733202 ≠ iter k 37122598817 ∧
    iter k 8252321554 ≠ iter k 74270893985 ∧
    iter k 16498061074 ≠ iter k 148482549665 ∧
    iter k 32998977298 ≠ iter k 296990795681 ∧
    iter k 131985600274 ≠ iter k 1187870402465 ∧
    iter k 264068427538 ≠ iter k 2376615847841 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1748
