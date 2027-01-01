set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4168.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4168, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4168 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4168.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4168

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










/-- Cell 0 at j = 4168: u = 0 + 4168*2 = 8336, B = 4801618, arrivals 108/200. -/
theorem cell0_arrivals :
    iter 108 4801618 = 1 ∧ iter 200 43214561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4801618 ↔ P 43214561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 199, value 2. -/
theorem cell0_meet : iter 199 4801618 = iter 199 43214561 := by
  decide +kernel
/-- Cell 1 at j = 4168: u = 1 + 4168*4 = 16673, B = 9603730, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 9603730 = 1 ∧ iter 82 86433569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9603730 ↔ P 86433569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 38027. -/
theorem cell1_meet : iter 27 9603730 = iter 27 86433569 := by
  decide +kernel
/-- Cell 2 at j = 4168: u = 7 + 4168*8 = 33351, B = 19210258, arrivals 129/175. -/
theorem cell2_arrivals :
    iter 129 19210258 = 1 ∧ iter 175 172892321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19210258 ↔ P 172892321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 19210258 = iter 174 172892321 := by
  decide +kernel
/-- Cell 3 at j = 4168: u = 11 + 4168*16 = 66699, B = 38418706, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 38418706 = 1 ∧ iter 138 345768353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38418706 ↔ P 345768353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 1233569. -/
theorem cell3_meet : iter 43 38418706 = iter 43 345768353 := by
  decide +kernel
/-- Cell 4 at j = 4168: u = 19 + 4168*32 = 133395, B = 76835602, arrivals 69/139. -/
theorem cell4_arrivals :
    iter 69 76835602 = 1 ∧ iter 139 691520417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76835602 ↔ P 691520417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 76835602 = iter 138 691520417 := by
  decide +kernel
/-- Cell 5 at j = 4168: u = 3 + 4168*64 = 266755, B = 153650962, arrivals 186/121. -/
theorem cell5_arrivals :
    iter 186 153650962 = 1 ∧ iter 121 1382858657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153650962 ↔ P 1382858657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 153650962 ≠ iter k 1382858657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4168: u = 99 + 4168*128 = 533603, B = 307355410, arrivals 76/122. -/
theorem cell6_arrivals :
    iter 76 307355410 = 1 ∧ iter 122 2766198689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307355410 ↔ P 2766198689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 307355410 = iter 121 2766198689 := by
  decide +kernel
/-- Cell 7 at j = 4168: u = 35 + 4168*256 = 1067043, B = 614616850, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 614616850 = 1 ∧ iter 156 5531551649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614616850 ↔ P 5531551649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61531085. -/
theorem cell7_meet : iter 16 614616850 = iter 16 5531551649 := by
  decide +kernel
/-- Cell 8 at j = 4168: u = 419 + 4168*512 = 2134435, B = 1229434642, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1229434642 = 1 ∧ iter 135 11064911777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229434642 ↔ P 11064911777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 92311715. -/
theorem cell8_meet : iter 18 1229434642 = iter 18 11064911777 := by
  decide +kernel
/-- Cell 9 at j = 4168: u = 675 + 4168*1024 = 4268707, B = 2458775314, arrivals 158/144. -/
theorem cell9_arrivals :
    iter 158 2458775314 = 1 ∧ iter 144 22128977825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2458775314 ↔ P 22128977825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2458775314 = iter 157 22128977825 := by
  decide +kernel
/-- Cell 10 at j = 4168: u = 163 + 4168*2048 = 8536227, B = 4916866834, arrivals 126/267. -/
theorem cell10_arrivals :
    iter 126 4916866834 = 1 ∧ iter 267 44251801505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4916866834 ↔ P 44251801505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4916866834 ≠ iter k 44251801505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4168: u = 1187 + 4168*4096 = 17073315, B = 9834229522, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 9834229522 = 1 ∧ iter 146 88508065697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9834229522 ↔ P 88508065697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 4106855. -/
theorem cell11_meet : iter 35 9834229522 = iter 35 88508065697 := by
  decide +kernel
/-- Cell 12 at j = 4168: u = 7331 + 4168*8192 = 34151587, B = 19671314194, arrivals 147/193. -/
theorem cell12_arrivals :
    iter 147 19671314194 = 1 ∧ iter 193 177041827745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19671314194 ↔ P 177041827745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 19671314194 = iter 192 177041827745 := by
  decide +kernel
/-- Cell 13 at j = 4168: u = 3235 + 4168*16384 = 68291747, B = 39336046354, arrivals 110/232. -/
theorem cell13_arrivals :
    iter 110 39336046354 = 1 ∧ iter 232 354024417185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39336046354 ↔ P 354024417185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 231, value 2. -/
theorem cell13_meet : iter 231 39336046354 = iter 231 354024417185 := by
  decide +kernel
/-- Cell 14 at j = 4168: u = 11427 + 4168*32768 = 136588451, B = 78674947858, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 78674947858 = 1 ∧ iter 114 708074530721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78674947858 ↔ P 708074530721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 233637689. -/
theorem cell14_meet : iter 29 78674947858 = iter 29 708074530721 := by
  decide +kernel
/-- Cell 16 at j = 4168: u = 27811 + 4168*131072 = 546335907, B = 314689482514, arrivals 197/151. -/
theorem cell16_arrivals :
    iter 197 314689482514 = 1 ∧ iter 151 2832205342625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314689482514 ↔ P 2832205342625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 314689482514 = iter 196 2832205342625 := by
  decide +kernel
/-- Cell 17 at j = 4168: u = 224419 + 4168*262144 = 1092840611, B = 629476192018, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 629476192018 = 1 ∧ iter 182 5665285728161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629476192018 ↔ P 5665285728161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 121, value 30113. -/
theorem cell17_meet : iter 121 629476192018 = iter 121 5665285728161 := by
  decide +kernel
/-- Cell 18 at j = 4168: u = 93347 + 4168*524288 = 2185325731, B = 1258747621138, arrivals 115/115. -/
theorem cell18_arrivals :
    iter 115 1258747621138 = 1 ∧ iter 115 11328728590241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258747621138 ↔ P 11328728590241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 18480350. -/
theorem cell18_meet : iter 43 1258747621138 = iter 43 11328728590241 := by
  decide +kernel
/-- Cell 28 at j = 4168: u = 409824419 + 4168*452984832 = 1888450604195, B = 1087747548016402, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1087747548016402 = 1 ∧ iter 226 9789727932147617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087747548016402 ↔ P 9789727932147617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 340689186254. -/
theorem cell28_meet : iter 37 1087747548016402 = iter 37 9789727932147617 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 4168: [5, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 153650962 ≠ iter k 1382858657 ∧
    iter k 4916866834 ≠ iter k 44251801505 :=
  ⟨cell5_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ4168
