set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4108.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4108, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4108 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4108.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4108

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










/-- Cell 0 at j = 4108: u = 0 + 4108*2 = 8216, B = 4732498, arrivals 70/184. -/
theorem cell0_arrivals :
    iter 70 4732498 = 1 ∧ iter 184 42592481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4732498 ↔ P 42592481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4732498 = iter 183 42592481 := by
  decide +kernel
/-- Cell 1 at j = 4108: u = 1 + 4108*4 = 16433, B = 9465490, arrivals 71/166. -/
theorem cell1_arrivals :
    iter 71 9465490 = 1 ∧ iter 166 85189409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9465490 ↔ P 85189409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9465490 ≠ iter k 85189409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4108: u = 7 + 4108*8 = 32871, B = 18933778, arrivals 86/118. -/
theorem cell2_arrivals :
    iter 86 18933778 = 1 ∧ iter 118 170404001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18933778 ↔ P 170404001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 18933778 = iter 117 170404001 := by
  decide +kernel
/-- Cell 3 at j = 4108: u = 11 + 4108*16 = 65739, B = 37865746, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 37865746 = 1 ∧ iter 157 340791713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37865746 ↔ P 340791713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 41546621. -/
theorem cell3_meet : iter 49 37865746 = iter 49 340791713 := by
  decide +kernel
/-- Cell 4 at j = 4108: u = 19 + 4108*32 = 131475, B = 75729682, arrivals 74/139. -/
theorem cell4_arrivals :
    iter 74 75729682 = 1 ∧ iter 139 681567137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75729682 ↔ P 681567137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75729682 ≠ iter k 681567137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4108: u = 3 + 4108*64 = 262915, B = 151439122, arrivals 173/151. -/
theorem cell5_arrivals :
    iter 173 151439122 = 1 ∧ iter 151 1362952097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151439122 ↔ P 1362952097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 151439122 = iter 172 1362952097 := by
  decide +kernel
/-- Cell 6 at j = 4108: u = 99 + 4108*128 = 525923, B = 302931730, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 302931730 = 1 ∧ iter 122 2726385569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302931730 ↔ P 2726385569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 17059151. -/
theorem cell6_meet : iter 20 302931730 = iter 20 2726385569 := by
  decide +kernel
/-- Cell 7 at j = 4108: u = 35 + 4108*256 = 1051683, B = 605769490, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 605769490 = 1 ∧ iter 91 5451925409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605769490 ↔ P 5451925409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60645350. -/
theorem cell7_meet : iter 16 605769490 = iter 16 5451925409 := by
  decide +kernel
/-- Cell 8 at j = 4108: u = 419 + 4108*512 = 2103715, B = 1211739922, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1211739922 = 1 ∧ iter 124 10905659297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211739922 ↔ P 10905659297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 569288. -/
theorem cell8_meet : iter 38 1211739922 = iter 38 10905659297 := by
  decide +kernel
/-- Cell 9 at j = 4108: u = 675 + 4108*1024 = 4207267, B = 2423385874, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2423385874 = 1 ∧ iter 136 21810472865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2423385874 ↔ P 21810472865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 38905670. -/
theorem cell9_meet : iter 44 2423385874 = iter 44 21810472865 := by
  decide +kernel
/-- Cell 10 at j = 4108: u = 163 + 4108*2048 = 8413347, B = 4846087954, arrivals 72/126. -/
theorem cell10_arrivals :
    iter 72 4846087954 = 1 ∧ iter 126 43614791585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4846087954 ↔ P 43614791585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 4846087954 = iter 125 43614791585 := by
  decide +kernel
/-- Cell 11 at j = 4108: u = 1187 + 4108*4096 = 16827555, B = 9692671762, arrivals 176/203. -/
theorem cell11_arrivals :
    iter 176 9692671762 = 1 ∧ iter 203 87234045857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9692671762 ↔ P 87234045857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9692671762 ≠ iter k 87234045857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4108: u = 7331 + 4108*8192 = 33660067, B = 19388198674, arrivals 96/169. -/
theorem cell12_arrivals :
    iter 96 19388198674 = 1 ∧ iter 169 174493788065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19388198674 ↔ P 174493788065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19388198674 ≠ iter k 174493788065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4108: u = 3235 + 4108*16384 = 67308707, B = 38769815314, arrivals 129/224. -/
theorem cell13_arrivals :
    iter 129 38769815314 = 1 ∧ iter 224 348928337825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38769815314 ↔ P 348928337825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38769815314 ≠ iter k 348928337825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4108: u = 11427 + 4108*32768 = 134622371, B = 77542485778, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 77542485778 = 1 ∧ iter 206 697882372001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77542485778 ↔ P 697882372001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 437162057. -/
theorem cell14_meet : iter 36 77542485778 = iter 36 697882372001 := by
  decide +kernel
/-- Cell 16 at j = 4108: u = 27811 + 4108*131072 = 538471587, B = 310159634194, arrivals 116/184. -/
theorem cell16_arrivals :
    iter 116 310159634194 = 1 ∧ iter 184 2791436707745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310159634194 ↔ P 2791436707745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 310159634194 = iter 183 2791436707745 := by
  decide +kernel
/-- Cell 17 at j = 4108: u = 224419 + 4108*262144 = 1077111971, B = 620416495378, arrivals 152/201. -/
theorem cell17_arrivals :
    iter 152 620416495378 = 1 ∧ iter 201 5583748458401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620416495378 ↔ P 5583748458401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 620416495378 ≠ iter k 5583748458401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4108: u = 93347 + 4108*524288 = 2153868451, B = 1240628227858, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 1240628227858 = 1 ∧ iter 134 11165654050721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240628227858 ↔ P 11165654050721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 1730891. -/
theorem cell18_meet : iter 67 1240628227858 = iter 67 11165654050721 := by
  decide +kernel
/-- Cell 28 at j = 4108: u = 409824419 + 4108*452984832 = 1861271514275, B = 1072092392222482, arrivals 307/180. -/
theorem cell28_arrivals :
    iter 307 1072092392222482 = 1 ∧ iter 180 9648831530002337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072092392222482 ↔ P 9648831530002337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1072092392222482 ≠ iter k 9648831530002337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4108: [1, 4, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9465490 ≠ iter k 85189409 ∧
    iter k 75729682 ≠ iter k 681567137 ∧
    iter k 9692671762 ≠ iter k 87234045857 ∧
    iter k 19388198674 ≠ iter k 174493788065 ∧
    iter k 38769815314 ≠ iter k 348928337825 ∧
    iter k 620416495378 ≠ iter k 5583748458401 ∧
    iter k 1072092392222482 ≠ iter k 9648831530002337 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4108
