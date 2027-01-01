set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3994.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3994, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3994 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3994.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3994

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










/-- Cell 0 at j = 3994: u = 0 + 3994*2 = 7988, B = 4601170, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4601170 = 1 ∧ iter 100 41410529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4601170 ↔ P 41410529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 52589. -/
theorem cell0_meet : iter 54 4601170 = iter 54 41410529 := by
  decide +kernel
/-- Cell 1 at j = 3994: u = 1 + 3994*4 = 15977, B = 9202834, arrivals 128/71. -/
theorem cell1_arrivals :
    iter 128 9202834 = 1 ∧ iter 71 82825505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9202834 ↔ P 82825505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9202834 ≠ iter k 82825505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3994: u = 7 + 3994*8 = 31959, B = 18408466, arrivals 129/110. -/
theorem cell2_arrivals :
    iter 129 18408466 = 1 ∧ iter 110 165676193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18408466 ↔ P 165676193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18408466 ≠ iter k 165676193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3994: u = 11 + 3994*16 = 63915, B = 36815122, arrivals 111/103. -/
theorem cell3_arrivals :
    iter 111 36815122 = 1 ∧ iter 103 331336097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36815122 ↔ P 331336097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 36815122 = iter 110 331336097 := by
  decide +kernel
/-- Cell 4 at j = 3994: u = 19 + 3994*32 = 127827, B = 73628434, arrivals 74/150. -/
theorem cell4_arrivals :
    iter 74 73628434 = 1 ∧ iter 150 662655905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73628434 ↔ P 662655905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 73628434 = iter 149 662655905 := by
  decide +kernel
/-- Cell 5 at j = 3994: u = 3 + 3994*64 = 255619, B = 147236626, arrivals 105/143. -/
theorem cell5_arrivals :
    iter 105 147236626 = 1 ∧ iter 143 1325129633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147236626 ↔ P 1325129633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 147236626 = iter 142 1325129633 := by
  decide +kernel
/-- Cell 6 at j = 3994: u = 99 + 3994*128 = 511331, B = 294526738, arrivals 106/128. -/
theorem cell6_arrivals :
    iter 106 294526738 = 1 ∧ iter 128 2650740641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294526738 ↔ P 2650740641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 294526738 = iter 127 2650740641 := by
  decide +kernel
/-- Cell 7 at j = 3994: u = 35 + 3994*256 = 1022499, B = 588959506, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 588959506 = 1 ∧ iter 107 5300635553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588959506 ↔ P 5300635553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 1106795. -/
theorem cell7_meet : iter 36 588959506 = iter 36 5300635553 := by
  decide +kernel
/-- Cell 8 at j = 3994: u = 419 + 3994*512 = 2045347, B = 1178119954, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1178119954 = 1 ∧ iter 211 10603079585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178119954 ↔ P 10603079585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 1007600654. -/
theorem cell8_meet : iter 24 1178119954 = iter 24 10603079585 := by
  decide +kernel
/-- Cell 9 at j = 3994: u = 675 + 3994*1024 = 4090531, B = 2356145938, arrivals 131/147. -/
theorem cell9_arrivals :
    iter 131 2356145938 = 1 ∧ iter 147 21205313441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2356145938 ↔ P 21205313441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2356145938 = iter 146 21205313441 := by
  decide +kernel
/-- Cell 10 at j = 3994: u = 163 + 3994*2048 = 8179875, B = 4711608082, arrivals 148/99. -/
theorem cell10_arrivals :
    iter 148 4711608082 = 1 ∧ iter 99 42404472737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4711608082 ↔ P 42404472737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4711608082 ≠ iter k 42404472737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3994: u = 1187 + 3994*4096 = 16360611, B = 9423712018, arrivals 195/203. -/
theorem cell11_arrivals :
    iter 195 9423712018 = 1 ∧ iter 203 84813408161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9423712018 ↔ P 84813408161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9423712018 = iter 202 84813408161 := by
  decide +kernel
/-- Cell 12 at j = 3994: u = 7331 + 3994*8192 = 32726179, B = 18850279186, arrivals 112/139. -/
theorem cell12_arrivals :
    iter 112 18850279186 = 1 ∧ iter 139 169652512673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18850279186 ↔ P 169652512673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18850279186 ≠ iter k 169652512673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3994: u = 3235 + 3994*16384 = 65440931, B = 37693976338, arrivals 135/151. -/
theorem cell13_arrivals :
    iter 135 37693976338 = 1 ∧ iter 151 339245787041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37693976338 ↔ P 339245787041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 37693976338 = iter 150 339245787041 := by
  decide +kernel
/-- Cell 14 at j = 3994: u = 11427 + 3994*32768 = 130886819, B = 75390807826, arrivals 136/244. -/
theorem cell14_arrivals :
    iter 136 75390807826 = 1 ∧ iter 244 678517270433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75390807826 ↔ P 678517270433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 75390807826 = iter 243 678517270433 := by
  decide +kernel
/-- Cell 16 at j = 3994: u = 27811 + 3994*131072 = 523529379, B = 301552922386, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 301552922386 = 1 ∧ iter 154 2713976301473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301552922386 ↔ P 2713976301473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 98, value 227702. -/
theorem cell16_meet : iter 98 301552922386 = iter 98 2713976301473 := by
  decide +kernel
/-- Cell 17 at j = 3994: u = 224419 + 3994*262144 = 1047227555, B = 603203071762, arrivals 117/312. -/
theorem cell17_arrivals :
    iter 117 603203071762 = 1 ∧ iter 312 5428827645857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603203071762 ↔ P 5428827645857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 603203071762 ≠ iter k 5428827645857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3994: u = 93347 + 3994*524288 = 2094099619, B = 1206201380626, arrivals 126/156. -/
theorem cell18_arrivals :
    iter 126 1206201380626 = 1 ∧ iter 156 10855812425633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206201380626 ↔ P 10855812425633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1206201380626 = iter 155 10855812425633 := by
  decide +kernel
/-- Cell 28 at j = 3994: u = 409824419 + 3994*452984832 = 1809631243427, B = 1042347596214034, arrivals 161/123. -/
theorem cell28_arrivals :
    iter 161 1042347596214034 = 1 ∧ iter 123 9381128365926305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042347596214034 ↔ P 9381128365926305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 2. -/
theorem cell28_meet : iter 160 1042347596214034 = iter 160 9381128365926305 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3994: [1, 2, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9202834 ≠ iter k 82825505 ∧
    iter k 18408466 ≠ iter k 165676193 ∧
    iter k 4711608082 ≠ iter k 42404472737 ∧
    iter k 18850279186 ≠ iter k 169652512673 ∧
    iter k 603203071762 ≠ iter k 5428827645857 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3994
