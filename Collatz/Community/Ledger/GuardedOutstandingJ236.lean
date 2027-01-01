set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 236.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 236, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 236 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 236.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ236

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










/-- Cell 0 at j = 236: u = 0 + 236*2 = 472, B = 271954, arrivals 134/172. -/
theorem cell0_arrivals :
    iter 134 271954 = 1 ∧ iter 172 2447585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271954 ↔ P 2447585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 171, value 2. -/
theorem cell0_meet : iter 171 271954 = iter 171 2447585 := by
  decide +kernel
/-- Cell 1 at j = 236: u = 1 + 236*4 = 945, B = 544402, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 544402 = 1 ∧ iter 81 4899617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544402 ↔ P 4899617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 9335. -/
theorem cell1_meet : iter 55 544402 = iter 55 4899617 := by
  decide +kernel
/-- Cell 2 at j = 236: u = 7 + 236*8 = 1895, B = 1091602, arrivals 117/201. -/
theorem cell2_arrivals :
    iter 117 1091602 = 1 ∧ iter 201 9824417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091602 ↔ P 9824417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 200, value 2. -/
theorem cell2_meet : iter 200 1091602 = iter 200 9824417 := by
  decide +kernel
/-- Cell 3 at j = 236: u = 11 + 236*16 = 3787, B = 2181394, arrivals 72/99. -/
theorem cell3_arrivals :
    iter 72 2181394 = 1 ∧ iter 99 19632545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2181394 ↔ P 19632545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2181394 ≠ iter k 19632545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 236: u = 19 + 236*32 = 7571, B = 4360978, arrivals 65/100. -/
theorem cell4_arrivals :
    iter 65 4360978 = 1 ∧ iter 100 39248801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4360978 ↔ P 39248801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4360978 ≠ iter k 39248801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 236: u = 3 + 236*64 = 15107, B = 8701714, arrivals 177/139. -/
theorem cell5_arrivals :
    iter 177 8701714 = 1 ∧ iter 139 78315425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8701714 ↔ P 78315425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 8701714 = iter 176 78315425 := by
  decide +kernel
/-- Cell 6 at j = 236: u = 99 + 236*128 = 30307, B = 17456914, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 17456914 = 1 ∧ iter 148 157112225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17456914 ↔ P 157112225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 2211887. -/
theorem cell6_meet : iter 22 17456914 = iter 22 157112225 := by
  decide +kernel
/-- Cell 7 at j = 236: u = 35 + 236*256 = 60451, B = 34819858, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 34819858 = 1 ∧ iter 122 313378721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34819858 ↔ P 313378721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3485918. -/
theorem cell7_meet : iter 16 34819858 = iter 16 313378721 := by
  decide +kernel
/-- Cell 8 at j = 236: u = 419 + 236*512 = 121251, B = 69840658, arrivals 180/142. -/
theorem cell8_arrivals :
    iter 180 69840658 = 1 ∧ iter 142 628565921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69840658 ↔ P 628565921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 69840658 = iter 179 628565921 := by
  decide +kernel
/-- Cell 9 at j = 236: u = 675 + 236*1024 = 242339, B = 139587346, arrivals 105/124. -/
theorem cell9_arrivals :
    iter 105 139587346 = 1 ∧ iter 124 1256286113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139587346 ↔ P 1256286113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 139587346 ≠ iter k 1256286113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 236: u = 163 + 236*2048 = 483491, B = 278490898, arrivals 87/125. -/
theorem cell10_arrivals :
    iter 87 278490898 = 1 ∧ iter 125 2506418081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278490898 ↔ P 2506418081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 278490898 = iter 124 2506418081 := by
  decide +kernel
/-- Cell 11 at j = 236: u = 1187 + 236*4096 = 967843, B = 557477650, arrivals 164/126. -/
theorem cell11_arrivals :
    iter 164 557477650 = 1 ∧ iter 126 5017298849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557477650 ↔ P 5017298849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 557477650 = iter 163 5017298849 := by
  decide +kernel
/-- Cell 12 at j = 236: u = 7331 + 236*8192 = 1940643, B = 1117810450, arrivals 108/108. -/
theorem cell12_arrivals :
    iter 108 1117810450 = 1 ∧ iter 108 10060294049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117810450 ↔ P 10060294049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 77, value 371. -/
theorem cell12_meet : iter 77 1117810450 = iter 77 10060294049 := by
  decide +kernel
/-- Cell 13 at j = 236: u = 3235 + 236*16384 = 3869859, B = 2229038866, arrivals 155/204. -/
theorem cell13_arrivals :
    iter 155 2229038866 = 1 ∧ iter 204 20061349793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2229038866 ↔ P 20061349793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2229038866 ≠ iter k 20061349793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 236: u = 11427 + 236*32768 = 7744675, B = 4460932882, arrivals 129/159. -/
theorem cell14_arrivals :
    iter 129 4460932882 = 1 ∧ iter 159 40148395937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4460932882 ↔ P 40148395937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 158, value 2. -/
theorem cell14_meet : iter 158 4460932882 = iter 158 40148395937 := by
  decide +kernel
/-- Cell 16 at j = 236: u = 27811 + 236*131072 = 30960803, B = 17833422610, arrivals 131/150. -/
theorem cell16_arrivals :
    iter 131 17833422610 = 1 ∧ iter 150 160500803489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17833422610 ↔ P 160500803489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 17833422610 ≠ iter k 160500803489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 236: u = 224419 + 236*262144 = 62090403, B = 35764072210, arrivals 197/159. -/
theorem cell17_arrivals :
    iter 197 35764072210 = 1 ∧ iter 159 321876649889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35764072210 ↔ P 321876649889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 35764072210 = iter 196 321876649889 := by
  decide +kernel
/-- Cell 18 at j = 236: u = 93347 + 236*524288 = 123825315, B = 71323381522, arrivals 152/198. -/
theorem cell18_arrivals :
    iter 152 71323381522 = 1 ∧ iter 198 641910433697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71323381522 ↔ P 641910433697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 71323381522 = iter 197 641910433697 := by
  decide +kernel
/-- Cell 28 at j = 236: u = 409824419 + 236*452984832 = 107314244771, B = 61813004988178, arrivals 214/217. -/
theorem cell28_arrivals :
    iter 214 61813004988178 = 1 ∧ iter 217 556317044893601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61813004988178 ↔ P 556317044893601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 61813004988178 ≠ iter k 556317044893601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 236: [3, 4, 9, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2181394 ≠ iter k 19632545 ∧
    iter k 4360978 ≠ iter k 39248801 ∧
    iter k 139587346 ≠ iter k 1256286113 ∧
    iter k 2229038866 ≠ iter k 20061349793 ∧
    iter k 17833422610 ≠ iter k 160500803489 ∧
    iter k 61813004988178 ≠ iter k 556317044893601 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ236
