set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1587.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1587, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1587 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1587.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1587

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










/-- Cell 0 at j = 1587: u = 0 + 1587*2 = 3174, B = 1828306, arrivals 127/170. -/
theorem cell0_arrivals :
    iter 127 1828306 = 1 ∧ iter 170 16454753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1828306 ↔ P 16454753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1828306 ≠ iter k 16454753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1587: u = 1 + 1587*4 = 6349, B = 3657106, arrivals 76/133. -/
theorem cell1_arrivals :
    iter 76 3657106 = 1 ∧ iter 133 32913953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3657106 ↔ P 32913953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3657106 ≠ iter k 32913953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1587: u = 7 + 1587*8 = 12703, B = 7317010, arrivals 96/153. -/
theorem cell2_arrivals :
    iter 96 7317010 = 1 ∧ iter 153 65853089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7317010 ↔ P 65853089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7317010 ≠ iter k 65853089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1587: u = 11 + 1587*16 = 25403, B = 14632210, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 14632210 = 1 ∧ iter 116 131689889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14632210 ↔ P 131689889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 792821. -/
theorem cell3_meet : iter 47 14632210 = iter 47 131689889 := by
  decide +kernel
/-- Cell 4 at j = 1587: u = 19 + 1587*32 = 50803, B = 29262610, arrivals 98/163. -/
theorem cell4_arrivals :
    iter 98 29262610 = 1 ∧ iter 163 263363489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29262610 ↔ P 263363489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29262610 ≠ iter k 263363489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1587: u = 3 + 1587*64 = 101571, B = 58504978, arrivals 137/83. -/
theorem cell5_arrivals :
    iter 137 58504978 = 1 ∧ iter 83 526544801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58504978 ↔ P 526544801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 58504978 = iter 136 526544801 := by
  decide +kernel
/-- Cell 6 at j = 1587: u = 99 + 1587*128 = 203235, B = 117063442, arrivals 119/81. -/
theorem cell6_arrivals :
    iter 119 117063442 = 1 ∧ iter 81 1053570977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117063442 ↔ P 1053570977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 118, value 2. -/
theorem cell6_meet : iter 118 117063442 = iter 118 1053570977 := by
  decide +kernel
/-- Cell 7 at j = 1587: u = 35 + 1587*256 = 406307, B = 234032914, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 234032914 = 1 ∧ iter 104 2106296225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234032914 ↔ P 2106296225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 79075298. -/
theorem cell7_meet : iter 19 234032914 = iter 19 2106296225 := by
  decide +kernel
/-- Cell 8 at j = 1587: u = 419 + 1587*512 = 812963, B = 468266770, arrivals 102/262. -/
theorem cell8_arrivals :
    iter 102 468266770 = 1 ∧ iter 262 4214400929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468266770 ↔ P 4214400929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 261, value 2. -/
theorem cell8_meet : iter 261 468266770 = iter 261 4214400929 := by
  decide +kernel
/-- Cell 9 at j = 1587: u = 675 + 1587*1024 = 1625763, B = 936439570, arrivals 103/244. -/
theorem cell9_arrivals :
    iter 103 936439570 = 1 ∧ iter 244 8427956129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936439570 ↔ P 8427956129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 936439570 ≠ iter k 8427956129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1587: u = 163 + 1587*2048 = 3250339, B = 1872195346, arrivals 180/169. -/
theorem cell10_arrivals :
    iter 180 1872195346 = 1 ∧ iter 169 16849758113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1872195346 ↔ P 16849758113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1872195346 ≠ iter k 16849758113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1587: u = 1187 + 1587*4096 = 6501539, B = 3744886546, arrivals 135/124. -/
theorem cell11_arrivals :
    iter 135 3744886546 = 1 ∧ iter 124 33703978913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3744886546 ↔ P 33703978913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3744886546 ≠ iter k 33703978913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1587: u = 7331 + 1587*8192 = 13008035, B = 7492628242, arrivals 106/152. -/
theorem cell12_arrivals :
    iter 106 7492628242 = 1 ∧ iter 152 67433654177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7492628242 ↔ P 67433654177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 151, value 2. -/
theorem cell12_meet : iter 151 7492628242 = iter 151 67433654177 := by
  decide +kernel
/-- Cell 13 at j = 1587: u = 3235 + 1587*16384 = 26004643, B = 14978674450, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 14978674450 = 1 ∧ iter 164 134808070049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14978674450 ↔ P 134808070049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 723863. -/
theorem cell13_meet : iter 92 14978674450 = iter 92 134808070049 := by
  decide +kernel
/-- Cell 14 at j = 1587: u = 11427 + 1587*32768 = 52014243, B = 29960204050, arrivals 241/127. -/
theorem cell14_arrivals :
    iter 241 29960204050 = 1 ∧ iter 127 269641836449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29960204050 ↔ P 269641836449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 29960204050 = iter 240 269641836449 := by
  decide +kernel
/-- Cell 16 at j = 1587: u = 27811 + 1587*131072 = 208039075, B = 119830507282, arrivals 213/129. -/
theorem cell16_arrivals :
    iter 213 119830507282 = 1 ∧ iter 129 1078474565537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119830507282 ↔ P 1078474565537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 212, value 2. -/
theorem cell16_meet : iter 212 119830507282 = iter 212 1078474565537 := by
  decide +kernel
/-- Cell 17 at j = 1587: u = 224419 + 1587*262144 = 416246947, B = 239758241554, arrivals 206/206. -/
theorem cell17_arrivals :
    iter 206 239758241554 = 1 ∧ iter 206 2157824173985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239758241554 ↔ P 2157824173985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 171848. -/
theorem cell17_meet : iter 106 239758241554 = iter 106 2157824173985 := by
  decide +kernel
/-- Cell 18 at j = 1587: u = 93347 + 1587*524288 = 832138403, B = 479311720210, arrivals 131/177. -/
theorem cell18_arrivals :
    iter 131 479311720210 = 1 ∧ iter 177 4313805481889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479311720210 ↔ P 4313805481889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 479311720210 = iter 176 4313805481889 := by
  decide +kernel
/-- Cell 28 at j = 1587: u = 409824419 + 1587*452984832 = 719296752803, B = 414314929614610, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 414314929614610 = 1 ∧ iter 212 3728834366531489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414314929614610 ↔ P 3728834366531489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 145001. -/
theorem cell28_meet : iter 117 414314929614610 = iter 117 3728834366531489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1587: [0, 1, 2, 4, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1828306 ≠ iter k 16454753 ∧
    iter k 3657106 ≠ iter k 32913953 ∧
    iter k 7317010 ≠ iter k 65853089 ∧
    iter k 29262610 ≠ iter k 263363489 ∧
    iter k 936439570 ≠ iter k 8427956129 ∧
    iter k 1872195346 ≠ iter k 16849758113 ∧
    iter k 3744886546 ≠ iter k 33703978913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1587
