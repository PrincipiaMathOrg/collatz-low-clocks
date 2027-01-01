set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3123.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3123, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3123 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3123.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3123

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










/-- Cell 0 at j = 3123: u = 0 + 3123*2 = 6246, B = 3597778, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3597778 = 1 ∧ iter 95 32380001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3597778 ↔ P 32380001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 34229. -/
theorem cell0_meet : iter 40 3597778 = iter 40 32380001 := by
  decide +kernel
/-- Cell 1 at j = 3123: u = 1 + 3123*4 = 12493, B = 7196050, arrivals 134/80. -/
theorem cell1_arrivals :
    iter 134 7196050 = 1 ∧ iter 80 64764449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7196050 ↔ P 64764449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7196050 = iter 133 64764449 := by
  decide +kernel
/-- Cell 2 at j = 3123: u = 7 + 3123*8 = 24991, B = 14394898, arrivals 116/387. -/
theorem cell2_arrivals :
    iter 116 14394898 = 1 ∧ iter 387 129554081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14394898 ↔ P 129554081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14394898 ≠ iter k 129554081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3123: u = 11 + 3123*16 = 49979, B = 28787986, arrivals 117/139. -/
theorem cell3_arrivals :
    iter 117 28787986 = 1 ∧ iter 139 259091873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28787986 ↔ P 259091873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 28787986 = iter 138 259091873 := by
  decide +kernel
/-- Cell 4 at j = 3123: u = 19 + 3123*32 = 99955, B = 57574162, arrivals 110/175. -/
theorem cell4_arrivals :
    iter 110 57574162 = 1 ∧ iter 175 518167457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57574162 ↔ P 518167457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57574162 ≠ iter k 518167457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3123: u = 3 + 3123*64 = 199875, B = 115128082, arrivals 157/168. -/
theorem cell5_arrivals :
    iter 157 115128082 = 1 ∧ iter 168 1036152737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115128082 ↔ P 1036152737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115128082 ≠ iter k 1036152737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3123: u = 99 + 3123*128 = 399843, B = 230309650, arrivals 85/169. -/
theorem cell6_arrivals :
    iter 85 230309650 = 1 ∧ iter 169 2072786849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230309650 ↔ P 2072786849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 230309650 = iter 168 2072786849 := by
  decide +kernel
/-- Cell 7 at j = 3123: u = 35 + 3123*256 = 799523, B = 460525330, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 460525330 = 1 ∧ iter 140 4144727969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460525330 ↔ P 4144727969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 155602802. -/
theorem cell7_meet : iter 19 460525330 = iter 19 4144727969 := by
  decide +kernel
/-- Cell 8 at j = 3123: u = 419 + 3123*512 = 1599395, B = 921251602, arrivals 122/141. -/
theorem cell8_arrivals :
    iter 122 921251602 = 1 ∧ iter 141 8291264417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921251602 ↔ P 8291264417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 921251602 ≠ iter k 8291264417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3123: u = 675 + 3123*1024 = 3198627, B = 1842409234, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1842409234 = 1 ∧ iter 172 16581683105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1842409234 ↔ P 16581683105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 107, value 1982. -/
theorem cell9_meet : iter 107 1842409234 = iter 107 16581683105 := by
  decide +kernel
/-- Cell 10 at j = 3123: u = 163 + 3123*2048 = 6396067, B = 3684134674, arrivals 105/173. -/
theorem cell10_arrivals :
    iter 105 3684134674 = 1 ∧ iter 173 33157212065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3684134674 ↔ P 33157212065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3684134674 = iter 172 33157212065 := by
  decide +kernel
/-- Cell 11 at j = 3123: u = 1187 + 3123*4096 = 12792995, B = 7368765202, arrivals 90/163. -/
theorem cell11_arrivals :
    iter 90 7368765202 = 1 ∧ iter 163 66318886817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7368765202 ↔ P 66318886817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7368765202 ≠ iter k 66318886817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3123: u = 7331 + 3123*8192 = 25590947, B = 14740385554, arrivals 126/156. -/
theorem cell12_arrivals :
    iter 126 14740385554 = 1 ∧ iter 156 132663469985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14740385554 ↔ P 132663469985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14740385554 = iter 155 132663469985 := by
  decide +kernel
/-- Cell 13 at j = 3123: u = 3235 + 3123*16384 = 51170467, B = 29474189074, arrivals 176/195. -/
theorem cell13_arrivals :
    iter 176 29474189074 = 1 ∧ iter 195 265267701665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29474189074 ↔ P 265267701665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29474189074 ≠ iter k 265267701665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3123: u = 11427 + 3123*32768 = 102345891, B = 58951233298, arrivals 93/245. -/
theorem cell14_arrivals :
    iter 93 58951233298 = 1 ∧ iter 245 530561099681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58951233298 ↔ P 530561099681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 58951233298 = iter 244 530561099681 := by
  decide +kernel
/-- Cell 16 at j = 3123: u = 27811 + 3123*131072 = 409365667, B = 235794624274, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 235794624274 = 1 ∧ iter 179 2122151618465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235794624274 ↔ P 2122151618465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 3710. -/
theorem cell16_meet : iter 102 235794624274 = iter 102 2122151618465 := by
  decide +kernel
/-- Cell 17 at j = 3123: u = 224419 + 3123*262144 = 818900131, B = 471686475538, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 471686475538 = 1 ∧ iter 150 4245178279841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471686475538 ↔ P 4245178279841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 73, value 22487969. -/
theorem cell17_meet : iter 73 471686475538 = iter 73 4245178279841 := by
  decide +kernel
/-- Cell 18 at j = 3123: u = 93347 + 3123*524288 = 1637444771, B = 943168188178, arrivals 181/200. -/
theorem cell18_arrivals :
    iter 181 943168188178 = 1 ∧ iter 200 8488513693601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943168188178 ↔ P 8488513693601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 943168188178 ≠ iter k 8488513693601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3123: u = 409824419 + 3123*452984832 = 1415081454755, B = 815086917938962, arrivals 194/270. -/
theorem cell28_arrivals :
    iter 194 815086917938962 = 1 ∧ iter 270 7335782261450657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815086917938962 ↔ P 7335782261450657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 815086917938962 = iter 269 7335782261450657 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3123: [2, 4, 5, 8, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14394898 ≠ iter k 129554081 ∧
    iter k 57574162 ≠ iter k 518167457 ∧
    iter k 115128082 ≠ iter k 1036152737 ∧
    iter k 921251602 ≠ iter k 8291264417 ∧
    iter k 7368765202 ≠ iter k 66318886817 ∧
    iter k 29474189074 ≠ iter k 265267701665 ∧
    iter k 943168188178 ≠ iter k 8488513693601 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3123
