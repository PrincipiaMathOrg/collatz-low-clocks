set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 771.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 771, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 771 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 771.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ771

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










/-- Cell 0 at j = 771: u = 0 + 771*2 = 1542, B = 888274, arrivals 80/150. -/
theorem cell0_arrivals :
    iter 80 888274 = 1 ∧ iter 150 7994465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888274 ↔ P 7994465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 888274 = iter 149 7994465 := by
  decide +kernel
/-- Cell 1 at j = 771: u = 1 + 771*4 = 3085, B = 1777042, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 1777042 = 1 ∧ iter 124 15993377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1777042 ↔ P 15993377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 1253. -/
theorem cell1_meet : iter 39 1777042 = iter 39 15993377 := by
  decide +kernel
/-- Cell 2 at j = 771: u = 7 + 771*8 = 6175, B = 3556882, arrivals 98/125. -/
theorem cell2_arrivals :
    iter 98 3556882 = 1 ∧ iter 125 32011937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3556882 ↔ P 32011937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3556882 ≠ iter k 32011937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 771: u = 11 + 771*16 = 12347, B = 7111954, arrivals 172/83. -/
theorem cell3_arrivals :
    iter 172 7111954 = 1 ∧ iter 83 64007585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7111954 ↔ P 64007585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7111954 ≠ iter k 64007585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 771: u = 19 + 771*32 = 24691, B = 14222098, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 14222098 = 1 ∧ iter 116 127998881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14222098 ↔ P 127998881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 180407. -/
theorem cell4_meet : iter 38 14222098 = iter 38 127998881 := by
  decide +kernel
/-- Cell 5 at j = 771: u = 3 + 771*64 = 49347, B = 28423954, arrivals 147/147. -/
theorem cell5_arrivals :
    iter 147 28423954 = 1 ∧ iter 147 255815585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28423954 ↔ P 255815585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 2711. -/
theorem cell5_meet : iter 72 28423954 = iter 72 255815585 := by
  decide +kernel
/-- Cell 6 at j = 771: u = 99 + 771*128 = 98787, B = 56901394, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 56901394 = 1 ∧ iter 167 512112545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56901394 ↔ P 512112545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 8661431. -/
theorem cell6_meet : iter 36 56901394 = iter 36 512112545 := by
  decide +kernel
/-- Cell 7 at j = 771: u = 35 + 771*256 = 197411, B = 113708818, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 113708818 = 1 ∧ iter 149 1023379361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113708818 ↔ P 1023379361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 79, value 2288. -/
theorem cell7_meet : iter 79 113708818 = iter 79 1023379361 := by
  decide +kernel
/-- Cell 8 at j = 771: u = 419 + 771*512 = 395171, B = 227618578, arrivals 150/139. -/
theorem cell8_arrivals :
    iter 150 227618578 = 1 ∧ iter 139 2048567201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227618578 ↔ P 2048567201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 227618578 ≠ iter k 2048567201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 771: u = 675 + 771*1024 = 790179, B = 455143186, arrivals 113/89. -/
theorem cell9_arrivals :
    iter 113 455143186 = 1 ∧ iter 89 4096288673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455143186 ↔ P 4096288673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 455143186 = iter 112 4096288673 := by
  decide +kernel
/-- Cell 10 at j = 771: u = 163 + 771*2048 = 1579171, B = 909602578, arrivals 152/206. -/
theorem cell10_arrivals :
    iter 152 909602578 = 1 ∧ iter 206 8186423201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909602578 ↔ P 8186423201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 909602578 = iter 205 8186423201 := by
  decide +kernel
/-- Cell 11 at j = 771: u = 1187 + 771*4096 = 3159203, B = 1819701010, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 1819701010 = 1 ∧ iter 161 16377309089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1819701010 ↔ P 16377309089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 4868993. -/
theorem cell11_meet : iter 45 1819701010 = iter 45 16377309089 := by
  decide +kernel
/-- Cell 12 at j = 771: u = 7331 + 771*8192 = 6323363, B = 3642257170, arrivals 181/284. -/
theorem cell12_arrivals :
    iter 181 3642257170 = 1 ∧ iter 284 32780314529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3642257170 ↔ P 32780314529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3642257170 ≠ iter k 32780314529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 771: u = 3235 + 771*16384 = 12635299, B = 7277932306, arrivals 163/98. -/
theorem cell13_arrivals :
    iter 163 7277932306 = 1 ∧ iter 98 65501390753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7277932306 ↔ P 65501390753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7277932306 ≠ iter k 65501390753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 771: u = 11427 + 771*32768 = 25275555, B = 14558719762, arrivals 194/194. -/
theorem cell14_arrivals :
    iter 194 14558719762 = 1 ∧ iter 194 131028477857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14558719762 ↔ P 131028477857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 99, value 148412. -/
theorem cell14_meet : iter 99 14558719762 = iter 99 131028477857 := by
  decide +kernel
/-- Cell 16 at j = 771: u = 27811 + 771*131072 = 101084323, B = 58224570130, arrivals 204/234. -/
theorem cell16_arrivals :
    iter 204 58224570130 = 1 ∧ iter 234 524021131169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58224570130 ↔ P 524021131169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 58224570130 = iter 233 524021131169 := by
  decide +kernel
/-- Cell 17 at j = 771: u = 224419 + 771*262144 = 202337443, B = 116546367250, arrivals 159/186. -/
theorem cell17_arrivals :
    iter 159 116546367250 = 1 ∧ iter 186 1048917305249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116546367250 ↔ P 1048917305249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 116546367250 ≠ iter k 1048917305249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 771: u = 93347 + 771*524288 = 404319395, B = 232887971602, arrivals 187/198. -/
theorem cell18_arrivals :
    iter 187 232887971602 = 1 ∧ iter 198 2095991744417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232887971602 ↔ P 2095991744417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 232887971602 ≠ iter k 2095991744417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 771: u = 409824419 + 771*452984832 = 349661129891, B = 201404810817298, arrivals 203/154. -/
theorem cell28_arrivals :
    iter 203 201404810817298 = 1 ∧ iter 154 1812643297355681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201404810817298 ↔ P 1812643297355681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 201404810817298 ≠ iter k 1812643297355681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 771: [2, 3, 8, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3556882 ≠ iter k 32011937 ∧
    iter k 7111954 ≠ iter k 64007585 ∧
    iter k 227618578 ≠ iter k 2048567201 ∧
    iter k 3642257170 ≠ iter k 32780314529 ∧
    iter k 7277932306 ≠ iter k 65501390753 ∧
    iter k 116546367250 ≠ iter k 1048917305249 ∧
    iter k 232887971602 ≠ iter k 2095991744417 ∧
    iter k 201404810817298 ≠ iter k 1812643297355681 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ771
