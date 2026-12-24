set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1688.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1688, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1688 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1688.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1688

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










/-- Cell 0 at j = 1688: u = 0 + 1688*2 = 3376, B = 1944658, arrivals 132/140. -/
theorem cell0_arrivals :
    iter 132 1944658 = 1 ∧ iter 140 17501921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1944658 ↔ P 17501921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1944658 = iter 139 17501921 := by
  decide +kernel
/-- Cell 1 at j = 1688: u = 1 + 1688*4 = 6753, B = 3889810, arrivals 117/117. -/
theorem cell1_arrivals :
    iter 117 3889810 = 1 ∧ iter 117 35008289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3889810 ↔ P 35008289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 1505. -/
theorem cell1_meet : iter 89 3889810 = iter 89 35008289 := by
  decide +kernel
/-- Cell 2 at j = 1688: u = 7 + 1688*8 = 13511, B = 7782418, arrivals 161/118. -/
theorem cell2_arrivals :
    iter 161 7782418 = 1 ∧ iter 118 70041761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7782418 ↔ P 70041761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7782418 ≠ iter k 70041761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1688: u = 11 + 1688*16 = 27019, B = 15563026, arrivals 208/208. -/
theorem cell3_arrivals :
    iter 208 15563026 = 1 ∧ iter 208 140067233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15563026 ↔ P 140067233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 6770. -/
theorem cell3_meet : iter 92 15563026 = iter 92 140067233 := by
  decide +kernel
/-- Cell 4 at j = 1688: u = 19 + 1688*32 = 54035, B = 31124242, arrivals 125/125. -/
theorem cell4_arrivals :
    iter 125 31124242 = 1 ∧ iter 125 280118177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31124242 ↔ P 280118177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 1752716. -/
theorem cell4_meet : iter 20 31124242 = iter 20 280118177 := by
  decide +kernel
/-- Cell 5 at j = 1688: u = 3 + 1688*64 = 108035, B = 62228242, arrivals 145/121. -/
theorem cell5_arrivals :
    iter 145 62228242 = 1 ∧ iter 121 560054177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62228242 ↔ P 560054177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 62228242 = iter 144 560054177 := by
  decide +kernel
/-- Cell 6 at j = 1688: u = 99 + 1688*128 = 216163, B = 124509970, arrivals 119/127. -/
theorem cell6_arrivals :
    iter 119 124509970 = 1 ∧ iter 127 1120589729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124509970 ↔ P 1120589729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 124509970 = iter 126 1120589729 := by
  decide +kernel
/-- Cell 7 at j = 1688: u = 35 + 1688*256 = 432163, B = 248925970, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 248925970 = 1 ∧ iter 123 2240333729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248925970 ↔ P 2240333729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24920705. -/
theorem cell7_meet : iter 16 248925970 = iter 16 2240333729 := by
  decide +kernel
/-- Cell 8 at j = 1688: u = 419 + 1688*512 = 864675, B = 498052882, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 498052882 = 1 ∧ iter 167 4482475937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498052882 ↔ P 4482475937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 37396145. -/
theorem cell8_meet : iter 18 498052882 = iter 18 4482475937 := by
  decide +kernel
/-- Cell 9 at j = 1688: u = 675 + 1688*1024 = 1729187, B = 996011794, arrivals 141/125. -/
theorem cell9_arrivals :
    iter 141 996011794 = 1 ∧ iter 125 8964106145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996011794 ↔ P 8964106145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 996011794 = iter 140 8964106145 := by
  decide +kernel
/-- Cell 10 at j = 1688: u = 163 + 1688*2048 = 3457187, B = 1991339794, arrivals 77/234. -/
theorem cell10_arrivals :
    iter 77 1991339794 = 1 ∧ iter 234 17922058145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1991339794 ↔ P 17922058145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1991339794 ≠ iter k 17922058145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1688: u = 1187 + 1688*4096 = 6915235, B = 3983175442, arrivals 170/127. -/
theorem cell11_arrivals :
    iter 170 3983175442 = 1 ∧ iter 127 35848578977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3983175442 ↔ P 35848578977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3983175442 ≠ iter k 35848578977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1688: u = 7331 + 1688*8192 = 13835427, B = 7969206034, arrivals 128/198. -/
theorem cell12_arrivals :
    iter 128 7969206034 = 1 ∧ iter 198 71722854305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7969206034 ↔ P 71722854305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 7969206034 = iter 197 71722854305 := by
  decide +kernel
/-- Cell 13 at j = 1688: u = 3235 + 1688*16384 = 27659427, B = 15931830034, arrivals 199/199. -/
theorem cell13_arrivals :
    iter 199 15931830034 = 1 ∧ iter 199 143386470305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15931830034 ↔ P 143386470305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 703181. -/
theorem cell13_meet : iter 127 15931830034 = iter 127 143386470305 := by
  decide +kernel
/-- Cell 14 at j = 1688: u = 11427 + 1688*32768 = 55323811, B = 31866515218, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 31866515218 = 1 ∧ iter 130 286798636961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31866515218 ↔ P 286798636961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 35487245. -/
theorem cell14_meet : iter 32 31866515218 = iter 32 286798636961 := by
  decide +kernel
/-- Cell 16 at j = 1688: u = 27811 + 1688*131072 = 221277347, B = 127455751954, arrivals 132/175. -/
theorem cell16_arrivals :
    iter 132 127455751954 = 1 ∧ iter 175 1147101767585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127455751954 ↔ P 1147101767585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 127455751954 ≠ iter k 1147101767585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1688: u = 224419 + 1688*262144 = 442723491, B = 255008730898, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 255008730898 = 1 ∧ iter 176 2295078578081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255008730898 ↔ P 2295078578081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 1253. -/
theorem cell17_meet : iter 91 255008730898 = iter 91 2295078578081 := by
  decide +kernel
/-- Cell 18 at j = 1688: u = 93347 + 1688*524288 = 885091491, B = 509812698898, arrivals 150/150. -/
theorem cell18_arrivals :
    iter 150 509812698898 = 1 ∧ iter 150 4588314290081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509812698898 ↔ P 4588314290081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 20. -/
theorem cell18_meet : iter 144 509812698898 = iter 144 4588314290081 := by
  decide +kernel
/-- Cell 28 at j = 1688: u = 409824419 + 1688*452984832 = 765048220835, B = 440667775201042, arrivals 247/209. -/
theorem cell28_arrivals :
    iter 247 440667775201042 = 1 ∧ iter 209 3966009976809377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440667775201042 ↔ P 3966009976809377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 440667775201042 = iter 246 3966009976809377 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1688: [2, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7782418 ≠ iter k 70041761 ∧
    iter k 1991339794 ≠ iter k 17922058145 ∧
    iter k 3983175442 ≠ iter k 35848578977 ∧
    iter k 127455751954 ≠ iter k 1147101767585 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1688
