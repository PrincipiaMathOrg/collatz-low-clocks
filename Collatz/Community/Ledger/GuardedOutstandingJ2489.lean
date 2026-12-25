set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2489.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2489, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2489 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2489.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2489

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










/-- Cell 0 at j = 2489: u = 0 + 2489*2 = 4978, B = 2867410, arrivals 112/158. -/
theorem cell0_arrivals :
    iter 112 2867410 = 1 ∧ iter 158 25806689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2867410 ↔ P 25806689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2867410 = iter 157 25806689 := by
  decide +kernel
/-- Cell 1 at j = 2489: u = 1 + 2489*4 = 9957, B = 5735314, arrivals 83/132. -/
theorem cell1_arrivals :
    iter 83 5735314 = 1 ∧ iter 132 51617825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5735314 ↔ P 51617825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5735314 ≠ iter k 51617825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2489: u = 7 + 2489*8 = 19919, B = 11473426, arrivals 57/122. -/
theorem cell2_arrivals :
    iter 57 11473426 = 1 ∧ iter 122 103260833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11473426 ↔ P 103260833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11473426 ≠ iter k 103260833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2489: u = 11 + 2489*16 = 39835, B = 22945042, arrivals 96/115. -/
theorem cell3_arrivals :
    iter 96 22945042 = 1 ∧ iter 115 206505377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22945042 ↔ P 206505377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22945042 ≠ iter k 206505377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2489: u = 19 + 2489*32 = 79667, B = 45888274, arrivals 108/200. -/
theorem cell4_arrivals :
    iter 108 45888274 = 1 ∧ iter 200 412994465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45888274 ↔ P 412994465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 199, value 2. -/
theorem cell4_meet : iter 199 45888274 = iter 199 412994465 := by
  decide +kernel
/-- Cell 5 at j = 2489: u = 3 + 2489*64 = 159299, B = 91756306, arrivals 163/144. -/
theorem cell5_arrivals :
    iter 163 91756306 = 1 ∧ iter 144 825806753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91756306 ↔ P 825806753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91756306 ≠ iter k 825806753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2489: u = 99 + 2489*128 = 318691, B = 183566098, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 183566098 = 1 ∧ iter 99 1652094881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183566098 ↔ P 1652094881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 20674505. -/
theorem cell6_meet : iter 19 183566098 = iter 19 1652094881 := by
  decide +kernel
/-- Cell 7 at j = 2489: u = 35 + 2489*256 = 637219, B = 367038226, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 367038226 = 1 ∧ iter 92 3303344033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367038226 ↔ P 3303344033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 55117901. -/
theorem cell7_meet : iter 17 367038226 = iter 17 3303344033 := by
  decide +kernel
/-- Cell 8 at j = 2489: u = 419 + 2489*512 = 1274787, B = 734277394, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 734277394 = 1 ∧ iter 139 6608496545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734277394 ↔ P 6608496545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 40, value 6985649. -/
theorem cell8_meet : iter 40 734277394 = iter 40 6608496545 := by
  decide +kernel
/-- Cell 9 at j = 2489: u = 675 + 2489*1024 = 2549411, B = 1468460818, arrivals 102/251. -/
theorem cell9_arrivals :
    iter 102 1468460818 = 1 ∧ iter 251 13216147361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1468460818 ↔ P 13216147361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1468460818 ≠ iter k 13216147361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2489: u = 163 + 2489*2048 = 5097635, B = 2936237842, arrivals 103/130. -/
theorem cell10_arrivals :
    iter 103 2936237842 = 1 ∧ iter 130 26426140577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2936237842 ↔ P 26426140577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2936237842 ≠ iter k 26426140577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2489: u = 1187 + 2489*4096 = 10196131, B = 5872971538, arrivals 253/104. -/
theorem cell11_arrivals :
    iter 253 5872971538 = 1 ∧ iter 104 52856743841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5872971538 ↔ P 52856743841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5872971538 ≠ iter k 52856743841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2489: u = 7331 + 2489*8192 = 20397219, B = 11748798226, arrivals 143/151. -/
theorem cell12_arrivals :
    iter 143 11748798226 = 1 ∧ iter 151 105739184033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11748798226 ↔ P 105739184033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11748798226 = iter 150 105739184033 := by
  decide +kernel
/-- Cell 13 at j = 2489: u = 3235 + 2489*16384 = 40783011, B = 23491014418, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 23491014418 = 1 ∧ iter 152 211419129761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23491014418 ↔ P 211419129761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 29531. -/
theorem cell13_meet : iter 83 23491014418 = iter 83 211419129761 := by
  decide +kernel
/-- Cell 14 at j = 2489: u = 11427 + 2489*32768 = 81570979, B = 46984883986, arrivals 210/256. -/
theorem cell14_arrivals :
    iter 210 46984883986 = 1 ∧ iter 256 422863955873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46984883986 ↔ P 422863955873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 255, value 2. -/
theorem cell14_meet : iter 255 46984883986 = iter 255 422863955873 := by
  decide +kernel
/-- Cell 16 at j = 2489: u = 27811 + 2489*131072 = 326266019, B = 187929227026, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 187929227026 = 1 ∧ iter 182 1691363043233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187929227026 ↔ P 1691363043233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 318206051. -/
theorem cell16_meet : iter 52 187929227026 = iter 52 1691363043233 := by
  decide +kernel
/-- Cell 17 at j = 2489: u = 224419 + 2489*262144 = 652700835, B = 375955681042, arrivals 137/156. -/
theorem cell17_arrivals :
    iter 137 375955681042 = 1 ∧ iter 156 3383601129377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375955681042 ↔ P 3383601129377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 375955681042 ≠ iter k 3383601129377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2489: u = 93347 + 2489*524288 = 1305046179, B = 751706599186, arrivals 111/111. -/
theorem cell18_arrivals :
    iter 111 751706599186 = 1 ∧ iter 111 6765359392673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751706599186 ↔ P 6765359392673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 821. -/
theorem cell18_meet : iter 90 751706599186 = iter 90 6765359392673 := by
  decide +kernel
/-- Cell 28 at j = 2489: u = 409824419 + 2489*452984832 = 1127889071267, B = 649664105049874, arrivals 127/127. -/
theorem cell28_arrivals :
    iter 127 649664105049874 = 1 ∧ iter 127 5846976945448865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649664105049874 ↔ P 5846976945448865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 8047744400. -/
theorem cell28_meet : iter 48 649664105049874 = iter 48 5846976945448865 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2489: [1, 2, 3, 5, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5735314 ≠ iter k 51617825 ∧
    iter k 11473426 ≠ iter k 103260833 ∧
    iter k 22945042 ≠ iter k 206505377 ∧
    iter k 91756306 ≠ iter k 825806753 ∧
    iter k 1468460818 ≠ iter k 13216147361 ∧
    iter k 2936237842 ≠ iter k 26426140577 ∧
    iter k 5872971538 ≠ iter k 52856743841 ∧
    iter k 375955681042 ≠ iter k 3383601129377 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2489
