set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2774.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2774, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2774 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2774.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2774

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










/-- Cell 0 at j = 2774: u = 0 + 2774*2 = 5548, B = 3195730, arrivals 66/66. -/
theorem cell0_arrivals :
    iter 66 3195730 = 1 ∧ iter 66 28761569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3195730 ↔ P 28761569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 40538. -/
theorem cell0_meet : iter 38 3195730 = iter 38 28761569 := by
  decide +kernel
/-- Cell 1 at j = 2774: u = 1 + 2774*4 = 11097, B = 6391954, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 6391954 = 1 ∧ iter 99 57527585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6391954 ↔ P 57527585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 2159723. -/
theorem cell1_meet : iter 19 6391954 = iter 19 57527585 := by
  decide +kernel
/-- Cell 2 at j = 2774: u = 7 + 2774*8 = 22199, B = 12786706, arrivals 84/103. -/
theorem cell2_arrivals :
    iter 84 12786706 = 1 ∧ iter 103 115080353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12786706 ↔ P 115080353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12786706 ≠ iter k 115080353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2774: u = 11 + 2774*16 = 44395, B = 25571602, arrivals 69/169. -/
theorem cell3_arrivals :
    iter 69 25571602 = 1 ∧ iter 169 230144417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25571602 ↔ P 230144417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 25571602 = iter 168 230144417 := by
  decide +kernel
/-- Cell 4 at j = 2774: u = 19 + 2774*32 = 88787, B = 51141394, arrivals 86/243. -/
theorem cell4_arrivals :
    iter 86 51141394 = 1 ∧ iter 243 460272545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51141394 ↔ P 460272545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51141394 ≠ iter k 460272545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2774: u = 3 + 2774*64 = 177539, B = 102262546, arrivals 71/160. -/
theorem cell5_arrivals :
    iter 71 102262546 = 1 ∧ iter 160 920362913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102262546 ↔ P 920362913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102262546 ≠ iter k 920362913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2774: u = 99 + 2774*128 = 355171, B = 204578578, arrivals 104/156. -/
theorem cell6_arrivals :
    iter 104 204578578 = 1 ∧ iter 156 1841207201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204578578 ↔ P 1841207201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 204578578 = iter 155 1841207201 := by
  decide +kernel
/-- Cell 7 at j = 2774: u = 35 + 2774*256 = 710179, B = 409063186, arrivals 173/200. -/
theorem cell7_arrivals :
    iter 173 409063186 = 1 ∧ iter 200 3681568673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409063186 ↔ P 3681568673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 409063186 ≠ iter k 3681568673 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2774: u = 419 + 2774*512 = 1420707, B = 818327314, arrivals 158/74. -/
theorem cell8_arrivals :
    iter 158 818327314 = 1 ∧ iter 74 7364945825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818327314 ↔ P 7364945825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 818327314 = iter 157 7364945825 := by
  decide +kernel
/-- Cell 9 at j = 2774: u = 675 + 2774*1024 = 2841251, B = 1636560658, arrivals 156/175. -/
theorem cell9_arrivals :
    iter 156 1636560658 = 1 ∧ iter 175 14729045921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1636560658 ↔ P 14729045921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1636560658 ≠ iter k 14729045921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2774: u = 163 + 2774*2048 = 5681315, B = 3272437522, arrivals 76/157. -/
theorem cell10_arrivals :
    iter 76 3272437522 = 1 ∧ iter 157 29451937697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3272437522 ↔ P 29451937697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3272437522 ≠ iter k 29451937697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2774: u = 1187 + 2774*4096 = 11363491, B = 6545370898, arrivals 109/166. -/
theorem cell11_arrivals :
    iter 109 6545370898 = 1 ∧ iter 166 58908338081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6545370898 ↔ P 58908338081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6545370898 ≠ iter k 58908338081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2774: u = 7331 + 2774*8192 = 22731939, B = 13093596946, arrivals 110/178. -/
theorem cell12_arrivals :
    iter 110 13093596946 = 1 ∧ iter 178 117842372513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13093596946 ↔ P 117842372513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 13093596946 = iter 177 117842372513 := by
  decide +kernel
/-- Cell 13 at j = 2774: u = 3235 + 2774*16384 = 45452451, B = 26180611858, arrivals 252/252. -/
theorem cell13_arrivals :
    iter 252 26180611858 = 1 ∧ iter 252 235625506721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26180611858 ↔ P 235625506721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 124536404. -/
theorem cell13_meet : iter 41 26180611858 = iter 41 235625506721 := by
  decide +kernel
/-- Cell 14 at j = 2774: u = 11427 + 2774*32768 = 90909859, B = 52364078866, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 52364078866 = 1 ∧ iter 161 471276709793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52364078866 ↔ P 471276709793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 155. -/
theorem cell14_meet : iter 106 52364078866 = iter 106 471276709793 := by
  decide +kernel
/-- Cell 16 at j = 2774: u = 27811 + 2774*131072 = 363621539, B = 209446006546, arrivals 255/171. -/
theorem cell16_arrivals :
    iter 255 209446006546 = 1 ∧ iter 171 1885014058913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209446006546 ↔ P 1885014058913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 254, value 2. -/
theorem cell16_meet : iter 254 209446006546 = iter 254 1885014058913 := by
  decide +kernel
/-- Cell 17 at j = 2774: u = 224419 + 2774*262144 = 727411875, B = 418989240082, arrivals 99/210. -/
theorem cell17_arrivals :
    iter 99 418989240082 = 1 ∧ iter 210 3770903160737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418989240082 ↔ P 3770903160737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 418989240082 ≠ iter k 3770903160737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2774: u = 93347 + 2774*524288 = 1454468259, B = 837773717266, arrivals 173/257. -/
theorem cell18_arrivals :
    iter 173 837773717266 = 1 ∧ iter 257 7539963455393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837773717266 ↔ P 7539963455393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 837773717266 = iter 256 7539963455393 := by
  decide +kernel
/-- Cell 28 at j = 2774: u = 409824419 + 2774*452984832 = 1256989748387, B = 724026095070994, arrivals 243/262. -/
theorem cell28_arrivals :
    iter 243 724026095070994 = 1 ∧ iter 262 6516234855638945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724026095070994 ↔ P 6516234855638945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 724026095070994 ≠ iter k 6516234855638945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2774: [2, 4, 5, 7, 9, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12786706 ≠ iter k 115080353 ∧
    iter k 51141394 ≠ iter k 460272545 ∧
    iter k 102262546 ≠ iter k 920362913 ∧
    iter k 409063186 ≠ iter k 3681568673 ∧
    iter k 1636560658 ≠ iter k 14729045921 ∧
    iter k 3272437522 ≠ iter k 29451937697 ∧
    iter k 6545370898 ≠ iter k 58908338081 ∧
    iter k 418989240082 ≠ iter k 3770903160737 ∧
    iter k 724026095070994 ≠ iter k 6516234855638945 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2774
