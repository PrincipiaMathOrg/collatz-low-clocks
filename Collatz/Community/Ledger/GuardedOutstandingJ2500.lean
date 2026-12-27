set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2500.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2500, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2500 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2500.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2500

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










/-- Cell 0 at j = 2500: u = 0 + 2500*2 = 5000, B = 2880082, arrivals 82/169. -/
theorem cell0_arrivals :
    iter 82 2880082 = 1 ∧ iter 169 25920737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2880082 ↔ P 25920737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2880082 ≠ iter k 25920737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2500: u = 1 + 2500*4 = 10001, B = 5760658, arrivals 94/67. -/
theorem cell1_arrivals :
    iter 94 5760658 = 1 ∧ iter 67 51845921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5760658 ↔ P 51845921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5760658 ≠ iter k 51845921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2500: u = 7 + 2500*8 = 20007, B = 11524114, arrivals 68/133. -/
theorem cell2_arrivals :
    iter 68 11524114 = 1 ∧ iter 133 103717025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11524114 ↔ P 103717025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11524114 ≠ iter k 103717025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2500: u = 11 + 2500*16 = 40011, B = 23046418, arrivals 180/153. -/
theorem cell3_arrivals :
    iter 180 23046418 = 1 ∧ iter 153 207417761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23046418 ↔ P 207417761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23046418 ≠ iter k 207417761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2500: u = 19 + 2500*32 = 80019, B = 46091026, arrivals 86/154. -/
theorem cell4_arrivals :
    iter 86 46091026 = 1 ∧ iter 154 414819233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46091026 ↔ P 414819233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 46091026 = iter 153 414819233 := by
  decide +kernel
/-- Cell 5 at j = 2500: u = 3 + 2500*64 = 160003, B = 92161810, arrivals 228/87. -/
theorem cell5_arrivals :
    iter 228 92161810 = 1 ∧ iter 87 829456289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92161810 ↔ P 829456289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92161810 ≠ iter k 829456289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2500: u = 99 + 2500*128 = 320099, B = 184377106, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 184377106 = 1 ∧ iter 145 1659393953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184377106 ↔ P 1659393953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 821306. -/
theorem cell6_meet : iter 30 184377106 = iter 30 1659393953 := by
  decide +kernel
/-- Cell 7 at j = 2500: u = 35 + 2500*256 = 640035, B = 368660242, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 368660242 = 1 ∧ iter 89 3317942177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368660242 ↔ P 3317942177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36907652. -/
theorem cell7_meet : iter 16 368660242 = iter 16 3317942177 := by
  decide +kernel
/-- Cell 8 at j = 2500: u = 419 + 2500*512 = 1280419, B = 737521426, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 737521426 = 1 ∧ iter 158 6637692833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737521426 ↔ P 6637692833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 911. -/
theorem cell8_meet : iter 129 737521426 = iter 129 6637692833 := by
  decide +kernel
/-- Cell 9 at j = 2500: u = 675 + 2500*1024 = 2560675, B = 1474948882, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1474948882 = 1 ∧ iter 102 13274539937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1474948882 ↔ P 13274539937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 14782817. -/
theorem cell9_meet : iter 32 1474948882 = iter 32 13274539937 := by
  decide +kernel
/-- Cell 10 at j = 2500: u = 163 + 2500*2048 = 5120163, B = 2949213970, arrivals 141/233. -/
theorem cell10_arrivals :
    iter 141 2949213970 = 1 ∧ iter 233 26542925729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2949213970 ↔ P 26542925729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 232, value 2. -/
theorem cell10_meet : iter 232 2949213970 = iter 232 26542925729 := by
  decide +kernel
/-- Cell 11 at j = 2500: u = 1187 + 2500*4096 = 10241187, B = 5898923794, arrivals 145/104. -/
theorem cell11_arrivals :
    iter 145 5898923794 = 1 ∧ iter 104 53090314145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5898923794 ↔ P 53090314145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5898923794 ≠ iter k 53090314145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2500: u = 7331 + 2500*8192 = 20487331, B = 11800702738, arrivals 78/162. -/
theorem cell12_arrivals :
    iter 78 11800702738 = 1 ∧ iter 162 106206324641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11800702738 ↔ P 106206324641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11800702738 = iter 161 106206324641 := by
  decide +kernel
/-- Cell 13 at j = 2500: u = 3235 + 2500*16384 = 40963235, B = 23594823442, arrivals 190/217. -/
theorem cell13_arrivals :
    iter 190 23594823442 = 1 ∧ iter 217 212353410977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23594823442 ↔ P 212353410977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23594823442 ≠ iter k 212353410977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2500: u = 11427 + 2500*32768 = 81931427, B = 47192502034, arrivals 237/148. -/
theorem cell14_arrivals :
    iter 237 47192502034 = 1 ∧ iter 148 424732518305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47192502034 ↔ P 424732518305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47192502034 ≠ iter k 424732518305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2500: u = 27811 + 2500*131072 = 327707811, B = 188759699218, arrivals 239/239. -/
theorem cell16_arrivals :
    iter 239 188759699218 = 1 ∧ iter 239 1698837292961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188759699218 ↔ P 1698837292961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 798129350. -/
theorem cell16_meet : iter 38 188759699218 = iter 38 1698837292961 := by
  decide +kernel
/-- Cell 17 at j = 2500: u = 224419 + 2500*262144 = 655584419, B = 377616625426, arrivals 151/137. -/
theorem cell17_arrivals :
    iter 151 377616625426 = 1 ∧ iter 137 3398549628833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377616625426 ↔ P 3398549628833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 150, value 2. -/
theorem cell17_meet : iter 150 377616625426 = iter 150 3398549628833 := by
  decide +kernel
/-- Cell 18 at j = 2500: u = 93347 + 2500*524288 = 1310813347, B = 755028487954, arrivals 168/152. -/
theorem cell18_arrivals :
    iter 168 755028487954 = 1 ∧ iter 152 6795256391585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755028487954 ↔ P 6795256391585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 755028487954 = iter 167 6795256391585 := by
  decide +kernel
/-- Cell 28 at j = 2500: u = 409824419 + 2500*452984832 = 1132871904419, B = 652534216945426, arrivals 162/143. -/
theorem cell28_arrivals :
    iter 162 652534216945426 = 1 ∧ iter 143 5872807952508833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652534216945426 ↔ P 5872807952508833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 652534216945426 ≠ iter k 5872807952508833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2500: [0, 1, 2, 3, 5, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2880082 ≠ iter k 25920737 ∧
    iter k 5760658 ≠ iter k 51845921 ∧
    iter k 11524114 ≠ iter k 103717025 ∧
    iter k 23046418 ≠ iter k 207417761 ∧
    iter k 92161810 ≠ iter k 829456289 ∧
    iter k 5898923794 ≠ iter k 53090314145 ∧
    iter k 23594823442 ≠ iter k 212353410977 ∧
    iter k 47192502034 ≠ iter k 424732518305 ∧
    iter k 652534216945426 ≠ iter k 5872807952508833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2500
