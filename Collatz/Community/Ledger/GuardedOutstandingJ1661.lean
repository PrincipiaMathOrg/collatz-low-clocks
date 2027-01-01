set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1661.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1661, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1661 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1661.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1661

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










/-- Cell 0 at j = 1661: u = 0 + 1661*2 = 3322, B = 1913554, arrivals 56/205. -/
theorem cell0_arrivals :
    iter 56 1913554 = 1 ∧ iter 205 17221985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1913554 ↔ P 17221985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1913554 ≠ iter k 17221985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1661: u = 1 + 1661*4 = 6645, B = 3827602, arrivals 57/160. -/
theorem cell1_arrivals :
    iter 57 3827602 = 1 ∧ iter 160 34448417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3827602 ↔ P 34448417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3827602 ≠ iter k 34448417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1661: u = 7 + 1661*8 = 13295, B = 7658002, arrivals 161/142. -/
theorem cell2_arrivals :
    iter 161 7658002 = 1 ∧ iter 142 68922017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7658002 ↔ P 68922017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7658002 ≠ iter k 68922017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1661: u = 11 + 1661*16 = 26587, B = 15314194, arrivals 143/116. -/
theorem cell3_arrivals :
    iter 143 15314194 = 1 ∧ iter 116 137827745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15314194 ↔ P 137827745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15314194 ≠ iter k 137827745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1661: u = 19 + 1661*32 = 53171, B = 30626578, arrivals 117/201. -/
theorem cell4_arrivals :
    iter 117 30626578 = 1 ∧ iter 201 275639201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30626578 ↔ P 275639201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 200, value 2. -/
theorem cell4_meet : iter 200 30626578 = iter 200 275639201 := by
  decide +kernel
/-- Cell 5 at j = 1661: u = 3 + 1661*64 = 106307, B = 61232914, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 61232914 = 1 ∧ iter 164 551096225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61232914 ↔ P 551096225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 1298. -/
theorem cell5_meet : iter 71 61232914 = iter 71 551096225 := by
  decide +kernel
/-- Cell 6 at j = 1661: u = 99 + 1661*128 = 212707, B = 122519314, arrivals 165/165. -/
theorem cell6_arrivals :
    iter 165 122519314 = 1 ∧ iter 165 1102673825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122519314 ↔ P 1102673825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 1091522. -/
theorem cell6_meet : iter 29 122519314 = iter 29 1102673825 := by
  decide +kernel
/-- Cell 7 at j = 1661: u = 35 + 1661*256 = 425251, B = 244944658, arrivals 139/147. -/
theorem cell7_arrivals :
    iter 139 244944658 = 1 ∧ iter 147 2204501921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244944658 ↔ P 2204501921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 146, value 2. -/
theorem cell7_meet : iter 146 244944658 = iter 146 2204501921 := by
  decide +kernel
/-- Cell 8 at j = 1661: u = 419 + 1661*512 = 850851, B = 490090258, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 490090258 = 1 ∧ iter 110 4410812321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490090258 ↔ P 4410812321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 2072243. -/
theorem cell8_meet : iter 38 490090258 = iter 38 4410812321 := by
  decide +kernel
/-- Cell 9 at j = 1661: u = 675 + 1661*1024 = 1701539, B = 980086546, arrivals 122/214. -/
theorem cell9_arrivals :
    iter 122 980086546 = 1 ∧ iter 214 8820778913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980086546 ↔ P 8820778913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 980086546 = iter 213 8820778913 := by
  decide +kernel
/-- Cell 10 at j = 1661: u = 163 + 1661*2048 = 3401891, B = 1959489298, arrivals 234/142. -/
theorem cell10_arrivals :
    iter 234 1959489298 = 1 ∧ iter 142 17635403681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1959489298 ↔ P 17635403681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 233, value 2. -/
theorem cell10_meet : iter 233 1959489298 = iter 233 17635403681 := by
  decide +kernel
/-- Cell 11 at j = 1661: u = 1187 + 1661*4096 = 6804643, B = 3919474450, arrivals 208/170. -/
theorem cell11_arrivals :
    iter 208 3919474450 = 1 ∧ iter 170 35275270049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3919474450 ↔ P 35275270049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 207, value 2. -/
theorem cell11_meet : iter 207 3919474450 = iter 207 35275270049 := by
  decide +kernel
/-- Cell 12 at j = 1661: u = 7331 + 1661*8192 = 13614243, B = 7841804050, arrivals 114/217. -/
theorem cell12_arrivals :
    iter 114 7841804050 = 1 ∧ iter 217 70576236449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7841804050 ↔ P 70576236449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7841804050 ≠ iter k 70576236449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1661: u = 3235 + 1661*16384 = 27217059, B = 15677026066, arrivals 210/237. -/
theorem cell13_arrivals :
    iter 210 15677026066 = 1 ∧ iter 237 141093234593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15677026066 ↔ P 141093234593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15677026066 ≠ iter k 141093234593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1661: u = 11427 + 1661*32768 = 54439075, B = 31356907282, arrivals 211/173. -/
theorem cell14_arrivals :
    iter 211 31356907282 = 1 ∧ iter 173 282212165537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31356907282 ↔ P 282212165537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 210, value 2. -/
theorem cell14_meet : iter 210 31356907282 = iter 210 282212165537 := by
  decide +kernel
/-- Cell 16 at j = 1661: u = 27811 + 1661*131072 = 217738403, B = 125417320210, arrivals 213/297. -/
theorem cell16_arrivals :
    iter 213 125417320210 = 1 ∧ iter 297 1128755881889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125417320210 ↔ P 1128755881889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 296, value 2. -/
theorem cell16_meet : iter 296 125417320210 = iter 296 1128755881889 := by
  decide +kernel
/-- Cell 17 at j = 1661: u = 224419 + 1661*262144 = 435645603, B = 250931867410, arrivals 152/279. -/
theorem cell17_arrivals :
    iter 152 250931867410 = 1 ∧ iter 279 2258386806689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250931867410 ↔ P 2258386806689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 250931867410 ≠ iter k 2258386806689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1661: u = 93347 + 1661*524288 = 870935715, B = 501658971922, arrivals 242/185. -/
theorem cell18_arrivals :
    iter 242 501658971922 = 1 ∧ iter 185 4514930747297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501658971922 ↔ P 4514930747297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 501658971922 ≠ iter k 4514930747297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1661: u = 409824419 + 1661*452984832 = 752817630371, B = 433622955093778, arrivals 174/242. -/
theorem cell28_arrivals :
    iter 174 433622955093778 = 1 ∧ iter 242 3902606595844001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433622955093778 ↔ P 3902606595844001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 433622955093778 = iter 241 3902606595844001 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1661: [0, 1, 2, 3, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1913554 ≠ iter k 17221985 ∧
    iter k 3827602 ≠ iter k 34448417 ∧
    iter k 7658002 ≠ iter k 68922017 ∧
    iter k 15314194 ≠ iter k 137827745 ∧
    iter k 7841804050 ≠ iter k 70576236449 ∧
    iter k 15677026066 ≠ iter k 141093234593 ∧
    iter k 250931867410 ≠ iter k 2258386806689 ∧
    iter k 501658971922 ≠ iter k 4514930747297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1661
