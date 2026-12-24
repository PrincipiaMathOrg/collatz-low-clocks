set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2142.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2142, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2142 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2142.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2142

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










/-- Cell 0 at j = 2142: u = 0 + 2142*2 = 4284, B = 2467666, arrivals 96/61. -/
theorem cell0_arrivals :
    iter 96 2467666 = 1 ∧ iter 61 22208993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2467666 ↔ P 22208993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2467666 ≠ iter k 22208993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2142: u = 1 + 2142*4 = 8569, B = 4935826, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 4935826 = 1 ∧ iter 127 44422433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4935826 ↔ P 44422433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 911. -/
theorem cell1_meet : iter 98 4935826 = iter 98 44422433 := by
  decide +kernel
/-- Cell 2 at j = 2142: u = 7 + 2142*8 = 17143, B = 9874450, arrivals 63/266. -/
theorem cell2_arrivals :
    iter 63 9874450 = 1 ∧ iter 266 88870049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9874450 ↔ P 88870049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9874450 ≠ iter k 88870049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2142: u = 11 + 2142*16 = 34283, B = 19747090, arrivals 145/99. -/
theorem cell3_arrivals :
    iter 145 19747090 = 1 ∧ iter 99 177723809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19747090 ↔ P 177723809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 19747090 = iter 144 177723809 := by
  decide +kernel
/-- Cell 4 at j = 2142: u = 19 + 2142*32 = 68563, B = 39492370, arrivals 100/114. -/
theorem cell4_arrivals :
    iter 100 39492370 = 1 ∧ iter 114 355431329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39492370 ↔ P 355431329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 39492370 = iter 113 355431329 := by
  decide +kernel
/-- Cell 5 at j = 2142: u = 3 + 2142*64 = 137091, B = 78964498, arrivals 147/115. -/
theorem cell5_arrivals :
    iter 147 78964498 = 1 ∧ iter 115 710680481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78964498 ↔ P 710680481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 78964498 = iter 146 710680481 := by
  decide +kernel
/-- Cell 6 at j = 2142: u = 99 + 2142*128 = 274275, B = 157982482, arrivals 140/116. -/
theorem cell6_arrivals :
    iter 140 157982482 = 1 ∧ iter 116 1421842337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157982482 ↔ P 1421842337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 157982482 = iter 139 1421842337 := by
  decide +kernel
/-- Cell 7 at j = 2142: u = 35 + 2142*256 = 548387, B = 315870994, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 315870994 = 1 ∧ iter 149 2842838945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315870994 ↔ P 2842838945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 77, value 76241. -/
theorem cell7_meet : iter 77 315870994 = iter 77 2842838945 := by
  decide +kernel
/-- Cell 8 at j = 2142: u = 419 + 2142*512 = 1097123, B = 631942930, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 631942930 = 1 ∧ iter 118 5687486369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631942930 ↔ P 5687486369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 71173856. -/
theorem cell8_meet : iter 19 631942930 = iter 19 5687486369 := by
  decide +kernel
/-- Cell 9 at j = 2142: u = 675 + 2142*1024 = 2194083, B = 1263791890, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1263791890 = 1 ∧ iter 119 11374127009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263791890 ↔ P 11374127009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 108, value 227. -/
theorem cell9_meet : iter 108 1263791890 = iter 108 11374127009 := by
  decide +kernel
/-- Cell 10 at j = 2142: u = 163 + 2142*2048 = 4386979, B = 2526899986, arrivals 106/106. -/
theorem cell10_arrivals :
    iter 106 2526899986 = 1 ∧ iter 106 22742099873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2526899986 ↔ P 22742099873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 500834. -/
theorem cell10_meet : iter 44 2526899986 = iter 44 22742099873 := by
  decide +kernel
/-- Cell 11 at j = 2142: u = 1187 + 2142*4096 = 8774819, B = 5054295826, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 5054295826 = 1 ∧ iter 137 45488662433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5054295826 ↔ P 45488662433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 40025414. -/
theorem cell11_meet : iter 26 5054295826 = iter 26 45488662433 := by
  decide +kernel
/-- Cell 12 at j = 2142: u = 7331 + 2142*8192 = 17554595, B = 10111446802, arrivals 108/108. -/
theorem cell12_arrivals :
    iter 108 10111446802 = 1 ∧ iter 108 91003021217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10111446802 ↔ P 91003021217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 98, value 11. -/
theorem cell12_meet : iter 98 10111446802 = iter 98 91003021217 := by
  decide +kernel
/-- Cell 13 at j = 2142: u = 3235 + 2142*16384 = 35097763, B = 20216311570, arrivals 231/231. -/
theorem cell13_arrivals :
    iter 231 20216311570 = 1 ∧ iter 231 181946804129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20216311570 ↔ P 181946804129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 256440836. -/
theorem cell13_meet : iter 38 20216311570 = iter 38 181946804129 := by
  decide +kernel
/-- Cell 14 at j = 2142: u = 11427 + 2142*32768 = 70200483, B = 40435478290, arrivals 213/213. -/
theorem cell14_arrivals :
    iter 213 40435478290 = 1 ∧ iter 213 363919304609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40435478290 ↔ P 363919304609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 1285193. -/
theorem cell14_meet : iter 72 40435478290 = iter 72 363919304609 := by
  decide +kernel
/-- Cell 16 at j = 2142: u = 27811 + 2142*131072 = 280784035, B = 161731604242, arrivals 93/126. -/
theorem cell16_arrivals :
    iter 93 161731604242 = 1 ∧ iter 126 1455584438177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161731604242 ↔ P 1455584438177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 161731604242 ≠ iter k 1455584438177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2142: u = 224419 + 2142*262144 = 561736867, B = 323560435474, arrivals 113/216. -/
theorem cell17_arrivals :
    iter 113 323560435474 = 1 ∧ iter 216 2912043919265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323560435474 ↔ P 2912043919265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 323560435474 ≠ iter k 2912043919265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2142: u = 93347 + 2142*524288 = 1123118243, B = 646916108050, arrivals 144/301. -/
theorem cell18_arrivals :
    iter 144 646916108050 = 1 ∧ iter 301 5822244972449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646916108050 ↔ P 5822244972449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 646916108050 ≠ iter k 5822244972449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2142: u = 409824419 + 2142*452984832 = 970703334563, B = 559125120708370, arrivals 287/233. -/
theorem cell28_arrivals :
    iter 287 559125120708370 = 1 ∧ iter 233 5032126086375329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559125120708370 ↔ P 5032126086375329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 559125120708370 = iter 286 5032126086375329 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2142: [0, 2, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2467666 ≠ iter k 22208993 ∧
    iter k 9874450 ≠ iter k 88870049 ∧
    iter k 161731604242 ≠ iter k 1455584438177 ∧
    iter k 323560435474 ≠ iter k 2912043919265 ∧
    iter k 646916108050 ≠ iter k 5822244972449 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2142
