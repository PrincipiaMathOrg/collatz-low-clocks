set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 389.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 389, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 389 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 389.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ389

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










/-- Cell 0 at j = 389: u = 0 + 389*2 = 778, B = 448210, arrivals 65/149. -/
theorem cell0_arrivals :
    iter 65 448210 = 1 ∧ iter 149 4033889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448210 ↔ P 4033889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 448210 = iter 148 4033889 := by
  decide +kernel
/-- Cell 1 at j = 389: u = 1 + 389*4 = 1557, B = 896914, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 896914 = 1 ∧ iter 123 8072225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896914 ↔ P 8072225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 6401. -/
theorem cell1_meet : iter 42 896914 = iter 42 8072225 := by
  decide +kernel
/-- Cell 2 at j = 389: u = 7 + 389*8 = 3119, B = 1796626, arrivals 86/151. -/
theorem cell2_arrivals :
    iter 86 1796626 = 1 ∧ iter 151 16169633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1796626 ↔ P 16169633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1796626 ≠ iter k 16169633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 389: u = 11 + 389*16 = 6235, B = 3591442, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 3591442 = 1 ∧ iter 152 32322977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3591442 ↔ P 32322977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 16220. -/
theorem cell3_meet : iter 49 3591442 = iter 49 32322977 := by
  decide +kernel
/-- Cell 4 at j = 389: u = 19 + 389*32 = 12467, B = 7181074, arrivals 172/134. -/
theorem cell4_arrivals :
    iter 172 7181074 = 1 ∧ iter 134 64629665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7181074 ↔ P 64629665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 7181074 = iter 171 64629665 := by
  decide +kernel
/-- Cell 5 at j = 389: u = 3 + 389*64 = 24899, B = 14341906, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 14341906 = 1 ∧ iter 116 129077153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14341906 ↔ P 129077153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 207461. -/
theorem cell5_meet : iter 60 14341906 = iter 60 129077153 := by
  decide +kernel
/-- Cell 6 at j = 389: u = 99 + 389*128 = 49891, B = 28737298, arrivals 98/174. -/
theorem cell6_arrivals :
    iter 98 28737298 = 1 ∧ iter 174 258635681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28737298 ↔ P 258635681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 28737298 = iter 173 258635681 := by
  decide +kernel
/-- Cell 7 at j = 389: u = 35 + 389*256 = 99619, B = 57380626, arrivals 156/151. -/
theorem cell7_arrivals :
    iter 156 57380626 = 1 ∧ iter 151 516425633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57380626 ↔ P 516425633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 57380626 ≠ iter k 516425633 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 389: u = 419 + 389*512 = 199587, B = 114962194, arrivals 103/100. -/
theorem cell8_arrivals :
    iter 103 114962194 = 1 ∧ iter 100 1034659745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114962194 ↔ P 1034659745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 114962194 ≠ iter k 1034659745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 389: u = 675 + 389*1024 = 399011, B = 229830418, arrivals 93/101. -/
theorem cell9_arrivals :
    iter 93 229830418 = 1 ∧ iter 101 2068473761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229830418 ↔ P 2068473761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2. -/
theorem cell9_meet : iter 100 229830418 = iter 100 2068473761 := by
  decide +kernel
/-- Cell 10 at j = 389: u = 163 + 389*2048 = 796835, B = 458977042, arrivals 75/121. -/
theorem cell10_arrivals :
    iter 75 458977042 = 1 ∧ iter 121 4130793377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458977042 ↔ P 4130793377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 2. -/
theorem cell10_meet : iter 120 458977042 = iter 120 4130793377 := by
  decide +kernel
/-- Cell 11 at j = 389: u = 1187 + 389*4096 = 1594531, B = 918449938, arrivals 160/152. -/
theorem cell11_arrivals :
    iter 160 918449938 = 1 ∧ iter 152 8266049441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918449938 ↔ P 8266049441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 918449938 = iter 159 8266049441 := by
  decide +kernel
/-- Cell 12 at j = 389: u = 7331 + 389*8192 = 3194019, B = 1839755026, arrivals 161/291. -/
theorem cell12_arrivals :
    iter 161 1839755026 = 1 ∧ iter 291 16557795233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1839755026 ↔ P 16557795233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 290, value 2. -/
theorem cell12_meet : iter 290 1839755026 = iter 290 16557795233 := by
  decide +kernel
/-- Cell 13 at j = 389: u = 3235 + 389*16384 = 6376611, B = 3672928018, arrivals 135/154. -/
theorem cell13_arrivals :
    iter 135 3672928018 = 1 ∧ iter 154 33056352161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3672928018 ↔ P 33056352161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3672928018 ≠ iter k 33056352161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 389: u = 11427 + 389*32768 = 12758179, B = 7348711186, arrivals 163/109. -/
theorem cell14_arrivals :
    iter 163 7348711186 = 1 ∧ iter 109 66138400673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7348711186 ↔ P 66138400673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 7348711186 = iter 162 66138400673 := by
  decide +kernel
/-- Cell 16 at j = 389: u = 27811 + 389*131072 = 51014819, B = 29384535826, arrivals 165/111. -/
theorem cell16_arrivals :
    iter 165 29384535826 = 1 ∧ iter 111 264460822433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29384535826 ↔ P 264460822433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 29384535826 = iter 164 264460822433 := by
  decide +kernel
/-- Cell 17 at j = 389: u = 224419 + 389*262144 = 102198435, B = 58866298642, arrivals 109/177. -/
theorem cell17_arrivals :
    iter 109 58866298642 = 1 ∧ iter 177 529796687777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58866298642 ↔ P 529796687777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 58866298642 = iter 176 529796687777 := by
  decide +kernel
/-- Cell 18 at j = 389: u = 93347 + 389*524288 = 204041379, B = 117527834386, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 117527834386 = 1 ∧ iter 162 1057750509473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117527834386 ↔ P 1057750509473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 94, value 157769. -/
theorem cell18_meet : iter 94 117527834386 = iter 94 1057750509473 := by
  decide +kernel
/-- Cell 28 at j = 389: u = 409824419 + 389*452984832 = 176620924067, B = 101733652262674, arrivals 167/237. -/
theorem cell28_arrivals :
    iter 167 101733652262674 = 1 ∧ iter 237 915602870364065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101733652262674 ↔ P 915602870364065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 101733652262674 = iter 236 915602870364065 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 389: [2, 7, 8, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1796626 ≠ iter k 16169633 ∧
    iter k 57380626 ≠ iter k 516425633 ∧
    iter k 114962194 ≠ iter k 1034659745 ∧
    iter k 3672928018 ≠ iter k 33056352161 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ389
