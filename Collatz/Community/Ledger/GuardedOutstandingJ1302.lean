set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1302.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1302, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1302 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1302.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1302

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










/-- Cell 0 at j = 1302: u = 0 + 1302*2 = 2604, B = 1499986, arrivals 108/165. -/
theorem cell0_arrivals :
    iter 108 1499986 = 1 ∧ iter 165 13499873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1499986 ↔ P 13499873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1499986 ≠ iter k 13499873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1302: u = 1 + 1302*4 = 5209, B = 3000466, arrivals 93/93. -/
theorem cell1_arrivals :
    iter 93 3000466 = 1 ∧ iter 93 27004193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3000466 ↔ P 27004193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 300386. -/
theorem cell1_meet : iter 16 3000466 = iter 16 27004193 := by
  decide +kernel
/-- Cell 2 at j = 1302: u = 7 + 1302*8 = 10423, B = 6003730, arrivals 167/67. -/
theorem cell2_arrivals :
    iter 167 6003730 = 1 ∧ iter 67 54033569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6003730 ↔ P 54033569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6003730 = iter 166 54033569 := by
  decide +kernel
/-- Cell 3 at j = 1302: u = 11 + 1302*16 = 20843, B = 12005650, arrivals 65/133. -/
theorem cell3_arrivals :
    iter 65 12005650 = 1 ∧ iter 133 108050849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12005650 ↔ P 108050849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 12005650 = iter 132 108050849 := by
  decide +kernel
/-- Cell 4 at j = 1302: u = 19 + 1302*32 = 41683, B = 24009490, arrivals 207/207. -/
theorem cell4_arrivals :
    iter 207 24009490 = 1 ∧ iter 207 216085409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24009490 ↔ P 216085409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 51455. -/
theorem cell4_meet : iter 58 24009490 = iter 58 216085409 := by
  decide +kernel
/-- Cell 5 at j = 1302: u = 3 + 1302*64 = 83331, B = 47998738, arrivals 97/113. -/
theorem cell5_arrivals :
    iter 97 47998738 = 1 ∧ iter 113 431988641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47998738 ↔ P 431988641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 47998738 = iter 112 431988641 := by
  decide +kernel
/-- Cell 6 at j = 1302: u = 99 + 1302*128 = 166755, B = 96050962, arrivals 198/190. -/
theorem cell6_arrivals :
    iter 198 96050962 = 1 ∧ iter 190 864458657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96050962 ↔ P 864458657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 96050962 = iter 197 864458657 := by
  decide +kernel
/-- Cell 7 at j = 1302: u = 35 + 1302*256 = 333347, B = 192007954, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 192007954 = 1 ∧ iter 172 1728071585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192007954 ↔ P 1728071585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 106, value 47. -/
theorem cell7_meet : iter 106 192007954 = iter 106 1728071585 := by
  decide +kernel
/-- Cell 8 at j = 1302: u = 419 + 1302*512 = 667043, B = 384216850, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 384216850 = 1 ∧ iter 200 3457951649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384216850 ↔ P 3457951649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 16283. -/
theorem cell8_meet : iter 70 384216850 = iter 70 3457951649 := by
  decide +kernel
/-- Cell 9 at j = 1302: u = 675 + 1302*1024 = 1333923, B = 768339730, arrivals 169/212. -/
theorem cell9_arrivals :
    iter 169 768339730 = 1 ∧ iter 212 6915057569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768339730 ↔ P 6915057569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 768339730 ≠ iter k 6915057569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1302: u = 163 + 1302*2048 = 2666659, B = 1535995666, arrivals 118/175. -/
theorem cell10_arrivals :
    iter 118 1535995666 = 1 ∧ iter 175 13823960993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1535995666 ↔ P 13823960993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1535995666 ≠ iter k 13823960993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1302: u = 1187 + 1302*4096 = 5334179, B = 3072487186, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 3072487186 = 1 ∧ iter 87 27652384673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3072487186 ↔ P 27652384673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 7698575. -/
theorem cell11_meet : iter 34 3072487186 = iter 34 27652384673 := by
  decide +kernel
/-- Cell 12 at j = 1302: u = 7331 + 1302*8192 = 10673315, B = 6147829522, arrivals 120/204. -/
theorem cell12_arrivals :
    iter 120 6147829522 = 1 ∧ iter 204 55330465697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6147829522 ↔ P 55330465697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6147829522 = iter 203 55330465697 := by
  decide +kernel
/-- Cell 13 at j = 1302: u = 3235 + 1302*16384 = 21335203, B = 12289077010, arrivals 189/197. -/
theorem cell13_arrivals :
    iter 189 12289077010 = 1 ∧ iter 197 110601693089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12289077010 ↔ P 110601693089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 12289077010 = iter 196 110601693089 := by
  decide +kernel
/-- Cell 14 at j = 1302: u = 11427 + 1302*32768 = 42675363, B = 24581009170, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 24581009170 = 1 ∧ iter 179 221229082529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24581009170 ↔ P 221229082529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 2469224. -/
theorem cell14_meet : iter 64 24581009170 = iter 64 221229082529 := by
  decide +kernel
/-- Cell 16 at j = 1302: u = 27811 + 1302*131072 = 170683555, B = 98313727762, arrivals 124/162. -/
theorem cell16_arrivals :
    iter 124 98313727762 = 1 ∧ iter 162 884823549857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98313727762 ↔ P 884823549857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 98313727762 = iter 161 884823549857 := by
  decide +kernel
/-- Cell 17 at j = 1302: u = 224419 + 1302*262144 = 341535907, B = 196724682514, arrivals 117/147. -/
theorem cell17_arrivals :
    iter 117 196724682514 = 1 ∧ iter 147 1770522142625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196724682514 ↔ P 1770522142625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 196724682514 = iter 146 1770522142625 := by
  decide +kernel
/-- Cell 18 at j = 1302: u = 93347 + 1302*524288 = 682716323, B = 393244602130, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 393244602130 = 1 ∧ iter 183 3539201419169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393244602130 ↔ P 3539201419169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 47. -/
theorem cell18_meet : iter 117 393244602130 = iter 117 3539201419169 := by
  decide +kernel
/-- Cell 28 at j = 1302: u = 409824419 + 1302*452984832 = 590196075683, B = 339952939593490, arrivals 123/237. -/
theorem cell28_arrivals :
    iter 123 339952939593490 = 1 ∧ iter 237 3059576456341409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339952939593490 ↔ P 3059576456341409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 339952939593490 = iter 236 3059576456341409 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1302: [0, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1499986 ≠ iter k 13499873 ∧
    iter k 768339730 ≠ iter k 6915057569 ∧
    iter k 1535995666 ≠ iter k 13823960993 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1302
