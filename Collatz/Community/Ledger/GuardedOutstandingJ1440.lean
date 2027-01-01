set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1440.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1440, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1440 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1440.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1440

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










/-- Cell 0 at j = 1440: u = 0 + 1440*2 = 2880, B = 1658962, arrivals 78/154. -/
theorem cell0_arrivals :
    iter 78 1658962 = 1 ∧ iter 154 14930657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1658962 ↔ P 14930657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1658962 = iter 153 14930657 := by
  decide +kernel
/-- Cell 1 at j = 1440: u = 1 + 1440*4 = 5761, B = 3318418, arrivals 71/155. -/
theorem cell1_arrivals :
    iter 71 3318418 = 1 ∧ iter 155 29865761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3318418 ↔ P 29865761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3318418 = iter 154 29865761 := by
  decide +kernel
/-- Cell 2 at j = 1440: u = 7 + 1440*8 = 11527, B = 6639634, arrivals 61/99. -/
theorem cell2_arrivals :
    iter 61 6639634 = 1 ∧ iter 99 59756705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6639634 ↔ P 59756705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 2. -/
theorem cell2_meet : iter 98 6639634 = iter 98 59756705 := by
  decide +kernel
/-- Cell 3 at j = 1440: u = 11 + 1440*16 = 23051, B = 13277458, arrivals 119/95. -/
theorem cell3_arrivals :
    iter 119 13277458 = 1 ∧ iter 95 119497121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13277458 ↔ P 119497121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 13277458 = iter 118 119497121 := by
  decide +kernel
/-- Cell 4 at j = 1440: u = 19 + 1440*32 = 46099, B = 26553106, arrivals 166/158. -/
theorem cell4_arrivals :
    iter 166 26553106 = 1 ∧ iter 158 238977953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26553106 ↔ P 238977953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 165, value 2. -/
theorem cell4_meet : iter 165 26553106 = iter 165 238977953 := by
  decide +kernel
/-- Cell 5 at j = 1440: u = 3 + 1440*64 = 92163, B = 53085970, arrivals 186/186. -/
theorem cell5_arrivals :
    iter 186 53085970 = 1 ∧ iter 186 477773729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53085970 ↔ P 477773729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 30268262. -/
theorem cell5_meet : iter 23 53085970 = iter 23 477773729 := by
  decide +kernel
/-- Cell 6 at j = 1440: u = 99 + 1440*128 = 184419, B = 106225426, arrivals 187/179. -/
theorem cell6_arrivals :
    iter 187 106225426 = 1 ∧ iter 179 956028833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106225426 ↔ P 956028833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 186, value 2. -/
theorem cell6_meet : iter 186 106225426 = iter 186 956028833 := by
  decide +kernel
/-- Cell 7 at j = 1440: u = 35 + 1440*256 = 368675, B = 212356882, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 212356882 = 1 ∧ iter 161 1911211937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212356882 ↔ P 1911211937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21259667. -/
theorem cell7_meet : iter 16 212356882 = iter 16 1911211937 := by
  decide +kernel
/-- Cell 8 at j = 1440: u = 419 + 1440*512 = 737699, B = 424914706, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 424914706 = 1 ∧ iter 181 3824232353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424914706 ↔ P 3824232353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 31904588. -/
theorem cell8_meet : iter 18 424914706 = iter 18 3824232353 := by
  decide +kernel
/-- Cell 9 at j = 1440: u = 675 + 1440*1024 = 1475235, B = 849735442, arrivals 125/136. -/
theorem cell9_arrivals :
    iter 125 849735442 = 1 ∧ iter 136 7647618977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849735442 ↔ P 7647618977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 849735442 ≠ iter k 7647618977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1440: u = 163 + 1440*2048 = 2949283, B = 1698787090, arrivals 172/267. -/
theorem cell10_arrivals :
    iter 172 1698787090 = 1 ∧ iter 267 15289083809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1698787090 ↔ P 15289083809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1698787090 ≠ iter k 15289083809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1440: u = 1187 + 1440*4096 = 5899427, B = 3398070034, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 3398070034 = 1 ∧ iter 165 30582630305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3398070034 ↔ P 30582630305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 12818. -/
theorem cell11_meet : iter 83 3398070034 = iter 83 30582630305 := by
  decide +kernel
/-- Cell 12 at j = 1440: u = 7331 + 1440*8192 = 11803811, B = 6798995218, arrivals 128/193. -/
theorem cell12_arrivals :
    iter 128 6798995218 = 1 ∧ iter 193 61190956961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6798995218 ↔ P 61190956961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6798995218 ≠ iter k 61190956961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1440: u = 3235 + 1440*16384 = 23596195, B = 13591408402, arrivals 167/137. -/
theorem cell13_arrivals :
    iter 167 13591408402 = 1 ∧ iter 137 122322675617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13591408402 ↔ P 122322675617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 13591408402 = iter 166 122322675617 := by
  decide +kernel
/-- Cell 14 at j = 1440: u = 11427 + 1440*32768 = 47197347, B = 27185671954, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 27185671954 = 1 ∧ iter 168 244671047585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27185671954 ↔ P 244671047585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 1618292. -/
theorem cell14_meet : iter 60 27185671954 = iter 60 244671047585 := by
  decide +kernel
/-- Cell 16 at j = 1440: u = 27811 + 1440*131072 = 188771491, B = 108732378898, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 108732378898 = 1 ∧ iter 132 978591410081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108732378898 ↔ P 978591410081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 17260139. -/
theorem cell16_meet : iter 57 108732378898 = iter 57 978591410081 := by
  decide +kernel
/-- Cell 17 at j = 1440: u = 224419 + 1440*262144 = 377711779, B = 217561984786, arrivals 198/236. -/
theorem cell17_arrivals :
    iter 198 217561984786 = 1 ∧ iter 236 1958057863073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217561984786 ↔ P 1958057863073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 217561984786 = iter 235 1958057863073 := by
  decide +kernel
/-- Cell 18 at j = 1440: u = 93347 + 1440*524288 = 755068067, B = 434919206674, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 434919206674 = 1 ∧ iter 172 3914272860065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434919206674 ↔ P 3914272860065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 28733771. -/
theorem cell18_meet : iter 44 434919206674 = iter 44 3914272860065 := by
  decide +kernel
/-- Cell 28 at j = 1440: u = 409824419 + 1440*452984832 = 652707982499, B = 375959797919506, arrivals 204/199. -/
theorem cell28_arrivals :
    iter 204 375959797919506 = 1 ∧ iter 199 3383638181275553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375959797919506 ↔ P 3383638181275553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 375959797919506 ≠ iter k 3383638181275553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1440: [9, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 849735442 ≠ iter k 7647618977 ∧
    iter k 1698787090 ≠ iter k 15289083809 ∧
    iter k 6798995218 ≠ iter k 61190956961 ∧
    iter k 375959797919506 ≠ iter k 3383638181275553 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1440
