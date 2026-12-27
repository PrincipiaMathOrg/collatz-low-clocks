set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2234.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2234, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2234 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2234.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2234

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










/-- Cell 0 at j = 2234: u = 0 + 2234*2 = 4468, B = 2573650, arrivals 142/153. -/
theorem cell0_arrivals :
    iter 142 2573650 = 1 ∧ iter 153 23162849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2573650 ↔ P 23162849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2573650 ≠ iter k 23162849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2234: u = 1 + 2234*4 = 8937, B = 5147794, arrivals 154/154. -/
theorem cell1_arrivals :
    iter 154 5147794 = 1 ∧ iter 154 46330145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5147794 ↔ P 46330145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 163064. -/
theorem cell1_meet : iter 24 5147794 = iter 24 46330145 := by
  decide +kernel
/-- Cell 2 at j = 2234: u = 7 + 2234*8 = 17879, B = 10298386, arrivals 144/144. -/
theorem cell2_arrivals :
    iter 144 10298386 = 1 ∧ iter 144 92685473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10298386 ↔ P 92685473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 47. -/
theorem cell2_meet : iter 78 10298386 = iter 78 92685473 := by
  decide +kernel
/-- Cell 3 at j = 2234: u = 11 + 2234*16 = 35755, B = 20594962, arrivals 88/156. -/
theorem cell3_arrivals :
    iter 88 20594962 = 1 ∧ iter 156 185354657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20594962 ↔ P 185354657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 20594962 = iter 155 185354657 := by
  decide +kernel
/-- Cell 4 at j = 2234: u = 19 + 2234*32 = 71507, B = 41188114, arrivals 57/184. -/
theorem cell4_arrivals :
    iter 57 41188114 = 1 ∧ iter 184 370693025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41188114 ↔ P 370693025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41188114 ≠ iter k 370693025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2234: u = 3 + 2234*64 = 142979, B = 82355986, arrivals 147/90. -/
theorem cell5_arrivals :
    iter 147 82355986 = 1 ∧ iter 90 741203873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82355986 ↔ P 741203873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82355986 ≠ iter k 741203873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2234: u = 99 + 2234*128 = 286051, B = 164765458, arrivals 143/91. -/
theorem cell6_arrivals :
    iter 143 164765458 = 1 ∧ iter 91 1482889121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164765458 ↔ P 1482889121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 164765458 = iter 142 1482889121 := by
  decide +kernel
/-- Cell 7 at j = 2234: u = 35 + 2234*256 = 571939, B = 329436946, arrivals 233/233. -/
theorem cell7_arrivals :
    iter 233 329436946 = 1 ∧ iter 233 2964932513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329436946 ↔ P 2964932513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 11739782. -/
theorem cell7_meet : iter 27 329436946 = iter 27 2964932513 := by
  decide +kernel
/-- Cell 8 at j = 2234: u = 419 + 2234*512 = 1144227, B = 659074834, arrivals 253/253. -/
theorem cell8_arrivals :
    iter 253 659074834 = 1 ∧ iter 253 5931673505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659074834 ↔ P 5931673505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 4180133. -/
theorem cell8_meet : iter 39 659074834 = iter 39 5931673505 := by
  decide +kernel
/-- Cell 9 at j = 2234: u = 675 + 2234*1024 = 2288291, B = 1318055698, arrivals 116/162. -/
theorem cell9_arrivals :
    iter 116 1318055698 = 1 ∧ iter 162 11862501281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1318055698 ↔ P 11862501281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1318055698 = iter 161 11862501281 := by
  decide +kernel
/-- Cell 10 at j = 2234: u = 163 + 2234*2048 = 4575395, B = 2635427602, arrivals 95/152. -/
theorem cell10_arrivals :
    iter 95 2635427602 = 1 ∧ iter 152 23718848417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2635427602 ↔ P 23718848417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2635427602 ≠ iter k 23718848417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2234: u = 1187 + 2234*4096 = 9151651, B = 5271351058, arrivals 191/191. -/
theorem cell11_arrivals :
    iter 191 5271351058 = 1 ∧ iter 191 47442159521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5271351058 ↔ P 47442159521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 62616440. -/
theorem cell11_meet : iter 27 5271351058 = iter 27 47442159521 := by
  decide +kernel
/-- Cell 12 at j = 2234: u = 7331 + 2234*8192 = 18308259, B = 10545557266, arrivals 219/97. -/
theorem cell12_arrivals :
    iter 219 10545557266 = 1 ∧ iter 97 94910015393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10545557266 ↔ P 94910015393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10545557266 = iter 218 94910015393 := by
  decide +kernel
/-- Cell 13 at j = 2234: u = 3235 + 2234*16384 = 36605091, B = 21084532498, arrivals 174/136. -/
theorem cell13_arrivals :
    iter 174 21084532498 = 1 ∧ iter 136 189760792481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21084532498 ↔ P 189760792481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 21084532498 = iter 173 189760792481 := by
  decide +kernel
/-- Cell 14 at j = 2234: u = 11427 + 2234*32768 = 73215139, B = 42171920146, arrivals 164/194. -/
theorem cell14_arrivals :
    iter 164 42171920146 = 1 ∧ iter 194 379547281313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42171920146 ↔ P 379547281313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 42171920146 = iter 193 379547281313 := by
  decide +kernel
/-- Cell 16 at j = 2234: u = 27811 + 2234*131072 = 292842659, B = 168677371666, arrivals 196/242. -/
theorem cell16_arrivals :
    iter 196 168677371666 = 1 ∧ iter 242 1518096344993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168677371666 ↔ P 1518096344993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 241, value 2. -/
theorem cell16_meet : iter 241 168677371666 = iter 241 1518096344993 := by
  decide +kernel
/-- Cell 17 at j = 2234: u = 224419 + 2234*262144 = 585854115, B = 337451970322, arrivals 159/224. -/
theorem cell17_arrivals :
    iter 159 337451970322 = 1 ∧ iter 224 3037067732897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337451970322 ↔ P 3037067732897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 337451970322 ≠ iter k 3037067732897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2234: u = 93347 + 2234*524288 = 1171352739, B = 674699177746, arrivals 244/290. -/
theorem cell18_arrivals :
    iter 244 674699177746 = 1 ∧ iter 290 6072292599713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674699177746 ↔ P 6072292599713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 289, value 2. -/
theorem cell18_meet : iter 289 674699177746 = iter 289 6072292599713 := by
  decide +kernel
/-- Cell 28 at j = 2234: u = 409824419 + 2234*452984832 = 1012377939107, B = 583129692925714, arrivals 268/230. -/
theorem cell28_arrivals :
    iter 268 583129692925714 = 1 ∧ iter 230 5248167236331425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583129692925714 ↔ P 5248167236331425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 583129692925714 = iter 267 5248167236331425 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2234: [0, 4, 5, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2573650 ≠ iter k 23162849 ∧
    iter k 41188114 ≠ iter k 370693025 ∧
    iter k 82355986 ≠ iter k 741203873 ∧
    iter k 2635427602 ≠ iter k 23718848417 ∧
    iter k 337451970322 ≠ iter k 3037067732897 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2234
