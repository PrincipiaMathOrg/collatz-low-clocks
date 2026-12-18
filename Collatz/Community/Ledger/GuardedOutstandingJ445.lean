set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 445.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 445, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 445 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 445.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ445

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










/-- Cell 0 at j = 445: u = 0 + 445*2 = 890, B = 512722, arrivals 54/70. -/
theorem cell0_arrivals :
    iter 54 512722 = 1 ∧ iter 70 4614497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512722 ↔ P 4614497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 2. -/
theorem cell0_meet : iter 69 512722 = iter 69 4614497 := by
  decide +kernel
/-- Cell 1 at j = 445: u = 1 + 445*4 = 1781, B = 1025938, arrivals 71/139. -/
theorem cell1_arrivals :
    iter 71 1025938 = 1 ∧ iter 139 9233441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025938 ↔ P 9233441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 1025938 = iter 138 9233441 := by
  decide +kernel
/-- Cell 2 at j = 445: u = 7 + 445*8 = 3567, B = 2054674, arrivals 75/110. -/
theorem cell2_arrivals :
    iter 75 2054674 = 1 ∧ iter 110 18492065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2054674 ↔ P 18492065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2054674 ≠ iter k 18492065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 445: u = 11 + 445*16 = 7131, B = 4107538, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 4107538 = 1 ∧ iter 111 36967841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4107538 ↔ P 36967841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 292754. -/
theorem cell3_meet : iter 26 4107538 = iter 26 36967841 := by
  decide +kernel
/-- Cell 4 at j = 445: u = 19 + 445*32 = 14259, B = 8213266, arrivals 93/112. -/
theorem cell4_arrivals :
    iter 93 8213266 = 1 ∧ iter 112 73919393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8213266 ↔ P 73919393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8213266 ≠ iter k 73919393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 445: u = 3 + 445*64 = 28483, B = 16406290, arrivals 143/127. -/
theorem cell5_arrivals :
    iter 143 16406290 = 1 ∧ iter 127 147656609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16406290 ↔ P 147656609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 16406290 = iter 142 147656609 := by
  decide +kernel
/-- Cell 6 at j = 445: u = 99 + 445*128 = 57059, B = 32866066, arrivals 114/198. -/
theorem cell6_arrivals :
    iter 114 32866066 = 1 ∧ iter 198 295794593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32866066 ↔ P 295794593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 32866066 = iter 197 295794593 := by
  decide +kernel
/-- Cell 7 at j = 445: u = 35 + 445*256 = 113955, B = 65638162, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 65638162 = 1 ∧ iter 145 590743457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65638162 ↔ P 590743457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 1386119. -/
theorem cell7_meet : iter 23 65638162 = iter 23 590743457 := by
  decide +kernel
/-- Cell 8 at j = 445: u = 419 + 445*512 = 228259, B = 131477266, arrivals 116/154. -/
theorem cell8_arrivals :
    iter 116 131477266 = 1 ∧ iter 154 1183295393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131477266 ↔ P 1183295393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 131477266 = iter 153 1183295393 := by
  decide +kernel
/-- Cell 9 at j = 445: u = 675 + 445*1024 = 456355, B = 262860562, arrivals 98/117. -/
theorem cell9_arrivals :
    iter 98 262860562 = 1 ∧ iter 117 2365745057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262860562 ↔ P 2365745057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 262860562 ≠ iter k 2365745057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 445: u = 163 + 445*2048 = 911523, B = 525037330, arrivals 137/148. -/
theorem cell10_arrivals :
    iter 137 525037330 = 1 ∧ iter 148 4725335969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525037330 ↔ P 4725335969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 525037330 ≠ iter k 4725335969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 445: u = 1187 + 445*4096 = 1823907, B = 1050570514, arrivals 249/249. -/
theorem cell11_arrivals :
    iter 249 1050570514 = 1 ∧ iter 249 9455134625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050570514 ↔ P 9455134625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 81, value 3851003. -/
theorem cell11_meet : iter 81 1050570514 = iter 81 9455134625 := by
  decide +kernel
/-- Cell 12 at j = 445: u = 7331 + 445*8192 = 3652771, B = 2103996178, arrivals 120/166. -/
theorem cell12_arrivals :
    iter 120 2103996178 = 1 ∧ iter 166 18935965601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2103996178 ↔ P 18935965601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 2103996178 = iter 165 18935965601 := by
  decide +kernel
/-- Cell 13 at j = 445: u = 3235 + 445*16384 = 7294115, B = 4201410322, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 4201410322 = 1 ∧ iter 121 37812692897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4201410322 ↔ P 37812692897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 222311. -/
theorem cell13_meet : iter 57 4201410322 = iter 57 37812692897 := by
  decide +kernel
/-- Cell 14 at j = 445: u = 11427 + 445*32768 = 14593187, B = 8405675794, arrivals 190/152. -/
theorem cell14_arrivals :
    iter 190 8405675794 = 1 ∧ iter 152 75651082145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8405675794 ↔ P 75651082145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 8405675794 = iter 189 75651082145 := by
  decide +kernel
/-- Cell 16 at j = 445: u = 27811 + 445*131072 = 58354851, B = 33612394258, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 33612394258 = 1 ∧ iter 124 302511548321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33612394258 ↔ P 302511548321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 790463. -/
theorem cell16_meet : iter 55 33612394258 = iter 55 302511548321 := by
  decide +kernel
/-- Cell 17 at j = 445: u = 224419 + 445*262144 = 116878499, B = 67322015506, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 67322015506 = 1 ∧ iter 125 605898139553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67322015506 ↔ P 605898139553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 59438. -/
theorem cell17_meet : iter 74 67322015506 = iter 74 605898139553 := by
  decide +kernel
/-- Cell 18 at j = 445: u = 93347 + 445*524288 = 233401507, B = 134439268114, arrivals 88/156. -/
theorem cell18_arrivals :
    iter 88 134439268114 = 1 ∧ iter 156 1209953413025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134439268114 ↔ P 1209953413025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 134439268114 = iter 155 1209953413025 := by
  decide +kernel
/-- Cell 28 at j = 445: u = 409824419 + 445*452984832 = 201988074659, B = 116345131003666, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 116345131003666 = 1 ∧ iter 177 1047106179032993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116345131003666 ↔ P 1047106179032993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 81160769. -/
theorem cell28_meet : iter 68 116345131003666 = iter 68 1047106179032993 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 445: [2, 4, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2054674 ≠ iter k 18492065 ∧
    iter k 8213266 ≠ iter k 73919393 ∧
    iter k 262860562 ≠ iter k 2365745057 ∧
    iter k 525037330 ≠ iter k 4725335969 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ445
