set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2768.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2768, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2768 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2768.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2768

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










/-- Cell 0 at j = 2768: u = 0 + 2768*2 = 5536, B = 3188818, arrivals 147/166. -/
theorem cell0_arrivals :
    iter 147 3188818 = 1 ∧ iter 166 28699361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3188818 ↔ P 28699361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3188818 ≠ iter k 28699361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2768: u = 1 + 2768*4 = 11073, B = 6378130, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6378130 = 1 ∧ iter 91 57403169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6378130 ↔ P 57403169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 179588. -/
theorem cell1_meet : iter 21 6378130 = iter 21 57403169 := by
  decide +kernel
/-- Cell 2 at j = 2768: u = 7 + 2768*8 = 22151, B = 12759058, arrivals 130/157. -/
theorem cell2_arrivals :
    iter 130 12759058 = 1 ∧ iter 157 114831521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12759058 ↔ P 114831521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12759058 ≠ iter k 114831521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2768: u = 11 + 2768*16 = 44299, B = 25516306, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 25516306 = 1 ∧ iter 158 229646753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25516306 ↔ P 229646753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 971012. -/
theorem cell3_meet : iter 38 25516306 = iter 38 229646753 := by
  decide +kernel
/-- Cell 4 at j = 2768: u = 19 + 2768*32 = 88595, B = 51030802, arrivals 159/132. -/
theorem cell4_arrivals :
    iter 159 51030802 = 1 ∧ iter 132 459277217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51030802 ↔ P 459277217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51030802 ≠ iter k 459277217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2768: u = 3 + 2768*64 = 177155, B = 102041362, arrivals 95/133. -/
theorem cell5_arrivals :
    iter 95 102041362 = 1 ∧ iter 133 918372257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102041362 ↔ P 918372257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 102041362 = iter 132 918372257 := by
  decide +kernel
/-- Cell 6 at j = 2768: u = 99 + 2768*128 = 354403, B = 204136210, arrivals 156/180. -/
theorem cell6_arrivals :
    iter 156 204136210 = 1 ∧ iter 180 1837225889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204136210 ↔ P 1837225889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 204136210 = iter 179 1837225889 := by
  decide +kernel
/-- Cell 7 at j = 2768: u = 35 + 2768*256 = 708643, B = 408178450, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 408178450 = 1 ∧ iter 97 3673606049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408178450 ↔ P 3673606049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40863935. -/
theorem cell7_meet : iter 16 408178450 = iter 16 3673606049 := by
  decide +kernel
/-- Cell 8 at j = 2768: u = 419 + 2768*512 = 1417635, B = 816557842, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 816557842 = 1 ∧ iter 106 7349020577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816557842 ↔ P 7349020577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 61310990. -/
theorem cell8_meet : iter 18 816557842 = iter 18 7349020577 := by
  decide +kernel
/-- Cell 9 at j = 2768: u = 675 + 2768*1024 = 2835107, B = 1633021714, arrivals 164/110. -/
theorem cell9_arrivals :
    iter 164 1633021714 = 1 ∧ iter 110 14697195425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1633021714 ↔ P 14697195425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1633021714 = iter 163 14697195425 := by
  decide +kernel
/-- Cell 10 at j = 2768: u = 163 + 2768*2048 = 5669027, B = 3265359634, arrivals 100/176. -/
theorem cell10_arrivals :
    iter 100 3265359634 = 1 ∧ iter 176 29388236705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3265359634 ↔ P 29388236705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3265359634 = iter 175 29388236705 := by
  decide +kernel
/-- Cell 11 at j = 2768: u = 1187 + 2768*4096 = 11338915, B = 6531215122, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6531215122 = 1 ∧ iter 139 58780936097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6531215122 ↔ P 58780936097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 20. -/
theorem cell11_meet : iter 133 6531215122 = iter 133 58780936097 := by
  decide +kernel
/-- Cell 12 at j = 2768: u = 7331 + 2768*8192 = 22682787, B = 13065285394, arrivals 162/162. -/
theorem cell12_arrivals :
    iter 162 13065285394 = 1 ∧ iter 162 117587568545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13065285394 ↔ P 117587568545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 602. -/
theorem cell12_meet : iter 148 13065285394 = iter 148 117587568545 := by
  decide +kernel
/-- Cell 13 at j = 2768: u = 3235 + 2768*16384 = 45354147, B = 26123988754, arrivals 114/141. -/
theorem cell13_arrivals :
    iter 114 26123988754 = 1 ∧ iter 141 235115898785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26123988754 ↔ P 235115898785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26123988754 ≠ iter k 235115898785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2768: u = 11427 + 2768*32768 = 90713251, B = 52250832658, arrivals 188/142. -/
theorem cell14_arrivals :
    iter 188 52250832658 = 1 ∧ iter 142 470257493921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52250832658 ↔ P 470257493921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 52250832658 = iter 187 470257493921 := by
  decide +kernel
/-- Cell 16 at j = 2768: u = 27811 + 2768*131072 = 362835107, B = 208993021714, arrivals 171/201. -/
theorem cell16_arrivals :
    iter 171 208993021714 = 1 ∧ iter 201 1880937195425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208993021714 ↔ P 1880937195425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 208993021714 = iter 200 1880937195425 := by
  decide +kernel
/-- Cell 17 at j = 2768: u = 224419 + 2768*262144 = 725839011, B = 418083270418, arrivals 172/145. -/
theorem cell17_arrivals :
    iter 172 418083270418 = 1 ∧ iter 145 3762749433761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418083270418 ↔ P 3762749433761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 418083270418 ≠ iter k 3762749433761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2768: u = 93347 + 2768*524288 = 1451322531, B = 835961777938, arrivals 200/146. -/
theorem cell18_arrivals :
    iter 200 835961777938 = 1 ∧ iter 146 7523656001441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835961777938 ↔ P 7523656001441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 835961777938 = iter 199 7523656001441 := by
  decide +kernel
/-- Cell 28 at j = 2768: u = 409824419 + 2768*452984832 = 1254271839395, B = 722460579491602, arrivals 197/257. -/
theorem cell28_arrivals :
    iter 197 722460579491602 = 1 ∧ iter 257 6502145215424417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722460579491602 ↔ P 6502145215424417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 722460579491602 = iter 256 6502145215424417 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2768: [0, 2, 4, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3188818 ≠ iter k 28699361 ∧
    iter k 12759058 ≠ iter k 114831521 ∧
    iter k 51030802 ≠ iter k 459277217 ∧
    iter k 26123988754 ≠ iter k 235115898785 ∧
    iter k 418083270418 ≠ iter k 3762749433761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2768
