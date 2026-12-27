set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1536.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1536, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1536 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1536.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1536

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










/-- Cell 0 at j = 1536: u = 0 + 1536*2 = 3072, B = 1769554, arrivals 116/105. -/
theorem cell0_arrivals :
    iter 116 1769554 = 1 ∧ iter 105 15925985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1769554 ↔ P 15925985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1769554 ≠ iter k 15925985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1536: u = 1 + 1536*4 = 6145, B = 3539602, arrivals 68/114. -/
theorem cell1_arrivals :
    iter 68 3539602 = 1 ∧ iter 114 31856417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3539602 ↔ P 31856417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3539602 = iter 113 31856417 := by
  decide +kernel
/-- Cell 2 at j = 1536: u = 7 + 1536*8 = 12295, B = 7082002, arrivals 88/126. -/
theorem cell2_arrivals :
    iter 88 7082002 = 1 ∧ iter 126 63738017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7082002 ↔ P 63738017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 7082002 = iter 125 63738017 := by
  decide +kernel
/-- Cell 3 at j = 1536: u = 11 + 1536*16 = 24587, B = 14162194, arrivals 89/173. -/
theorem cell3_arrivals :
    iter 89 14162194 = 1 ∧ iter 173 127459745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14162194 ↔ P 127459745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 14162194 = iter 172 127459745 := by
  decide +kernel
/-- Cell 4 at j = 1536: u = 19 + 1536*32 = 49171, B = 28322578, arrivals 90/169. -/
theorem cell4_arrivals :
    iter 90 28322578 = 1 ∧ iter 169 254903201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28322578 ↔ P 254903201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28322578 ≠ iter k 254903201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1536: u = 3 + 1536*64 = 98307, B = 56624914, arrivals 110/167. -/
theorem cell5_arrivals :
    iter 110 56624914 = 1 ∧ iter 167 509624225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56624914 ↔ P 509624225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56624914 ≠ iter k 509624225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1536: u = 99 + 1536*128 = 196707, B = 113303314, arrivals 176/149. -/
theorem cell6_arrivals :
    iter 176 113303314 = 1 ∧ iter 149 1019729825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113303314 ↔ P 1019729825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113303314 ≠ iter k 1019729825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1536: u = 35 + 1536*256 = 393251, B = 226512658, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 226512658 = 1 ∧ iter 112 2038613921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226512658 ↔ P 2038613921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22676843. -/
theorem cell7_meet : iter 16 226512658 = iter 16 2038613921 := by
  decide +kernel
/-- Cell 8 at j = 1536: u = 419 + 1536*512 = 786851, B = 453226258, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 453226258 = 1 ∧ iter 94 4079036321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453226258 ↔ P 4079036321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 34030352. -/
theorem cell8_meet : iter 18 453226258 = iter 18 4079036321 := by
  decide +kernel
/-- Cell 9 at j = 1536: u = 675 + 1536*1024 = 1573539, B = 906358546, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 906358546 = 1 ∧ iter 125 8157226913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906358546 ↔ P 8157226913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 578. -/
theorem cell9_meet : iter 103 906358546 = iter 103 8157226913 := by
  decide +kernel
/-- Cell 10 at j = 1536: u = 163 + 1536*2048 = 3145891, B = 1812033298, arrivals 77/199. -/
theorem cell10_arrivals :
    iter 77 1812033298 = 1 ∧ iter 199 16308299681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812033298 ↔ P 16308299681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 198, value 2. -/
theorem cell10_meet : iter 198 1812033298 = iter 198 16308299681 := by
  decide +kernel
/-- Cell 11 at j = 1536: u = 1187 + 1536*4096 = 6292643, B = 3624562450, arrivals 162/162. -/
theorem cell11_arrivals :
    iter 162 3624562450 = 1 ∧ iter 162 32621062049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3624562450 ↔ P 32621062049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 659. -/
theorem cell11_meet : iter 127 3624562450 = iter 127 32621062049 := by
  decide +kernel
/-- Cell 12 at j = 1536: u = 7331 + 1536*8192 = 12590243, B = 7251980050, arrivals 182/182. -/
theorem cell12_arrivals :
    iter 182 7251980050 = 1 ∧ iter 182 65267820449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7251980050 ↔ P 65267820449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 34148. -/
theorem cell12_meet : iter 70 7251980050 = iter 70 65267820449 := by
  decide +kernel
/-- Cell 13 at j = 1536: u = 3235 + 1536*16384 = 25169059, B = 14497378066, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 14497378066 = 1 ∧ iter 129 130476402593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14497378066 ↔ P 130476402593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 79, value 874766. -/
theorem cell13_meet : iter 79 14497378066 = iter 79 130476402593 := by
  decide +kernel
/-- Cell 14 at j = 1536: u = 11427 + 1536*32768 = 50343075, B = 28997611282, arrivals 81/184. -/
theorem cell14_arrivals :
    iter 81 28997611282 = 1 ∧ iter 184 260978501537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28997611282 ↔ P 260978501537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28997611282 ≠ iter k 260978501537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1536: u = 27811 + 1536*131072 = 201354403, B = 115980136210, arrivals 159/262. -/
theorem cell16_arrivals :
    iter 159 115980136210 = 1 ∧ iter 262 1043821225889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115980136210 ↔ P 1043821225889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 115980136210 ≠ iter k 1043821225889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1536: u = 224419 + 1536*262144 = 402877603, B = 232057499410, arrivals 168/206. -/
theorem cell17_arrivals :
    iter 168 232057499410 = 1 ∧ iter 206 2088517494689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232057499410 ↔ P 2088517494689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 232057499410 = iter 205 2088517494689 := by
  decide +kernel
/-- Cell 18 at j = 1536: u = 93347 + 1536*524288 = 805399715, B = 463910235922, arrivals 161/161. -/
theorem cell18_arrivals :
    iter 161 463910235922 = 1 ∧ iter 161 4175192123297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463910235922 ↔ P 4175192123297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 20. -/
theorem cell18_meet : iter 155 463910235922 = iter 155 4175192123297 := by
  decide +kernel
/-- Cell 28 at j = 1536: u = 409824419 + 1536*452984832 = 696194526371, B = 401008047189778, arrivals 258/204. -/
theorem cell28_arrivals :
    iter 258 401008047189778 = 1 ∧ iter 204 3609072424708001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401008047189778 ↔ P 3609072424708001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 401008047189778 = iter 257 3609072424708001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1536: [0, 4, 5, 6, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1769554 ≠ iter k 15925985 ∧
    iter k 28322578 ≠ iter k 254903201 ∧
    iter k 56624914 ≠ iter k 509624225 ∧
    iter k 113303314 ≠ iter k 1019729825 ∧
    iter k 28997611282 ≠ iter k 260978501537 ∧
    iter k 115980136210 ≠ iter k 1043821225889 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1536
