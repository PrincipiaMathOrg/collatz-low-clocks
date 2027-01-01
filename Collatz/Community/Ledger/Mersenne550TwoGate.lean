/- Mersenne550 two-gate identity sublane: arithmetic core
   (part lean-da765f28fb88, triage classification n-0b16f3c3b0,
   source tcejvan19 n-9d9e40d9db).

   Standalone, no imports.  Verification/formalization of
   tcejvan19's identity, not a new mechanism.  Whole lane in q:
   N = 832+1728q, G = 550+1152q, O = E = 820+1728q,
   X = 155+324q, Y = 116+243q, D = 154+324q, with reverse
   contacts T^2 D = Y, T^4 E = D, T^6 E = Y, T^5 G = X and
   T^7 (9G-1) = Y for every q.  On the sublane q = 1121+4096r
   the exact forms are G = 1291942+4718592r,
   D = 363358+1327104r, E = 1937908+7077888r, with cross
   contacts T^7 (9G-1) = T^2 D = T^6 E and
   T^19 G = T^14 (9D-1) = T^18 (9E-1), and each arm pair meets
   (clocks 19/14/18).  Hence Q G <-> Q D <-> Q E for every
   T-invariant P, where Q P x := (P x <-> P (9x-1)); in fact
   each Q holds.  D is the cheaper gate (D < G < E, slope
   ratio 9/32).  This is an equivalence on one sublane only:
   it does not discharge Q G on the whole 550 mod 1152 class,
   the price/tariff purchase, or either callback.  Collatz is
   not proved. -/

namespace Mersenne550TwoGate

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

/-- One shortcut step on a value plus an even transported term. -/
theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Dyadic transport at the matching clock: a high part `2^k * u`
    is carried through `k` shortcut steps, multiplied by `3` once
    per odd term. -/
theorem transport (k a u : Nat) :
    iter k (a + 2 ^ k * u) = iter k a + 3 ^ oddCount k a * u := by
  induction k generalizing a u with
  | zero => simp [iter, oddCount]
  | succ k ih =>
      have hpow : (2 : Nat) ^ (k + 1) * u = 2 * (2 ^ k * u) := by
        rw [Nat.pow_succ]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      show iter k (T (a + 2 ^ (k + 1) * u))
          = iter k (T a) + 3 ^ oddCount (k + 1) a * u
      rw [hpow, T_add_even]
      by_cases hy : a % 2 = 1
      · have e : T a + 3 * (2 ^ k * u) = T a + 2 ^ k * (3 * u) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [ite_eq_left hy, e, ih]
        have hoc : oddCount (k + 1) a = oddCount k (T a) + 1 := by
          show (if a % 2 = 1 then 1 else 0) + oddCount k (T a) = _
          rw [ite_eq_left hy]
          omega
        rw [hoc, Nat.pow_succ]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      · have e : T a + 2 ^ k * u = T a + 2 ^ k * u := rfl
        rw [ite_eq_right hy, ih]
        have hoc : oddCount (k + 1) a = oddCount k (T a) := by
          show (if a % 2 = 1 then 1 else 0) + oddCount k (T a) = _
          rw [ite_eq_right hy]
          simp
        rw [hoc]

/-- Affine contact from a kernel-checked base point and slope. -/
theorem contact (k a u b c r : Nat)
    (hbase : iter k a = b)
    (hslope : 3 ^ oddCount k a * u = c) :
    iter k (a + 2 ^ k * u * r) = b + c * r := by
  have e : a + 2 ^ k * u * r = a + 2 ^ k * (u * r) := by
    simp [Nat.mul_assoc]
  rw [e, transport, hbase]
  congr 1
  rw [← hslope]
  simp [Nat.mul_assoc]

/-! ## Whole lane, uniformly in q -/

theorem whole_D_to_Y (q : Nat) :
    iter 2 (154 + 324 * q) = 116 + 243 * q := by
  have h := contact 2 154 81 116 243 q (by decide +kernel) (by decide +kernel)
  have e : (154 : Nat) + 2 ^ 2 * 81 * q = 154 + 324 * q := by
    have : (2 : Nat) ^ 2 * 81 = 324 := by decide
    rw [this]
  rw [← e]
  exact h

theorem whole_E_to_D (q : Nat) :
    iter 4 (820 + 1728 * q) = 154 + 324 * q := by
  have h := contact 4 820 108 154 324 q (by decide +kernel) (by decide +kernel)
  have e : (820 : Nat) + 2 ^ 4 * 108 * q = 820 + 1728 * q := by
    have : (2 : Nat) ^ 4 * 108 = 1728 := by decide
    rw [this]
  rw [← e]
  exact h

theorem whole_E_to_Y (q : Nat) :
    iter 6 (820 + 1728 * q) = 116 + 243 * q := by
  have h := contact 6 820 27 116 243 q (by decide +kernel) (by decide +kernel)
  have e : (820 : Nat) + 2 ^ 6 * 27 * q = 820 + 1728 * q := by
    have : (2 : Nat) ^ 6 * 27 = 1728 := by decide
    rw [this]
  rw [← e]
  exact h

theorem whole_G_to_X (q : Nat) :
    iter 5 (550 + 1152 * q) = 155 + 324 * q := by
  have h := contact 5 550 36 155 324 q (by decide +kernel) (by decide +kernel)
  have e : (550 : Nat) + 2 ^ 5 * 36 * q = 550 + 1152 * q := by
    have : (2 : Nat) ^ 5 * 36 = 1152 := by decide
    rw [this]
  rw [← e]
  exact h

theorem whole_Gupper_to_Y (q : Nat) :
    iter 7 (9 * (550 + 1152 * q) - 1) = 116 + 243 * q := by
  have h := contact 7 4949 81 116 243 q (by decide +kernel) (by decide +kernel)
  have e : (4949 : Nat) + 2 ^ 7 * 81 * q = 9 * (550 + 1152 * q) - 1 := by
    have h1 : (2 : Nat) ^ 7 * 81 = 10368 := by decide
    rw [h1]
    omega
  rw [← e]
  exact h

theorem whole_X_eq_D_add_one (q : Nat) :
    155 + 324 * q = (154 + 324 * q) + 1 := by omega

/-! ## Sublane q = 1121 + 4096r: exact forms -/

def G (r : Nat) : Nat := 1291942 + 4718592 * r
def D (r : Nat) : Nat := 363358 + 1327104 * r
def E (r : Nat) : Nat := 1937908 + 7077888 * r
def Ysub (r : Nat) : Nat := 272519 + 995328 * r
def endpoint (r : Nat) : Nat := 48503 + 177147 * r

theorem G_form (r : Nat) : 550 + 1152 * (1121 + 4096 * r) = G r := by
  unfold G
  omega

theorem D_form (r : Nat) : 154 + 324 * (1121 + 4096 * r) = D r := by
  unfold D
  omega

theorem E_form (r : Nat) : 820 + 1728 * (1121 + 4096 * r) = E r := by
  unfold E
  omega

theorem Y_form (r : Nat) : 116 + 243 * (1121 + 4096 * r) = Ysub r := by
  unfold Ysub
  omega

/-! ## Cross contacts on the sublane -/

theorem D_to_Ysub (r : Nat) : iter 2 (D r) = Ysub r := by
  have h := contact 2 363358 331776 272519 995328 r
    (by decide +kernel) (by decide +kernel)
  have e : (363358 : Nat) + 2 ^ 2 * 331776 * r = D r := by
    unfold D
    have : (2 : Nat) ^ 2 * 331776 = 1327104 := by decide
    rw [this]
  rw [← e]
  exact h

theorem E_to_Ysub (r : Nat) : iter 6 (E r) = Ysub r := by
  have h := contact 6 1937908 110592 272519 995328 r
    (by decide +kernel) (by decide +kernel)
  have e : (1937908 : Nat) + 2 ^ 6 * 110592 * r = E r := by
    unfold E
    have : (2 : Nat) ^ 6 * 110592 = 7077888 := by decide
    rw [this]
  rw [← e]
  exact h

theorem Gupper_to_Ysub (r : Nat) : iter 7 (9 * G r - 1) = Ysub r := by
  have h := contact 7 11627477 331776 272519 995328 r
    (by decide +kernel) (by decide +kernel)
  have e : (11627477 : Nat) + 2 ^ 7 * 331776 * r = 9 * G r - 1 := by
    unfold G
    have h1 : (2 : Nat) ^ 7 * 331776 = 42467328 := by decide
    rw [h1]
    omega
  rw [← e]
  exact h

theorem cross_first (r : Nat) :
    iter 7 (9 * G r - 1) = iter 2 (D r) ∧
    iter 2 (D r) = iter 6 (E r) := by
  rw [Gupper_to_Ysub, D_to_Ysub, E_to_Ysub]
  exact ⟨rfl, rfl⟩

/-! ## Endpoint contacts: each arm pair meets -/

theorem D_to_endpoint (r : Nat) : iter 14 (D r) = endpoint r := by
  have h := contact 14 363358 81 48503 177147 r
    (by decide +kernel) (by decide +kernel)
  have e : (363358 : Nat) + 2 ^ 14 * 81 * r = D r := by
    unfold D
    have : (2 : Nat) ^ 14 * 81 = 1327104 := by decide
    rw [this]
  rw [← e]
  exact h

theorem Dupper_to_endpoint (r : Nat) :
    iter 14 (9 * D r - 1) = endpoint r := by
  have h := contact 14 3270221 729 48503 177147 r
    (by decide +kernel) (by decide +kernel)
  have e : (3270221 : Nat) + 2 ^ 14 * 729 * r = 9 * D r - 1 := by
    unfold D
    have h1 : (2 : Nat) ^ 14 * 729 = 11943936 := by decide
    rw [h1]
    omega
  rw [← e]
  exact h

theorem G_to_endpoint (r : Nat) : iter 19 (G r) = endpoint r := by
  have h := contact 19 1291942 9 48503 177147 r
    (by decide +kernel) (by decide +kernel)
  have e : (1291942 : Nat) + 2 ^ 19 * 9 * r = G r := by
    unfold G
    have : (2 : Nat) ^ 19 * 9 = 4718592 := by decide
    rw [this]
  rw [← e]
  exact h

theorem Gupper_to_endpoint (r : Nat) :
    iter 19 (9 * G r - 1) = endpoint r := by
  have h := contact 19 11627477 81 48503 177147 r
    (by decide +kernel) (by decide +kernel)
  have e : (11627477 : Nat) + 2 ^ 19 * 81 * r = 9 * G r - 1 := by
    unfold G
    have h1 : (2 : Nat) ^ 19 * 81 = 42467328 := by decide
    rw [h1]
    omega
  rw [← e]
  exact h

theorem E_to_endpoint (r : Nat) : iter 18 (E r) = endpoint r := by
  have h := contact 18 1937908 27 48503 177147 r
    (by decide +kernel) (by decide +kernel)
  have e : (1937908 : Nat) + 2 ^ 18 * 27 * r = E r := by
    unfold E
    have : (2 : Nat) ^ 18 * 27 = 7077888 := by decide
    rw [this]
  rw [← e]
  exact h

theorem Eupper_to_endpoint (r : Nat) :
    iter 18 (9 * E r - 1) = endpoint r := by
  have h := contact 18 17441171 243 48503 177147 r
    (by decide +kernel) (by decide +kernel)
  have e : (17441171 : Nat) + 2 ^ 18 * 243 * r = 9 * E r - 1 := by
    unfold E
    have h1 : (2 : Nat) ^ 18 * 243 = 63700992 := by decide
    rw [h1]
    omega
  rw [← e]
  exact h

theorem cross_second (r : Nat) :
    iter 19 (G r) = iter 14 (9 * D r - 1) ∧
    iter 14 (9 * D r - 1) = iter 18 (9 * E r - 1) := by
  rw [G_to_endpoint, Dupper_to_endpoint, Eupper_to_endpoint]
  exact ⟨rfl, rfl⟩

theorem D_meet (r : Nat) : iter 14 (D r) = iter 14 (9 * D r - 1) := by
  rw [D_to_endpoint, Dupper_to_endpoint]

theorem G_meet (r : Nat) : iter 19 (G r) = iter 19 (9 * G r - 1) := by
  rw [G_to_endpoint, Gupper_to_endpoint]

theorem E_meet (r : Nat) : iter 18 (E r) = iter 18 (9 * E r - 1) := by
  rw [E_to_endpoint, Eupper_to_endpoint]

/-! ## Q equivalence and the cheaper gate -/

def Q (P : Nat → Prop) (x : Nat) : Prop := P x ↔ P (9 * x - 1)

theorem P_iter {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n))
    (k x : Nat) : P x ↔ P (iter k x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
      show P x ↔ P (iter k (T x))
      exact (inv x).trans (ih (x := T x))

theorem q_of_meet {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n))
    {k x : Nat} (meet : iter k x = iter k (9 * x - 1)) : Q P x :=
  (P_iter inv k x).trans (by rw [meet]; exact (P_iter inv k (9 * x - 1)).symm)

theorem D_q {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (r : Nat) :
    Q P (D r) :=
  q_of_meet inv (D_meet r)

theorem G_q {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (r : Nat) :
    Q P (G r) :=
  q_of_meet inv (G_meet r)

theorem E_q {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (r : Nat) :
    Q P (E r) :=
  q_of_meet inv (E_meet r)

/-- The two-gate identity: Q at G, D and E are equivalent on the
    sublane (each in fact holds) for every T-invariant P. -/
theorem qG_iff_qD_iff_qE {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n))
    (r : Nat) :
    (Q P (G r) ↔ Q P (D r)) ∧ (Q P (D r) ↔ Q P (E r)) :=
  ⟨iff_of_true (G_q inv r) (D_q inv r),
   iff_of_true (D_q inv r) (E_q inv r)⟩

theorem D_cheaper (r : Nat) : D r < G r ∧ G r < E r ∧ 3 * D r < E r := by
  unfold D G E
  constructor
  · omega
  constructor <;> omega

theorem D_slope_ratio : 32 * 1327104 = 9 * 4718592 := by decide

#print axioms whole_Gupper_to_Y
#print axioms cross_first
#print axioms cross_second
#print axioms qG_iff_qD_iff_qE
#print axioms D_cheaper

end Mersenne550TwoGate
