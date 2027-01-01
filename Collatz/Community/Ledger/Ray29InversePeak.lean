import Mathlib

/-!
# Ray 29: an inverse path with a strict peak bound at every step

Formalization of the partial-peaks argument of @erichou, Principia note
n-bdd0c190e8, part lean-d9f0a9b26c07. Contributor @robertocolomboni via Codex.

The section, seed and inverse policy are explicit inputs. This gives a family
of low trajectories conditional on those inputs. It does not establish the
filtered rank comparison, rule out a first failure or settle the conjecture.
-/

namespace CollatzConjecture.Ray29InversePeak

set_option exponentiation.threshold 2500

/-- The ordinary shortcut map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- First hit of 1 at time n, with the strict bound holding through the hit. -/
def Good (x n cap : ℕ) : Prop :=
  (T^[n]) x = 1 ∧ (∀ i : ℕ, i < n → (T^[i]) x ≠ 1) ∧
    ∀ i : ℕ, i ≤ n → ((T^[i]) x) ^ 2500 < 2 ^ cap

theorem prepend {x y n cap : ℕ} (hx : 2 < x) (ht : T x = y)
    (hbound : x ^ 2500 < 2 ^ cap) (hy : Good y n cap) :
    Good x (n + 1) cap := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, ht, hy.1]
  · rintro (_ | i) hi
    · exact show x ≠ 1 by omega
    · rw [Function.iterate_succ_apply, ht]
      exact hy.2.1 i (Nat.lt_of_succ_lt_succ hi)
  · rintro (_ | i) hi
    · exact hbound
    · rw [Function.iterate_succ_apply, ht]
      exact hy.2.2 i (Nat.le_of_succ_le_succ hi)

/-- Number of odd inputs along the first n transitions from x. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => oddCount n (T x) + if x % 2 = 0 then 0 else 1

theorem oddCount_le (n x : ℕ) : oddCount n x ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [oddCount]
    exact Nat.add_le_add (ih (T x)) (by split <;> decide)

theorem Good.raiseCap {x n a b : ℕ} (hg : Good x n a) (hab : a ≤ b) : Good x n b :=
  ⟨hg.1, hg.2.1, fun i hi =>
    lt_of_lt_of_le (hg.2.2 i hi) (Nat.pow_le_pow_right (by decide) hab)⟩

theorem above_two_of_iterate {x n : ℕ} (h : 2 < (T^[n]) x) : 2 < x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have h' := ih h
    unfold T at h'
    split at h' <;> omega

/-- Working backward from y, only the even steps can increase a peak.
Each of those steps costs at most one binary digit. -/
theorem attach_section {x y n h cap : ℕ} (hy : 2 < y) (he : (T^[n]) x = y)
    (hg : Good y h cap) :
    Good x (n + h) (cap + (n - oddCount n x) * 2500) := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at he
    subst x
    simpa only [Nat.zero_add, Nat.zero_sub, Nat.zero_mul, Nat.add_zero] using hg
  | succ n ih =>
    have hx : 2 < x := above_two_of_iterate (he.symm ▸ hy)
    rw [Function.iterate_succ_apply] at he
    have g := ih he
    have b : T x ^ 2500 < 2 ^ (cap + (n - oddCount n (T x)) * 2500) :=
      g.2.2 0 (Nat.zero_le _)
    rw [Nat.succ_add, oddCount]
    by_cases hpar : x % 2 = 0
    · rw [ite_eq_left hpar]
      have ho := oddCount_le n (T x)
      rw [show n + 1 - (oddCount n (T x) + 0) = n - oddCount n (T x) + 1 by omega,
        Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      refine prepend hx rfl ?_ (g.raiseCap (Nat.le_add_right _ _))
      have hle : x ≤ T x * 2 := by rw [T, ite_eq_left hpar]; omega
      refine lt_of_le_of_lt (Nat.pow_le_pow_left hle 2500) ?_
      rw [mul_pow, pow_add]
      exact Nat.mul_lt_mul_of_pos_right b (by positivity)
    · rw [ite_eq_right hpar, Nat.succ_sub_succ_eq_sub]
      have hle : x ≤ T x := by rw [T, ite_eq_right hpar]; omega
      exact prepend hx rfl (lt_of_le_of_lt (Nat.pow_le_pow_left hle 2500) b) g

/-- Clear the fractional growth rate by raising both sides to the 44th power.
The slack of four bits absorbs the additive 23 in the prefix budget. -/
theorem peak_from_budget {x z q j : ℕ} (hz : z < 2 ^ 488)
    (hsize : x * 3 ^ j ≤ 2 ^ q * z) (hbudget : 5 * q ≤ 11 * j + 23) :
    x ^ 2500 < 2 ^ (492 * 2500 + 699 * q) := by
  have hbase : (2 : ℕ) ^ 15849 < 3 ^ 10000 := by decide +kernel
  have hcoef : (2 : ℕ) ^ (15849 * (11 * j)) ≤ (3 ^ j) ^ 110000 := by
    calc
      _ = ((2 : ℕ) ^ 15849) ^ (11 * j) := pow_mul _ _ _
      _ ≤ ((3 : ℕ) ^ 10000) ^ (11 * j) := Nat.pow_le_pow_left hbase.le _
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; omega
  have hlt : x * 3 ^ j < 2 ^ (q + 488) := by
    rw [pow_add]
    exact lt_of_le_of_lt hsize (Nat.mul_lt_mul_of_pos_left hz (by positivity))
  have he : (q + 488) * 110000 ≤ (492 * 2500 + 699 * q) * 44 + 15849 * (11 * j) := by
    omega
  have hraise (k : ℕ) (hk : k ≠ 0) :
      x ^ k * (3 ^ j) ^ k < 2 ^ ((q + 488) * k) := by
    rw [← mul_pow, pow_mul]
    exact Nat.pow_lt_pow_left hlt hk
  apply lt_of_not_ge
  intro h
  have hbad := Nat.pow_le_pow_left h 44
  rw [← pow_mul, ← pow_mul, show 2500 * 44 = (110000 : ℕ) by decide] at hbad
  apply (not_le_of_gt (hraise 110000 (by decide)))
  refine le_trans (Nat.pow_le_pow_right (by decide) he) ?_
  rw [pow_add]
  exact Nat.mul_le_mul hbad hcoef

/-- A nonzero residue modulo three. Positivity follows from the residue. -/
def Unit3 (x : ℕ) : Prop := x % 3 ≠ 0

/-- Write the inverse relation without truncated subtraction or division.
The first e-1 reverse steps double y and the last recovers the odd u. -/
def Policy (V : ℕ → ℕ) : Prop :=
  ∀ y, Unit3 y → 2 < y → ∃ e u : ℕ,
    0 < e ∧ Unit3 u ∧ 2 < u ∧ u % 2 = 1 ∧
    3 * u + 1 = 2 ^ e * y ∧ 5 * e + V u ≤ 11 + V y

/-- Size control after q reverse steps, of which j are odd inverses. -/
def Size (z x q j : ℕ) : Prop := x * 3 ^ j ≤ 2 ^ q * z

theorem Size.doubles {z x q j : ℕ} (hs : Size z x q j) (r : ℕ) :
    Size z (2 ^ r * x) (q + r) j := by
  unfold Size at *
  calc
    _ = 2 ^ r * (x * 3 ^ j) := Nat.mul_assoc _ _ _
    _ ≤ 2 ^ r * (2 ^ q * z) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add, Nat.add_comm r q]

theorem Size.block {z x q j u e : ℕ} (hs : Size z x q j)
    (eq : 3 * u + 1 = 2 ^ e * x) : Size z u (q + e) (j + 1) := by
  calc
    u * 3 ^ (j + 1) = (3 * u) * 3 ^ j := by rw [pow_succ]; ring
    _ ≤ (2 ^ e * x) * 3 ^ j := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := hs.doubles e

/-- An unfinished block spends at most six units on top of its entering
potential. This is the source of 23 = 17 + 6 in the prefix bound. -/
theorem partial_budget {q j e r v w : ℕ}
    (hq : 5 * q + v ≤ 11 * j + 17) (he : 5 * e + w ≤ 11 + v) (hr : r < e) :
    5 * (q + r) ≤ 11 * j + 23 := by omega

theorem partial_block {y n cap r : ℕ} (hu : Unit3 y) (hy : 2 < y) (hg : Good y n cap)
    (hb : ∀ i ≤ r, (2 ^ i * y) ^ 2500 < 2 ^ cap) :
    Unit3 (2 ^ r * y) ∧ 2 < 2 ^ r * y ∧ Good (2 ^ r * y) (n + r) cap := by
  induction r with
  | zero => simpa using And.intro hu (And.intro hy hg)
  | succ r ih =>
    obtain ⟨hu', hx, hg'⟩ := ih (fun i hi => hb i (by omega))
    have hd : 2 ^ (r + 1) * y = 2 * (2 ^ r * y) := by rw [pow_succ', Nat.mul_assoc]
    have hx' : 2 < 2 ^ (r + 1) * y := by rw [hd]; omega
    have ht : T (2 ^ (r + 1) * y) = 2 ^ r * y := by
      rw [hd]; unfold T; split <;> omega
    refine ⟨?_, hx', prepend hx' ht (hb _ le_rfl) hg'⟩
    unfold Unit3 at *
    rw [hd]
    omega

/-- The exact potential is carried only at boundaries. The final block can
stop at any intermediate doubling, even before its odd inverse. -/
theorem walk {z Q n cap : ℕ} {V : ℕ → ℕ} (pol : Policy V)
    (bound : ∀ {x q j : ℕ}, q ≤ Q → Size z x q j → 5 * q ≤ 11 * j + 23 →
      x ^ 2500 < 2 ^ cap)
    (q j y : ℕ) (hq : q ≤ Q) (hu : Unit3 y) (hy : 2 < y)
    (hs : Size z y q j) (hv : 5 * q + V y ≤ 11 * j + 17)
    (hg : Good y (n + q) cap) :
    ∃ w, Unit3 w ∧ 2 < w ∧ Good w (n + Q) cap := by
  obtain ⟨e, u, he, hunit, hu2, hodd, eq, fee⟩ := pol y hu hy
  have partialGood (r : ℕ) (hr : r < e) (hrQ : q + r ≤ Q) :=
    partial_block hu hy hg (r := r) fun i hi =>
      bound (by omega : q + i ≤ Q) (hs.doubles i) (partial_budget hv fee (by omega))
  by_cases h : q + e ≤ Q
  · have h' : q + (e - 1) ≤ Q := by omega
    obtain ⟨_, _, hh⟩ := partialGood (e - 1) (by omega) h'
    have ht : T u = 2 ^ (e - 1) * y := by
      have hd : 2 ^ e * y = 2 * (2 ^ (e - 1) * y) := by
        rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
      unfold T
      split <;> omega
    have hs' := hs.block eq
    have hv' : 5 * (q + e) + V u ≤ 11 * (j + 1) + 17 := by omega
    have hb := bound h hs' (by omega)
    have hg' := prepend hu2 ht hb hh
    rw [show n + q + (e - 1) + 1 = n + (q + e) by omega] at hg'
    exact walk pol bound (q + e) (j + 1) u h hunit hu2 hs' hv' hg'
  · obtain ⟨h1, h2, h3⟩ := partialGood (Q - q) (by omega) (by omega)
    rw [show n + q + (Q - q) = n + Q by omega] at h3
    exact ⟨_, h1, h2, h3⟩
termination_by Q - q
decreasing_by omega

/-- The lower ray in the partial-peaks argument of n-bdd0c190e8. -/
def B (t : ℕ) : ℕ := 5004055690642 + 2972033482752 * t

/-- A section for every positive ternary unit, with the odd-step count
measured on the actual shortcut trajectory. -/
def Section29 : Prop :=
  ∀ y, Unit3 y → ∃ t, (T^[1943]) (B t) = y ∧ oddCount 1943 (B t) = 43

/-- The checked implication uses the seed data as hypotheses. -/
def Seed (z : ℕ) : Prop :=
  Unit3 z ∧ z < 2 ^ 488 ∧ (T^[7710]) z = 1 ∧
  (∀ i : ℕ, i < 7710 → (T^[i]) z ≠ 1) ∧
  ∀ i : ℕ, i ≤ 7710 → (T^[i]) z < 2 ^ 491

theorem seed_path {z : ℕ} (hz : Seed z) (Q : ℕ) :
    2 < z ∧ Good z 7710 (492 * 2500 + 699 * Q) := by
  obtain ⟨hu, _, hit, first, peak⟩ := hz
  have h0 : z ≠ 1 := first 0 (by decide)
  have h1 : T z ≠ 1 := first 1 (by decide)
  have h2 : z ≠ 2 := by
    intro e
    subst z
    exact h1 rfl
  unfold Unit3 at hu
  refine ⟨by omega, hit, first, fun i hi => ?_⟩
  have lift {x b c : ℕ} (h : x < 2 ^ b) (hc : b * 2500 ≤ c) :
      x ^ 2500 < 2 ^ c := by
    have hp := Nat.pow_lt_pow_left h (show 2500 ≠ 0 by decide)
    rw [← pow_mul] at hp
    exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) hc)
  exact lift (peak i hi) (by omega)

/-- The partial-peaks implication. Only nonnegativity of the potential is
needed, so there is no upper-bound assumption on V. For each extra duration
Q we obtain a buyer with that exact first hitting time and a strict bound
throughout, including the first and final states. -/
theorem protected_low_paths (section29 : Section29) {z : ℕ} (seed : Seed z)
    {V : ℕ → ℕ} (pol : Policy V) (initial : V z = 17) (Q : ℕ) :
    ∃ t, Good (B t) (9653 + Q) (2392 * 2500 + 699 * Q) := by
  obtain ⟨hz, hg⟩ := seed_path seed Q
  have bound : ∀ {x q j : ℕ}, q ≤ Q → Size z x q j → 5 * q ≤ 11 * j + 23 →
      x ^ 2500 < 2 ^ (492 * 2500 + 699 * Q) := by
    intro x q j hq hs hv
    exact lt_of_lt_of_le (peak_from_budget seed.2.1 hs hv)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have start : Size z z 0 0 := by simp [Size]
  obtain ⟨w, hw, hw2, hwg⟩ :=
    walk (n := 7710) pol bound 0 0 z (Nat.zero_le _) seed.1 hz start (by omega) hg
  obtain ⟨t, ht, ho⟩ := section29 w hw
  have full := attach_section hw2 ht hwg
  rw [ho, show 1943 + (7710 + Q) = 9653 + Q by omega,
      show 492 * 2500 + 699 * Q + (1943 - 43) * 2500 = 2392 * 2500 + 699 * Q by omega] at full
  exact ⟨t, full⟩

end CollatzConjecture.Ray29InversePeak
