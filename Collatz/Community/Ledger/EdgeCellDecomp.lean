import Mathlib
import Collatz.Community.Ledger.EdgeCellRefutation

/-! Cell decomposition and convolution bound for the `rho = 5`, `beta = 4`
prefix-pair cells (definitions from notes n-ade61d8bbb and n-7729ba1962),
building on the landed `EdgeCellRefutation` file.

For a split `t = t1 + t2`, writing `a = a0 + 2^t1 * x` with `a0 < 2^t1`:
proves `oddCount` concatenation, survival concatenation, the convolution
bound `sum_{o1 <= o} W_{t1,o1} * W_{t2,o-o1} <= W_{t,o}` (sum over
`range (o+1)`; with natural subtraction the `range (t1+1)` version is
false at `t2 = 0`), the carry `q = (5*a0+4) / 2^t1 <= 4`, the exact split
of `(5a+4) mod 2^t`, and the decomposition
`cell_t(o,o') <= sum_{o1,o1'} cell_{t1}(o1,o1') * sup_{q<5} cell^all_{t2}(o-o1,o'-o1';q)`.

Not proved here (named remainders from n-7729ba1962): the bulk bound `(*)`
itself, polynomiality of the no-survival ratio `K_s`, the `C/W` comparison
in the bulk window, and edge-term control in the recursion. -/

namespace CollatzConjecture.EdgeCellDecomp

open Finset
open CollatzConjecture.EdgeCellRefutation (oddCount survives survSet wCount cellCount
  oddCount_succ oddCount_le lt_two_pow_of_mem_survSet)

/-- `cell^all_t(o,o';q)`: residues mod `2^t` with odd counts `o, o'` under
`x ↦ 5x+q mod 2^t`, with no height condition (n-7729ba1962). -/
def cellAll (t o o' q : ℕ) : ℕ :=
  ((Finset.range (2 ^ t)).filter (fun x => oddCount t x = o ∧
    oddCount t ((5 * x + q) % (2 ^ t)) = o')).card

/-- The finset counted by `cellCount`. -/
def cellSet (t o o' : ℕ) : Finset ℕ :=
  (survSet t).filter (fun a => oddCount t a = o ∧
    (5 * a + 4) % (2 ^ t) ∈ survSet t ∧
    oddCount t ((5 * a + 4) % (2 ^ t)) = o')

theorem cellCount_eq_card_cellSet (t o o' : ℕ) :
    cellCount t o o' = (cellSet t o o').card := rfl

/-- Prefixes `a0` mod `2^t` that survive and whose image
`b0 = (5*a0+4) mod 2^t` also survives. -/
def cellPre (t : ℕ) : Finset ℕ :=
  (survSet t).filter (fun a => (5 * a + 4) % (2 ^ t) ∈ survSet t)

/-- The carry `q = (5*a+4) / 2^t` into the next block. -/
def qOf (t a : ℕ) : ℕ := (5 * a + 4) / 2 ^ t

theorem oddCount_zero (a : ℕ) : oddCount 0 a = 0 := by simp [oddCount]

theorem lt_two_pow_add {a t x k : ℕ} (ha : a < 2 ^ t) (hx : x < 2 ^ k) :
    a + 2 ^ t * x < 2 ^ (t + k) := by
  calc a + 2 ^ t * x < 2 ^ t + 2 ^ t * x := Nat.add_lt_add_right ha _
    _ = 2 ^ t * (x + 1) := by ring
    _ ≤ 2 ^ t * 2 ^ k := Nat.mul_le_mul le_rfl (by omega)
    _ = 2 ^ (t + k) := (pow_add 2 t k).symm

theorem bit_add_mul_two_pow_lt {a t j : ℕ} (hj : j < t) (x : ℕ) :
    ((a + 2 ^ t * x) / 2 ^ j) % 2 = (a / 2 ^ j) % 2 := by
  have hpow : (0 : ℕ) < 2 ^ j := by positivity
  have h2t : (2 : ℕ) ^ t = 2 ^ j * 2 ^ (t - j) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : (a + 2 ^ t * x) / 2 ^ j = a / 2 ^ j + 2 ^ (t - j) * x := by
    calc (a + 2 ^ t * x) / 2 ^ j = (a + 2 ^ j * (2 ^ (t - j) * x)) / 2 ^ j := by
          rw [h2t]; congr 1; ring
      _ = a / 2 ^ j + 2 ^ (t - j) * x := Nat.add_mul_div_left _ _ hpow
  rw [hdiv]
  obtain ⟨k, hk⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
  rw [hk, pow_succ]
  have he : 2 ^ k * 2 * x = 2 * (2 ^ k * x) := by ring
  rw [he, Nat.add_mul_mod_self_left]

theorem div_add_mul_two_pow {a t k : ℕ} (ha : a < 2 ^ t) (x : ℕ) :
    (a + 2 ^ t * x) / 2 ^ (t + k) = x / 2 ^ k := by
  have hpow : (0 : ℕ) < 2 ^ (t + k) := by positivity
  have hdecomp : a + 2 ^ t * x = (a + 2 ^ t * (x % 2 ^ k)) + 2 ^ (t + k) * (x / 2 ^ k) := by
    calc a + 2 ^ t * x = a + 2 ^ t * (2 ^ k * (x / 2 ^ k) + x % 2 ^ k) := by
          rw [Nat.div_add_mod x (2 ^ k)]
      _ = (a + 2 ^ t * (x % 2 ^ k)) + 2 ^ (t + k) * (x / 2 ^ k) := by
          rw [pow_add]; ring
  have hlt : a + 2 ^ t * (x % 2 ^ k) < 2 ^ (t + k) :=
    lt_two_pow_add ha (Nat.mod_lt _ (by positivity : (0 : ℕ) < 2 ^ k))
  rw [hdecomp, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem oddCount_prefix_le {a t j : ℕ} (hj : j ≤ t) (x : ℕ) :
    oddCount j (a + 2 ^ t * x) = oddCount j a := by
  unfold oddCount
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [bit_add_mul_two_pow_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hj) x]

/-- Concatenation of odd counts: bits below `t` see only `a`
(`a < 2^t`), bits from `t` on see only `x`. -/
theorem oddCount_add_mul_two_pow {a t : ℕ} (ha : a < 2 ^ t) :
    ∀ (k x : ℕ), oddCount (t + k) (a + 2 ^ t * x) = oddCount t a + oddCount k x := by
  intro k
  induction k with
  | zero =>
    intro x
    rw [Nat.add_zero, oddCount_prefix_le le_rfl x, oddCount_zero, Nat.add_zero]
  | succ k ih =>
    intro x
    have h1 : oddCount (t + (k + 1)) (a + 2 ^ t * x) =
        oddCount (t + k) (a + 2 ^ t * x) +
          (if ((a + 2 ^ t * x) / 2 ^ (t + k)) % 2 = 1 then 1 else 0) := by
      have he : t + (k + 1) = (t + k) + 1 := by omega
      rw [he]; exact oddCount_succ _ _
    have h2 := oddCount_succ k x
    rw [div_add_mul_two_pow ha x] at h1
    rw [h1, ih x, h2, Nat.add_assoc]

theorem survives_prefix_of {a t k x : ℕ} (h : survives (t + k) (a + 2 ^ t * x)) :
    survives t a := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hj' : j ∈ Finset.Icc 1 (t + k) := Finset.mem_Icc.mpr ⟨hj.1, by omega⟩
  have h2 := h j hj'
  rwa [oddCount_prefix_le hj.2 x] at h2

/-- Concatenation of survivors: prefix-surviving `a` and standalone
surviving `x` give a surviving word `a + 2^t * x`. -/
theorem survives_add {a t k x : ℕ} (ha : a < 2 ^ t) (h1 : survives t a)
    (h2 : survives k x) : survives (t + k) (a + 2 ^ t * x) := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  by_cases hjt : j ≤ t
  · rw [oddCount_prefix_le hjt x]
    exact h1 j (Finset.mem_Icc.mpr ⟨hj.1, hjt⟩)
  · obtain ⟨k', hk'1, hk'2, hkk'⟩ : ∃ k', 1 ≤ k' ∧ k' ≤ k ∧ j = t + k' :=
      ⟨j - t, by omega, by omega, by omega⟩
    subst hkk'
    rw [oddCount_add_mul_two_pow ha]
    have ht_le : 2 ^ t ≤ 3 ^ (oddCount t a) := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · rw [oddCount_zero]; simp
      · exact le_of_lt (h1 t (Finset.mem_Icc.mpr ⟨htpos, le_rfl⟩))
    have hk_lt : 2 ^ k' < 3 ^ (oddCount k' x) :=
      h2 k' (Finset.mem_Icc.mpr ⟨hk'1, hk'2⟩)
    calc 2 ^ (t + k') = 2 ^ t * 2 ^ k' := pow_add 2 t k'
      _ ≤ 3 ^ (oddCount t a) * 2 ^ k' := Nat.mul_le_mul ht_le le_rfl
      _ < 3 ^ (oddCount t a) * 3 ^ (oddCount k' x) :=
          mul_lt_mul_of_pos_left hk_lt (by positivity)
      _ = 3 ^ (oddCount t a + oddCount k' x) := (pow_add 3 _ _).symm

/-- The carry into the next block is at most `4`: `5*a+4 < 5 * 2^t`. -/
theorem qOf_le_four {t a : ℕ} (ha : a < 2 ^ t) : qOf t a ≤ 4 := by
  unfold qOf
  have hpos : (0 : ℕ) < 2 ^ t := by positivity
  have hlt : (5 * a + 4) / 2 ^ t < 5 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    obtain ⟨P, hP⟩ : ∃ P, 2 ^ t = P + 1 := ⟨2 ^ t - 1, by omega⟩
    rw [hP] at ha ⊢
    omega
  omega

/-- Convolution bound (n-7729ba1962): prefix-surviving and
standalone-surviving words concatenate injectively, so
`sum_{o1 <= o} W_{t1,o1} * W_{t2,o-o1} <= W_{t1+t2,o}`. -/
theorem wCount_convolution_le (t1 t2 o : ℕ) :
    (∑ o1 ∈ Finset.range (o + 1), wCount t1 o1 * wCount t2 (o - o1)) ≤
      wCount (t1 + t2) o := by
  have hcard : ((Finset.range (o + 1)).sigma (fun o1 =>
        ((survSet t1).filter (fun a => oddCount t1 a = o1)) ×ˢ
        ((survSet t2).filter (fun x => oddCount t2 x = o - o1)))).card =
      ∑ o1 ∈ Finset.range (o + 1), wCount t1 o1 * wCount t2 (o - o1) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro o1 _
    rw [Finset.card_product]
    rfl
  rw [← hcard]
  unfold wCount
  apply Finset.card_le_card_of_injOn (fun p => p.2.1 + 2 ^ t1 * p.2.2)
  · intro p hp
    obtain ⟨ho1, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ha0s, hxs⟩ := Finset.mem_product.mp hp2
    obtain ⟨ha0mem, ha0oc⟩ := Finset.mem_filter.mp ha0s
    obtain ⟨hxmem, hxoc⟩ := Finset.mem_filter.mp hxs
    have ha0lt : p.2.1 < 2 ^ t1 := lt_two_pow_of_mem_survSet ha0mem
    have hxlt : p.2.2 < 2 ^ t2 := lt_two_pow_of_mem_survSet hxmem
    have ho1le : p.1 ≤ o := by
      have := Finset.mem_range.mp ho1; omega
    have h1 : survives t1 p.2.1 := (Finset.mem_filter.mp ha0mem).2
    have h2 : survives t2 p.2.2 := (Finset.mem_filter.mp hxmem).2
    simp only [Finset.mem_coe, Finset.mem_filter]
    constructor
    · unfold survSet
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (lt_two_pow_add ha0lt hxlt),
        survives_add ha0lt h1 h2⟩
    · show oddCount (t1 + t2) (p.2.1 + 2 ^ t1 * p.2.2) = o
      rw [oddCount_add_mul_two_pow ha0lt, ha0oc, hxoc]
      omega
  · intro p₁ hp₁ p₂ hp₂ h
    rcases p₁ with ⟨o₁, a₁, x₁⟩
    rcases p₂ with ⟨o₂, a₂, x₂⟩
    obtain ⟨ha1s, -⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2
    obtain ⟨ha1mem, ha1oc⟩ := Finset.mem_filter.mp ha1s
    obtain ⟨ha2s, -⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2
    obtain ⟨ha2mem, ha2oc⟩ := Finset.mem_filter.mp ha2s
    have h1lt : a₁ < 2 ^ t1 := lt_two_pow_of_mem_survSet ha1mem
    have h2lt : a₂ < 2 ^ t1 := lt_two_pow_of_mem_survSet ha2mem
    dsimp only at h
    have e1 : a₁ = a₂ := by
      have hmod := congrArg (· % 2 ^ t1) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt,
        Nat.mod_eq_of_lt h2lt] at hmod
      exact hmod
    have e2 : x₁ = x₂ := by
      have hdiv := congrArg (· / 2 ^ t1) h
      rw [Nat.add_mul_div_left _ _ (by positivity : (0 : ℕ) < 2 ^ t1),
        Nat.div_eq_of_lt h1lt,
        Nat.add_mul_div_left _ _ (by positivity : (0 : ℕ) < 2 ^ t1),
        Nat.div_eq_of_lt h2lt] at hdiv
      simpa using hdiv
    have ha1oc' : oddCount t1 a₁ = o₁ := ha1oc
    have ha2oc' : oddCount t1 a₂ = o₂ := ha2oc
    have e0 : o₁ = o₂ := by rw [← ha1oc', ← ha2oc', e1]
    subst e0; subst e1; subst e2
    rfl

/-- Split of `(5a+4) mod 2^(t1+t2)` at `a = a0 + 2^t1 * x`: lower block is
`(5*a0+4) mod 2^t1`, upper block is `(5*x+q) mod 2^t2` with carry
`q = (5*a0+4) / 2^t1`. -/
theorem five_mul_add_mod_split {t1 t2 a0 : ℕ} (_ha0 : a0 < 2 ^ t1) (x : ℕ) :
    (5 * (a0 + 2 ^ t1 * x) + 4) % (2 ^ (t1 + t2)) =
      (5 * a0 + 4) % (2 ^ t1) +
        2 ^ t1 * ((5 * x + qOf t1 a0) % (2 ^ t2)) := by
  unfold qOf
  have h1 : 5 * a0 + 4 = (5 * a0 + 4) % (2 ^ t1) + 2 ^ t1 * ((5 * a0 + 4) / 2 ^ t1) := by
    have h := Nat.mod_add_div (5 * a0 + 4) (2 ^ t1); omega
  have h2 : 5 * x + (5 * a0 + 4) / 2 ^ t1 =
      (5 * x + (5 * a0 + 4) / 2 ^ t1) % (2 ^ t2) +
        2 ^ t2 * ((5 * x + (5 * a0 + 4) / 2 ^ t1) / 2 ^ t2) := by
    have h := Nat.mod_add_div (5 * x + (5 * a0 + 4) / 2 ^ t1) (2 ^ t2); omega
  have hdecomp : 5 * (a0 + 2 ^ t1 * x) + 4 =
      ((5 * a0 + 4) % (2 ^ t1) +
        2 ^ t1 * ((5 * x + (5 * a0 + 4) / 2 ^ t1) % (2 ^ t2))) +
        2 ^ (t1 + t2) * ((5 * x + (5 * a0 + 4) / 2 ^ t1) / 2 ^ t2) := by
    calc 5 * (a0 + 2 ^ t1 * x) + 4 = (5 * a0 + 4) + 2 ^ t1 * (5 * x) := by ring
      _ = ((5 * a0 + 4) % (2 ^ t1) + 2 ^ t1 * ((5 * a0 + 4) / 2 ^ t1)) +
            2 ^ t1 * (5 * x) := by nth_rewrite 1 [h1]; ring
      _ = (5 * a0 + 4) % (2 ^ t1) +
            2 ^ t1 * (5 * x + (5 * a0 + 4) / 2 ^ t1) := by ring
      _ = (5 * a0 + 4) % (2 ^ t1) +
            2 ^ t1 * ((5 * x + (5 * a0 + 4) / 2 ^ t1) % (2 ^ t2) +
              2 ^ t2 * ((5 * x + (5 * a0 + 4) / 2 ^ t1) / 2 ^ t2)) := by nth_rewrite 1 [h2]; ring
      _ = ((5 * a0 + 4) % (2 ^ t1) +
            2 ^ t1 * ((5 * x + (5 * a0 + 4) / 2 ^ t1) % (2 ^ t2))) +
            2 ^ (t1 + t2) * ((5 * x + (5 * a0 + 4) / 2 ^ t1) / 2 ^ t2) := by
          rw [pow_add]; ring
  have hlt : (5 * a0 + 4) % (2 ^ t1) +
        2 ^ t1 * ((5 * x + (5 * a0 + 4) / 2 ^ t1) % (2 ^ t2)) < 2 ^ (t1 + t2) :=
    lt_two_pow_add (Nat.mod_lt _ (by positivity : (0 : ℕ) < 2 ^ t1))
      (Nat.mod_lt _ (by positivity : (0 : ℕ) < 2 ^ t2))
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Decomposition (n-7729ba1962, exact form): every length-`t1+t2` cell
element splits as `(a0, x)` with `a0 ∈ cellPre t1` and `x` counted,
with no survival condition on `x`, by `cellAll` at the carry `qOf t1 a0`. -/
theorem cellCount_le_sum_cellAll (t1 t2 o o' : ℕ) :
    cellCount (t1 + t2) o o' ≤
      ∑ a0 ∈ cellPre t1, cellAll t2 (o - oddCount t1 a0)
        (o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) (qOf t1 a0) := by
  have hcard : ((cellPre t1).sigma (fun a0 => (Finset.range (2 ^ t2)).filter
        (fun x => oddCount t2 x = o - oddCount t1 a0 ∧
          oddCount t2 ((5 * x + qOf t1 a0) % (2 ^ t2)) =
            o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))))).card =
      ∑ a0 ∈ cellPre t1, cellAll t2 (o - oddCount t1 a0)
        (o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) (qOf t1 a0) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro a0 _
    rfl
  rw [cellCount_eq_card_cellSet, ← hcard]
  apply Finset.card_le_card_of_injOn
    (fun a => Sigma.mk (a % 2 ^ t1) (a / 2 ^ t1))
  · intro a ha
    obtain ⟨haSurv, haoc, hbSurv, hboc⟩ := Finset.mem_filter.mp ha
    have halt : a < 2 ^ (t1 + t2) := lt_two_pow_of_mem_survSet haSurv
    have hsurvA : survives (t1 + t2) a := (Finset.mem_filter.mp haSurv).2
    have hsurvB : survives (t1 + t2) ((5 * a + 4) % (2 ^ (t1 + t2))) :=
      (Finset.mem_filter.mp hbSurv).2
    set a0 := a % 2 ^ t1 with ha0def
    set x := a / 2 ^ t1 with hxdef
    have ha_eq : a = a0 + 2 ^ t1 * x := (Nat.mod_add_div a (2 ^ t1)).symm
    have ha0lt : a0 < 2 ^ t1 := Nat.mod_lt _ (by positivity)
    have hxlt : x < 2 ^ t2 := by
      rw [hxdef, Nat.div_lt_iff_lt_mul (by positivity : (0 : ℕ) < 2 ^ t1),
        ← pow_add 2 t2 t1, Nat.add_comm t2 t1]
      exact halt
    rw [ha_eq] at hsurvA
    have hsurvA0 : survives t1 a0 := survives_prefix_of hsurvA
    have hb_eq : (5 * a + 4) % (2 ^ (t1 + t2)) =
        (5 * a0 + 4) % (2 ^ t1) + 2 ^ t1 * ((5 * x + qOf t1 a0) % (2 ^ t2)) := by
      rw [ha_eq]; exact five_mul_add_mod_split ha0lt x
    rw [hb_eq] at hsurvB
    have hsurvB0 : survives t1 ((5 * a0 + 4) % (2 ^ t1)) :=
      survives_prefix_of hsurvB
    have ha0mem : a0 ∈ survSet t1 := by
      unfold survSet; rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr ha0lt, hsurvA0⟩
    have hb0mem : (5 * a0 + 4) % (2 ^ t1) ∈ survSet t1 := by
      unfold survSet; rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hsurvB0⟩
    have ha0pre : a0 ∈ cellPre t1 := by
      unfold cellPre; rw [Finset.mem_filter]
      exact ⟨ha0mem, hb0mem⟩
    have eq1 : oddCount t1 a0 + oddCount t2 x = o := by
      have h := oddCount_add_mul_two_pow ha0lt t2 x
      rw [← ha_eq] at h
      omega
    have eq2 : oddCount t1 ((5 * a0 + 4) % (2 ^ t1)) +
        oddCount t2 ((5 * x + qOf t1 a0) % (2 ^ t2)) = o' := by
      have h := oddCount_add_mul_two_pow (a := (5 * a0 + 4) % (2 ^ t1))
        (Nat.mod_lt _ (by positivity : (0 : ℕ) < 2 ^ t1)) t2
        ((5 * x + qOf t1 a0) % (2 ^ t2))
      rw [← hb_eq] at h
      omega
    show (Sigma.mk a0 x : Sigma (fun _ : ℕ => ℕ)) ∈ _
    rw [Finset.mem_coe, Finset.mem_sigma]
    have hxc1 : oddCount t2 x = o - oddCount t1 a0 := by omega
    have hxc2 : oddCount t2 ((5 * x + qOf t1 a0) % (2 ^ t2)) =
        o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1)) := by omega
    refine ⟨ha0pre, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hxc1, hxc2⟩⟩
  · intro a₁ _ a₂ _ h
    dsimp only at h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    have h2' : a₁ / 2 ^ t1 = a₂ / 2 ^ t1 := eq_of_heq h2
    calc a₁ = a₁ % 2 ^ t1 + 2 ^ t1 * (a₁ / 2 ^ t1) := (Nat.mod_add_div _ _).symm
      _ = a₂ % 2 ^ t1 + 2 ^ t1 * (a₂ / 2 ^ t1) := by rw [h1, h2']
      _ = a₂ := Nat.mod_add_div _ _

/-- Grouped form of the decomposition: bound each carry term by the sup
over `q < 5` of `cellAll`, then group prefixes by `(o1, o1')`. -/
theorem cellCount_le_sum_max (t1 t2 o o' : ℕ) :
    cellCount (t1 + t2) o o' ≤
      ∑ o1 ∈ Finset.range (t1 + 1), ∑ o1' ∈ Finset.range (t1 + 1),
        cellCount t1 o1 o1' *
          ((Finset.range 5).sup (fun q => cellAll t2 (o - o1) (o' - o1') q)) := by
  refine le_trans (cellCount_le_sum_cellAll t1 t2 o o') ?_
  have hstep1 : (∑ a0 ∈ cellPre t1, cellAll t2 (o - oddCount t1 a0)
        (o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) (qOf t1 a0)) ≤
      ∑ a0 ∈ cellPre t1, (Finset.range 5).sup
        (fun q => cellAll t2 (o - oddCount t1 a0)
          (o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) q) := by
    apply Finset.sum_le_sum
    intro a0 ha0
    have ha0lt : a0 < 2 ^ t1 :=
      lt_two_pow_of_mem_survSet (Finset.mem_filter.mp ha0).1
    have hq : qOf t1 a0 < 5 := by have := qOf_le_four ha0lt; omega
    exact Finset.le_sup (Finset.mem_range.mpr hq)
  refine le_trans hstep1 ?_
  have hmaps : ∀ a0 ∈ cellPre t1,
      (oddCount t1 a0, oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) ∈
        (Finset.range (t1 + 1)) ×ˢ (Finset.range (t1 + 1)) := by
    intro a0 _
    rw [Finset.mem_product]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (oddCount_le _ _)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (oddCount_le _ _))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun a0 => (Finset.range 5).sup (fun q => cellAll t2 (o - oddCount t1 a0)
      (o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) q)),
    ← Finset.sum_product']
  apply Finset.sum_le_sum
  intro y _
  have hconst : ∀ a0 ∈ (cellPre t1).filter
        (fun a0 => (oddCount t1 a0, oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) = y),
      (Finset.range 5).sup (fun q => cellAll t2 (o - oddCount t1 a0)
          (o' - oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) q) =
        (Finset.range 5).sup (fun q => cellAll t2 (o - y.1) (o' - y.2) q) := by
    intro a0 ha0
    have hpair := (Finset.mem_filter.mp ha0).2
    have hp1 : oddCount t1 a0 = y.1 := congrArg Prod.fst hpair
    have hp2 : oddCount t1 ((5 * a0 + 4) % (2 ^ t1)) = y.2 := congrArg Prod.snd hpair
    rw [hp1, hp2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcardle : ((cellPre t1).filter
        (fun a0 => (oddCount t1 a0, oddCount t1 ((5 * a0 + 4) % (2 ^ t1))) = y)).card ≤
      cellCount t1 y.1 y.2 := by
    rw [cellCount_eq_card_cellSet]
    apply Finset.card_le_card
    intro a0 ha0
    obtain ⟨ha0pre, hpair⟩ := Finset.mem_filter.mp ha0
    obtain ⟨ha0s, ha0b⟩ := Finset.mem_filter.mp ha0pre
    obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp hpair
    unfold cellSet
    rw [Finset.mem_filter]
    exact ⟨ha0s, hp1, ha0b, hp2⟩
  exact Nat.mul_le_mul hcardle le_rfl

end CollatzConjecture.EdgeCellDecomp
