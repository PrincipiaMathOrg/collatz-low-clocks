import Mathlib

/-!
# Dissociation of `3`-adically graded increments; `|A| = 2^t`, `|A - A| = 3^t`, `E₂(A) = 6^t`
(n-72b0cdcecf §1)

For `a + t ≤ n` and units `u_j` (`3 ∤ u_j`), `Δ_j = 3^(a+j) u_j` in `ZMod (3^n)`, `j < t`.
`sig c = Σ_j c_j Δ_j`.

* `key`: if `3 ∤ v_j` or `v_j = 0` for `j < t` and `3^t ∣ Σ_{j<t} 3^j v_j`, all `v_j = 0`.
* `sig_inj`: `sig c = sig c'` with `|c_j - c'_j| ≤ 2` forces `c = c'`.
* `signed_distinct`: signed sums with `c_j ∈ {-1,0,1}` are distinct.
* `card_A`: the subset-sum set `A` has `|A| = 2^t`.
* `card_diff`: `|A - A| = 3^t`.
* `energy`: `E₂(A) = #{(x,y,z,w) ∈ A^4 : x + y = z + w} = 6^t`.
-/

namespace CollatzConjecture.TernaryDissociation

open Finset

theorem key (t : ℕ) : ∀ v : ℕ → ℤ, (∀ j < t, v j = 0 ∨ ¬ (3:ℤ) ∣ v j) →
    (3:ℤ) ^ t ∣ ∑ j ∈ range t, 3 ^ j * v j → ∀ j < t, v j = 0 := by
  induction t with
  | zero => intro v _ _ j hj; omega
  | succ t ih =>
    intro v hv hd
    rw [Finset.sum_range_succ'] at hd
    have hs : ∑ j ∈ range t, (3:ℤ) ^ (j + 1) * v (j + 1)
        = 3 * ∑ j ∈ range t, 3 ^ j * v (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs, pow_zero, one_mul] at hd
    have h3' : (3:ℤ) ∣ 3 * ∑ j ∈ range t, 3 ^ j * v (j + 1) + v 0 :=
      (dvd_pow_self 3 (Nat.succ_ne_zero t)).trans hd
    have h3 : (3:ℤ) ∣ v 0 := by
      have := dvd_sub h3' (dvd_mul_right 3 (∑ j ∈ range t, 3 ^ j * v (j + 1)))
      simpa using this
    have hv0 : v 0 = 0 := (hv 0 (by omega)).resolve_right (not_not.mpr h3)
    rw [hv0, add_zero, pow_succ'] at hd
    have hd' := (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).mp hd
    have hz := ih (fun j => v (j + 1)) (fun j hj => hv (j + 1) (by omega)) hd'
    intro j hj
    cases j with
    | zero => exact hv0
    | succ j => exact hz j (by omega)

/-- Integer value of `Σ_j c_j 3^(a+j) u_j`. -/
def Isum (a t : ℕ) (u : Fin t → ℤ) (c : Fin t → ℤ) : ℤ :=
  ∑ j : Fin t, c j * 3 ^ (a + (j : ℕ)) * u j

/-- `sig c = Σ_j c_j Δ_j` in `ZMod (3^n)`. -/
def sig (n a t : ℕ) (u : Fin t → ℤ) (c : Fin t → ℤ) : ZMod (3 ^ n) :=
  (Isum a t u c : ZMod (3 ^ n))

theorem Isum_sub (a t : ℕ) (u c c' : Fin t → ℤ) :
    Isum a t u c - Isum a t u c' = Isum a t u (c - c') := by
  unfold Isum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

theorem Isum_add (a t : ℕ) (u c c' : Fin t → ℤ) :
    Isum a t u c + Isum a t u c' = Isum a t u (c + c') := by
  unfold Isum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

theorem sig_sub (n a t : ℕ) (u c c' : Fin t → ℤ) :
    sig n a t u c - sig n a t u c' = sig n a t u (c - c') := by
  unfold sig
  rw [← Int.cast_sub, Isum_sub]

theorem sig_add (n a t : ℕ) (u c c' : Fin t → ℤ) :
    sig n a t u c + sig n a t u c' = sig n a t u (c + c') := by
  unfold sig
  rw [← Int.cast_add, Isum_add]

theorem inj_bounded (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j) (hat : a + t ≤ n)
    (c : Fin t → ℤ) (hc : ∀ j, -2 ≤ c j ∧ c j ≤ 2) (h : (3:ℤ) ^ n ∣ Isum a t u c) :
    ∀ j, c j = 0 := by
  classical
  let v : ℕ → ℤ := fun j => if hj : j < t then c ⟨j, hj⟩ * u ⟨j, hj⟩ else 0
  have hvj : ∀ j : Fin t, v j = c j * u j := fun j => by
    simp only [v, dif_pos j.isLt, Fin.eta]
  have hI : Isum a t u c = 3 ^ a * ∑ j ∈ range t, 3 ^ j * v j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (3:ℤ) ^ j * v j) t, Finset.mul_sum]
    unfold Isum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvj j, pow_add]
    ring
  have hS : (3:ℤ) ^ t ∣ ∑ j ∈ range t, 3 ^ j * v j := by
    rw [hI, show n = a + (n - a) by omega, pow_add] at h
    have h' := (mul_dvd_mul_iff_left (pow_ne_zero a (by norm_num : (3:ℤ) ≠ 0))).mp h
    exact (pow_dvd_pow 3 (by omega)).trans h'
  have hv : ∀ j < t, v j = 0 ∨ ¬ (3:ℤ) ∣ v j := by
    intro j hj
    have e : v j = c ⟨j, hj⟩ * u ⟨j, hj⟩ := by simp only [v, dif_pos hj]
    by_cases h0 : c ⟨j, hj⟩ = 0
    · left
      rw [e, h0, zero_mul]
    · right
      rw [e]
      intro h3
      rcases (Int.prime_three.dvd_mul).mp h3 with h3 | h3
      · have := hc ⟨j, hj⟩
        omega
      · exact hu _ h3
  have hz := key t v hv hS
  intro j
  have := hz j j.isLt
  rw [hvj j] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact h0
  · exfalso
    apply hu j
    rw [h0]
    exact dvd_zero 3

theorem sig_inj (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j) (hat : a + t ≤ n)
    (c c' : Fin t → ℤ) (hb : ∀ j, -2 ≤ c' j - c j ∧ c' j - c j ≤ 2)
    (h : sig n a t u c = sig n a t u c') : ∀ j, c j = c' j := by
  unfold sig at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  push_cast at h
  rw [Isum_sub] at h
  have hz := inj_bounded n a t u hu hat (c' - c)
    (fun j => by simp only [Pi.sub_apply]; exact hb j) h
  intro j
  have := hz j
  simp only [Pi.sub_apply] at this
  linarith

/-- Signed sums with coefficients in `{-1, 0, 1}` are distinct. -/
theorem signed_distinct (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j)
    (hat : a + t ≤ n) (c c' : Fin t → ℤ) (hc : ∀ j, c j ∈ ({-1, 0, 1} : Finset ℤ))
    (hc' : ∀ j, c' j ∈ ({-1, 0, 1} : Finset ℤ)) (h : sig n a t u c = sig n a t u c') :
    c = c' := by
  funext j
  refine sig_inj n a t u hu hat c c' (fun i => ?_) h j
  have h1 := hc i
  have h2 := hc' i
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  omega

/-- `0/1` indicator. -/
def β (x : Bool) : ℤ := if x then 1 else 0

theorem β_le (x : Bool) : 0 ≤ β x ∧ β x ≤ 1 := by
  cases x <;> simp [β]

/-- Coefficient vector of a subset. -/
def bv {t : ℕ} (e : Fin t → Bool) : Fin t → ℤ := fun j => β (e j)

/-- The subset-sum set `A = {Σ_{j ∈ S} Δ_j : S ⊆ [t]}`. -/
def A (n a t : ℕ) (u : Fin t → ℤ) : Finset (ZMod (3 ^ n)) :=
  Finset.univ.image (fun e : Fin t → Bool => sig n a t u (bv e))

theorem mem_A (n a t : ℕ) (u : Fin t → ℤ) (e : Fin t → Bool) :
    sig n a t u (bv e) ∈ A n a t u := by
  unfold A
  exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩

theorem bv_inj (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j) (hat : a + t ≤ n)
    {e e' : Fin t → Bool} (h : sig n a t u (bv e) = sig n a t u (bv e')) : e = e' := by
  funext j
  have := sig_inj n a t u hu hat (bv e) (bv e') (fun i => by
    have := β_le (e i)
    have := β_le (e' i)
    simp only [bv]
    omega) h j
  simp only [bv] at this
  revert this
  cases e j <;> cases e' j <;> simp [β]

theorem card_A (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j) (hat : a + t ≤ n) :
    (A n a t u).card = 2 ^ t := by
  unfold A
  rw [Finset.card_image_of_injective _ (fun e e' h => bv_inj n a t u hu hat h),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The difference set `A - A`. -/
def D (n a t : ℕ) (u : Fin t → ℤ) : Finset (ZMod (3 ^ n)) :=
  (A n a t u ×ˢ A n a t u).image (fun p => p.1 - p.2)

theorem D_eq (n a t : ℕ) (u : Fin t → ℤ) :
    D n a t u = (Fintype.piFinset (fun _ : Fin t => ({-1, 0, 1} : Finset ℤ))).image
      (sig n a t u) := by
  ext x
  simp only [D, A, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨y, z, ⟨⟨e1, rfl⟩, ⟨e2, rfl⟩⟩, rfl⟩
    refine ⟨bv e1 - bv e2, fun j => ?_, ?_⟩
    · simp only [Pi.sub_apply, bv]
      cases e1 j <;> cases e2 j <;> simp [β]
    · rw [sig_sub]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨sig n a t u (bv (fun j => decide (c j = 1))),
      sig n a t u (bv (fun j => decide (c j = -1))), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    rw [sig_sub]
    congr 1
    funext j
    have := hc j
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> simp [bv, β, h]

theorem card_diff (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j) (hat : a + t ≤ n) :
    (D n a t u).card = 3 ^ t := by
  have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by
    first
      | rfl
      | decide
      | simp
  rw [D_eq, Finset.card_image_of_injOn, Fintype.card_piFinset, Finset.prod_const, h3,
    Finset.card_univ, Fintype.card_fin]
  intro c hc c' hc' h
  exact signed_distinct n a t u hu hat c c' (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hc))
    (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hc')) h

/-- Coordinate patterns `(x,y,z,w) ∈ {0,1}^4` with `x + y = z + w`. -/
def S6 : Finset (Bool × Bool × Bool × Bool) :=
  Finset.univ.filter (fun q => β q.1 + β q.2.1 = β q.2.2.1 + β q.2.2.2)

theorem card_S6 : S6.card = 6 := by
  first
    | decide
    | rfl

/-- Additive energy `E₂(A) = #{(x,y,z,w) ∈ A^4 : x + y = z + w}`. -/
def E2 (n a t : ℕ) (u : Fin t → ℤ) : ℕ :=
  ((A n a t u ×ˢ A n a t u ×ˢ A n a t u ×ˢ A n a t u).filter
    (fun p => p.1 + p.2.1 = p.2.2.1 + p.2.2.2)).card

theorem energy (n a t : ℕ) (u : Fin t → ℤ) (hu : ∀ j, ¬ (3:ℤ) ∣ u j) (hat : a + t ≤ n) :
    E2 n a t u = 6 ^ t := by
  have hS : (Fintype.piFinset (fun _ : Fin t => S6)).card = 6 ^ t := by
    rw [Fintype.card_piFinset, Finset.prod_const, card_S6, Finset.card_univ, Fintype.card_fin]
  rw [← hS]
  unfold E2
  symm
  refine Finset.card_bij (fun f _ => (sig n a t u (bv fun j => (f j).1),
      sig n a t u (bv fun j => (f j).2.1), sig n a t u (bv fun j => (f j).2.2.1),
      sig n a t u (bv fun j => (f j).2.2.2))) ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨mem_A _ _ _ _ _, mem_A _ _ _ _ _, mem_A _ _ _ _ _, mem_A _ _ _ _ _⟩
    · dsimp only
      rw [sig_add, sig_add]
      congr 1
      funext j
      have := hf j
      simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simpa [bv] using this
  · intro f _ f' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have k1 := congrFun (bv_inj n a t u hu hat h1)
    have k2 := congrFun (bv_inj n a t u hu hat h2)
    have k3 := congrFun (bv_inj n a t u hu hat h3)
    have k4 := congrFun (bv_inj n a t u hu hat h4)
    funext j
    exact Prod.ext (k1 j) (Prod.ext (k2 j) (Prod.ext (k3 j) (k4 j)))
  · rintro ⟨p1, p2, p3, p4⟩ hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_product] at hp1
    obtain ⟨m1, m2, m3, m4⟩ := hp1
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at m1 m2 m3 m4
    obtain ⟨e1, r1⟩ := m1
    obtain ⟨e2, r2⟩ := m2
    obtain ⟨e3, r3⟩ := m3
    obtain ⟨e4, r4⟩ := m4
    refine ⟨fun j => (e1 j, e2 j, e3 j, e4 j), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : sig n a t u (bv e1 + bv e2) = sig n a t u (bv e3 + bv e4) := by
        rw [← sig_add, ← sig_add, r1, r2, r3, r4]
        exact hp2
      have := sig_inj n a t u hu hat (bv e1 + bv e2) (bv e3 + bv e4) (fun i => by
        have := β_le (e1 i)
        have := β_le (e2 i)
        have := β_le (e3 i)
        have := β_le (e4 i)
        simp only [Pi.add_apply, bv]
        omega) hsum j
      simpa [bv] using this
    · subst r1 r2 r3 r4
      rfl

end CollatzConjecture.TernaryDissociation
