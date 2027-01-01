import Mathlib

/-!
# Countable two-sided matching through a factored isomorphism over `ZMod 2`

Let `X : F₂^(I) → F₂^(J)` and `Y : F₂^(J) → F₂^(K)` be linear maps between countable
direct sums (finitely supported functions) with `Y ∘ X` bijective. Then there are an
injection `f : I → J` and a bijection `g : I ≃ K` with `X_{f i, i} = 1` and
`Y_{g i, f i} = 1` for every `i` (note n-7783abfdc4).

Proof: a "safe deletion" of one input `i`, one middle coordinate `j` and one output `k`
keeps the residual product bijective; a safe triple exists through any prescribed
input and through any prescribed output; alternate along enumerations of `I` and `K`.
No row-finiteness is assumed.
-/

namespace CollatzConjecture.CountableTwoSidedMatching

local notation "F" => ZMod 2

/-! ## Arithmetic of `ZMod 2` -/

theorem f2_add_self (x : F) : x + x = 0 := by revert x; decide

theorem f2_mul_ne (x y : F) (h : x * y ≠ 0) : x = 1 ∧ y = 1 := by revert x y; decide

theorem f2_inj (a s hu hd ui di : F) (h1 : a + a * hu + s * hd = 0) (h2 : a * ui + s * di = 0)
    (h3 : (1 + hu) * di + hd * ui = 1) : a = 0 ∧ s = 0 := by
  revert a s hu hd ui di; decide

theorem f2_surj (hz zi hu hd ui di : F) (h3 : (1 + hu) * di + hd * ui = 1) :
    ∃ a c : F, hz + a * hu + c * hd = a ∧ zi + a * ui + c * di = 0 := by
  revert hz zi hu hd ui di; decide

theorem f2_L1 (a : F) : (1 + a) * 1 + 1 * a = 1 := by revert a; decide

theorem fs_add_self {α : Type*} (w : α →₀ F) : w + w = 0 := by
  ext a; rw [Finsupp.add_apply, f2_add_self, Finsupp.zero_apply]

/-! ## Killing coordinates and vanishing subspaces -/

section Kill
variable {α : Type*}

open Classical in
/-- Set the coordinates in `D` to zero. -/
noncomputable def kill (D : Set α) : (α →₀ F) →ₗ[F] (α →₀ F) where
  toFun v := v.filter (fun a => a ∉ D)
  map_add' v w := Finsupp.filter_add
  map_smul' c v := by simp only [RingHom.id_apply]; exact Finsupp.filter_smul

theorem kill_of_mem {D : Set α} {a : α} (ha : a ∈ D) (v : α →₀ F) : kill D v a = 0 := by
  classical
  simp [kill, Finsupp.filter_apply, ha]

theorem kill_of_nmem {D : Set α} {a : α} (ha : a ∉ D) (v : α →₀ F) : kill D v a = v a := by
  classical
  simp [kill, Finsupp.filter_apply, ha]

/-- Finitely supported vectors vanishing on `D`. -/
def vanish (D : Set α) : Submodule F (α →₀ F) where
  carrier := {v | ∀ a ∈ D, v a = 0}
  add_mem' := by
    intro v w hv hw a ha
    rw [Finsupp.add_apply, hv a ha, hw a ha, add_zero]
  zero_mem' := by
    intro a _
    rfl
  smul_mem' := by
    intro c v hv a ha
    rw [Finsupp.smul_apply, hv a ha, smul_zero]

theorem mem_vanish {D : Set α} {v : α →₀ F} : v ∈ vanish D ↔ ∀ a ∈ D, v a = 0 := Iff.rfl

theorem kill_mem_vanish (D : Set α) (v : α →₀ F) : kill D v ∈ vanish D :=
  mem_vanish.2 fun _ ha => kill_of_mem ha v

theorem single_mem_vanish {D : Set α} {i : α} (hi : i ∉ D) :
    Finsupp.single i (1 : F) ∈ vanish D := by
  classical
  refine mem_vanish.2 fun a ha => ?_
  rw [Finsupp.single_apply, if_neg (fun e => hi (by rw [e]; exact ha))]

theorem kill_single_of_mem {D : Set α} {j : α} (hj : j ∈ D) :
    kill D (Finsupp.single j (1 : F)) = 0 := by
  classical
  ext a
  by_cases ha : a ∈ D
  · rw [kill_of_mem ha, Finsupp.zero_apply]
  · rw [kill_of_nmem ha, Finsupp.single_apply, if_neg (fun e => ha (by rw [← e]; exact hj)),
      Finsupp.zero_apply]

theorem kill_single_of_nmem {D : Set α} {j : α} (hj : j ∉ D) :
    kill D (Finsupp.single j (1 : F)) = Finsupp.single j 1 := by
  classical
  ext a
  by_cases ha : a ∈ D
  · rw [kill_of_mem ha, Finsupp.single_apply, if_neg (fun e => hj (by rw [e]; exact ha))]
  · rw [kill_of_nmem ha]

theorem kill_empty (v : α →₀ F) : kill (∅ : Set α) v = v := by
  ext a
  exact kill_of_nmem (by simp) v

theorem kill_insert {D : Set α} {j : α} (hj : j ∉ D) (w : α →₀ F) :
    kill (insert j D) w = kill D w + kill D w j • Finsupp.single j (1 : F) := by
  classical
  ext a
  by_cases ha : a = j
  · subst ha
    rw [kill_of_mem (Set.mem_insert _ _), Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, f2_add_self]
  · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm ha),
      smul_zero, add_zero]
    by_cases hD : a ∈ D
    · rw [kill_of_mem (Set.mem_insert_of_mem _ hD), kill_of_mem hD]
    · have h' : a ∉ insert j D := by
        rintro (e | e)
        · exact ha e
        · exact hD e
      rw [kill_of_nmem h', kill_of_nmem hD]

theorem mem_vanish_insert {D : Set α} {i : α} {v : α →₀ F} :
    v ∈ vanish (insert i D) ↔ v ∈ vanish D ∧ v i = 0 := by
  constructor
  · intro h
    exact ⟨mem_vanish.2 fun a ha => mem_vanish.1 h a (Set.mem_insert_of_mem _ ha),
      mem_vanish.1 h i (Set.mem_insert _ _)⟩
  · rintro ⟨h1, h2⟩
    refine mem_vanish.2 fun a ha => ?_
    rcases ha with e | ha
    · rw [e]; exact h2
    · exact mem_vanish.1 h1 a ha

theorem fsum_apply {ι : Type*} (s : Finset ι) (g : ι → α →₀ F) (a : α) :
    (∑ c ∈ s, g c) a = ∑ c ∈ s, g c a := by
  have := map_sum (Finsupp.lapply a : (α →₀ F) →ₗ[F] F) g s
  simpa only [Finsupp.lapply_apply] using this

theorem expand {M : Type*} [AddCommMonoid M] [Module F M] (L : (α →₀ F) →ₗ[F] M)
    (v : α →₀ F) : L v = ∑ a ∈ v.support, v a • L (Finsupp.single a 1) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, Finsupp.smul_single_one]

end Kill

/-! ## One safe deletion (abstract form) -/

theorem step_abstract {I K : Type*} (R : (I →₀ F) →ₗ[F] (K →₀ F)) (V : Submodule F (I →₀ F))
    (W : Submodule F (K →₀ F)) (bij : Set.BijOn R V W)
    (h : (I →₀ F) →ₗ[F] F) (β : K →₀ F) (hβ : β ∈ W) (i : I) (k : K)
    (hk : Finsupp.single k (1 : F) ∈ W)
    (u d : I →₀ F) (hu : u ∈ V) (hd : d ∈ V) (Ru : R u = β) (Rd : R d = Finsupp.single k 1)
    (safe : (1 + h u) * d i + h d * u i = 1)
    (G : (I →₀ F) → (K →₀ F))
    (hG : ∀ v, G v = (R v + h v • β) + (R v + h v • β) k • Finsupp.single k (1 : F)) :
    Set.BijOn G {v | v ∈ V ∧ v i = 0} {w | w ∈ W ∧ w k = 0} := by
  have Gadd : ∀ x y, G (x + y) = G x + G y := by
    intro x y
    simp only [hG, map_add, add_smul, Finsupp.add_apply]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hv, -⟩
    show G v ∈ W ∧ G v k = 0
    refine ⟨?_, ?_⟩
    · rw [hG]
      exact W.add_mem (W.add_mem (bij.mapsTo hv) (W.smul_mem _ hβ)) (W.smul_mem _ hk)
    · rw [hG, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, f2_add_self]
  · rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩ hxy
    obtain ⟨z, hzdef⟩ : ∃ z, z = x + y := ⟨_, rfl⟩
    have hz : z ∈ V := by rw [hzdef]; exact V.add_mem hx hy
    have hzi : z i = 0 := by rw [hzdef, Finsupp.add_apply, hxi, hyi, add_zero]
    have hGz : G z = 0 := by rw [hzdef, Gadd, hxy, fs_add_self]
    obtain ⟨s, hs⟩ : ∃ s, s = (R z + h z • β) k := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = h z := ⟨_, rfl⟩
    have key : R (z + a • u + s • d) = G z := by
      rw [hG, map_add, map_add, map_smul, map_smul, Ru, Rd, ← hs, ← ha]
    have hmem : z + a • u + s • d ∈ V :=
      V.add_mem (V.add_mem hz (V.smul_mem _ hu)) (V.smul_mem _ hd)
    have h0 : z + a • u + s • d = 0 :=
      bij.injOn hmem V.zero_mem (by rw [key, hGz, map_zero])
    have e1 : a + a * h u + s * h d = 0 := by
      have := congrArg h h0
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_zero, ← ha] at this
      exact this
    have e2 : a * u i + s * d i = 0 := by
      have := congrArg (fun w => w i) h0
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at this
      rw [hzi, zero_add] at this
      exact this
    obtain ⟨ha0, hs0⟩ := f2_inj _ _ _ _ _ _ e1 e2 safe
    rw [ha0, hs0, zero_smul, zero_smul, add_zero, add_zero] at h0
    calc x = x + (y + y) := by rw [fs_add_self, add_zero]
      _ = z + y := by rw [hzdef, add_assoc]
      _ = y := by rw [h0, zero_add]
  · rintro w ⟨hw, hwk⟩
    obtain ⟨z, hz, Rz⟩ := bij.surjOn hw
    obtain ⟨a, c, hc1, hc2⟩ := f2_surj (h z) (z i) (h u) (h d) (u i) (d i) safe
    refine ⟨z + a • u + c • d,
      ⟨V.add_mem (V.add_mem hz (V.smul_mem _ hu)) (V.smul_mem _ hd), ?_⟩, ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact hc2
    · have hv : h (z + a • u + c • d) = a := by
        simp only [map_add, map_smul, smul_eq_mul]
        exact hc1
      have S : R (z + a • u + c • d) + h (z + a • u + c • d) • β
          = w + c • Finsupp.single k (1 : F) := by
        rw [hv, map_add, map_add, map_smul, map_smul, Rz, Ru, Rd]
        rw [show w + a • β + c • Finsupp.single k (1 : F) + a • β
            = w + c • Finsupp.single k (1 : F) + (a + a) • β by rw [add_smul]; abel,
          f2_add_self, zero_smul, add_zero]
      rw [hG, S, Finsupp.add_apply, hwk, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, zero_add, add_assoc, ← add_smul, f2_add_self, zero_smul, add_zero]

/-! ## The residual product and safe deletions in coordinates -/

section Concrete
variable {I J K : Type*} (X : (I →₀ F) →ₗ[F] (J →₀ F)) (Y : (J →₀ F) →ₗ[F] (K →₀ F))

/-- The product with middle coordinates `Dj` and outputs `Dk` deleted. -/
noncomputable def res (Dj : Set J) (Dk : Set K) : (I →₀ F) →ₗ[F] (K →₀ F) :=
  (kill Dk).comp (Y.comp ((kill Dj).comp X))

/-- After deleting inputs `Di`, middles `Dj`, outputs `Dk`, the residual product is bijective. -/
def Good (Di : Set I) (Dj : Set J) (Dk : Set K) : Prop :=
  Set.BijOn (res X Y Dj Dk) (vanish Di : Set (I →₀ F)) (vanish Dk : Set (K →₀ F))

theorem step_concrete {Di : Set I} {Dj : Set J} {Dk : Set K} (hG : Good X Y Di Dj Dk)
    {i : I} {j : J} {k : K} (hj : j ∉ Dj) (hk : k ∉ Dk)
    {u d : I →₀ F} (hu : u ∈ vanish Di) (hd : d ∈ vanish Di)
    (Ru : res X Y Dj Dk u = kill Dk (Y (Finsupp.single j 1)))
    (Rd : res X Y Dj Dk d = Finsupp.single k 1)
    (safe : (1 + kill Dj (X u) j) * d i + kill Dj (X d) j * u i = 1) :
    Good X Y (insert i Di) (insert j Dj) (insert k Dk) := by
  have e1 : (vanish (insert i Di) : Set (I →₀ F)) = {v | v ∈ vanish Di ∧ v i = 0} := by
    ext v; exact mem_vanish_insert
  have e2 : (vanish (insert k Dk) : Set (K →₀ F)) = {w | w ∈ vanish Dk ∧ w k = 0} := by
    ext w; exact mem_vanish_insert
  unfold Good
  rw [e1, e2]
  exact step_abstract (res X Y Dj Dk) (vanish Di) (vanish Dk) hG
    ((Finsupp.lapply j).comp ((kill Dj).comp X)) _ (kill_mem_vanish _ _) i k
    (single_mem_vanish hk) u d hu hd Ru Rd
    (by simp only [LinearMap.comp_apply, Finsupp.lapply_apply]; exact safe) _
    (fun v => by
      simp only [res, LinearMap.comp_apply, Finsupp.lapply_apply]
      rw [kill_insert hj, map_add, map_smul, kill_insert hk, map_add, map_smul])

theorem cover_i {Di : Set I} {Dj : Set J} {Dk : Set K} (hG : Good X Y Di Dj Dk)
    {i : I} (hi : i ∉ Di) :
    ∃ p : J × K, p.1 ∉ Dj ∧ p.2 ∉ Dk ∧ X (Finsupp.single i 1) p.1 = 1 ∧
      Y (Finsupp.single p.1 1) p.2 = 1 ∧ Good X Y (insert i Di) (insert p.1 Dj) (insert p.2 Dk) := by
  classical
  have surj : ∀ w ∈ vanish Dk, ∃ v ∈ vanish Di, res X Y Dj Dk v = w := fun w hw => by
    obtain ⟨v, hv, e⟩ := hG.surjOn hw
    exact ⟨v, hv, e⟩
  have inj : ∀ v ∈ vanish Di, ∀ v' ∈ vanish Di, res X Y Dj Dk v = res X Y Dj Dk v' → v = v' :=
    fun v hv v' hv' e => hG.injOn hv hv' e
  choose u hu Ru using fun j : J =>
    surj (kill Dk (Y (kill Dj (Finsupp.single j 1)))) (kill_mem_vanish _ _)
  have hsum_mem : ∑ j ∈ (X (Finsupp.single i 1)).support, X (Finsupp.single i 1) j • u j
      ∈ vanish Di :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
  have eq1 : Finsupp.single i (1 : F)
      = ∑ j ∈ (X (Finsupp.single i 1)).support, X (Finsupp.single i 1) j • u j := by
    apply inj _ (single_mem_vanish hi) _ hsum_mem
    rw [map_sum]
    simp only [map_smul, Ru]
    have := expand ((kill Dk).comp (Y.comp (kill Dj))) (X (Finsupp.single i 1))
    simp only [LinearMap.comp_apply] at this
    rw [show res X Y Dj Dk (Finsupp.single i 1)
        = kill Dk (Y (kill Dj (X (Finsupp.single i 1)))) from rfl, this]
  have hcoord : ∑ j ∈ (X (Finsupp.single i 1)).support, X (Finsupp.single i 1) j * u j i = 1 := by
    have := congrArg (fun w => w i) eq1
    simp only [Finsupp.single_eq_same, fsum_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  have hne : ∑ j ∈ (X (Finsupp.single i 1)).support, X (Finsupp.single i 1) j * u j i ≠ 0 := by
    rw [hcoord]; exact one_ne_zero
  obtain ⟨j, -, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hxj, huj⟩ := f2_mul_ne _ _ hj0
  have hjD : j ∉ Dj := by
    intro hjD
    have h0 : u j = 0 := inj _ (hu j) _ (Submodule.zero_mem _)
      (by rw [Ru, kill_single_of_mem hjD]; simp)
    rw [h0, Finsupp.zero_apply] at huj
    exact zero_ne_one huj
  have Ru' := Ru j
  rw [kill_single_of_nmem hjD] at Ru'
  choose d hd Rd using fun k : K => surj (kill Dk (Finsupp.single k 1)) (kill_mem_vanish _ _)
  have eq2 : u j = ∑ k ∈ (Y (Finsupp.single j 1)).support, Y (Finsupp.single j 1) k • d k := by
    apply inj _ (hu j) _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hd k))
    rw [Ru', map_sum]
    simp only [map_smul, Rd]
    exact expand (kill Dk) (Y (Finsupp.single j 1))
  obtain ⟨hh, hhh⟩ : ∃ hh : (I →₀ F) →ₗ[F] F, ∀ z, hh z = kill Dj (X z) j :=
    ⟨(Finsupp.lapply j).comp ((kill Dj).comp X), fun z => rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : (I →₀ F) →ₗ[F] (I →₀ F),
      ∀ z, LL z = (1 + hh (u j)) • z + hh z • u j :=
    ⟨(1 + hh (u j)) • LinearMap.id + hh.smulRight (u j), fun z => by simp⟩
  have LLu : LL (u j) = u j := by
    rw [hLL, add_smul, one_smul, add_assoc, ← add_smul, f2_add_self, zero_smul, add_zero]
  have hsum2 : ∑ k ∈ (Y (Finsupp.single j 1)).support,
      Y (Finsupp.single j 1) k * LL (d k) i = 1 := by
    have h1 : LL (u j) i = 1 := by rw [LLu]; exact huj
    rw [eq2, map_sum] at h1
    simp only [map_smul, fsum_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  have hne2 : ∑ k ∈ (Y (Finsupp.single j 1)).support,
      Y (Finsupp.single j 1) k * LL (d k) i ≠ 0 := by
    rw [hsum2]; exact one_ne_zero
  obtain ⟨k, -, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  obtain ⟨hyk, hLk⟩ := f2_mul_ne _ _ hk0
  have hkD : k ∉ Dk := by
    intro hkD
    have h0 : d k = 0 := inj _ (hd k) _ (Submodule.zero_mem _)
      (by rw [Rd, kill_single_of_mem hkD]; simp)
    rw [h0, map_zero, Finsupp.zero_apply] at hLk
    exact zero_ne_one hLk
  have Rd' := Rd k
  rw [kill_single_of_nmem hkD] at Rd'
  have safe : (1 + kill Dj (X (u j)) j) * d k i + kill Dj (X (d k)) j * u j i = 1 := by
    rw [hLL, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, hhh, hhh] at hLk
    exact hLk
  exact ⟨(j, k), hjD, hkD, hxj, hyk, step_concrete X Y hG hjD hkD (hu j) (hd k) Ru' Rd' safe⟩

theorem cover_k {Di : Set I} {Dj : Set J} {Dk : Set K} (hG : Good X Y Di Dj Dk)
    {k : K} (hk : k ∉ Dk) :
    ∃ p : I × J, p.1 ∉ Di ∧ p.2 ∉ Dj ∧ X (Finsupp.single p.1 1) p.2 = 1 ∧
      Y (Finsupp.single p.2 1) k = 1 ∧ Good X Y (insert p.1 Di) (insert p.2 Dj) (insert k Dk) := by
  classical
  have surj : ∀ w ∈ vanish Dk, ∃ v ∈ vanish Di, res X Y Dj Dk v = w := fun w hw => by
    obtain ⟨v, hv, e⟩ := hG.surjOn hw
    exact ⟨v, hv, e⟩
  obtain ⟨d, hd, Rd⟩ := surj _ (single_mem_vanish hk)
  have e0 := expand ((kill Dk).comp (Y.comp (kill Dj))) (X d)
  simp only [LinearMap.comp_apply] at e0
  have Rd2 : kill Dk (Y (kill Dj (X d))) = Finsupp.single k 1 := Rd
  rw [Rd2] at e0
  have hcoord : ∑ j ∈ (X d).support, X d j * kill Dk (Y (kill Dj (Finsupp.single j 1))) k = 1 := by
    have := congrArg (fun w => w k) e0
    simp only [Finsupp.single_eq_same, fsum_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  have hne : ∑ j ∈ (X d).support, X d j * kill Dk (Y (kill Dj (Finsupp.single j 1))) k ≠ 0 := by
    rw [hcoord]; exact one_ne_zero
  obtain ⟨j, -, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hxj, hb⟩ := f2_mul_ne _ _ hj0
  have hjD : j ∉ Dj := by
    intro hjD
    rw [kill_single_of_mem hjD, map_zero, map_zero, Finsupp.zero_apply] at hb
    exact zero_ne_one hb
  rw [kill_single_of_nmem hjD, kill_of_nmem hk] at hb
  obtain ⟨u, hu, Ru⟩ := surj (kill Dk (Y (Finsupp.single j 1))) (kill_mem_vanish _ _)
  obtain ⟨hh, hhh⟩ : ∃ hh : (I →₀ F) →ₗ[F] F, ∀ z, hh z = kill Dj (X z) j :=
    ⟨(Finsupp.lapply j).comp ((kill Dj).comp X), fun z => rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : (I →₀ F) →ₗ[F] (I →₀ F),
      ∀ z, LL z = (1 + hh u) • z + hh z • u :=
    ⟨(1 + hh u) • LinearMap.id + hh.smulRight u, fun z => by simp⟩
  have hhd : hh d = 1 := by rw [hhh, kill_of_nmem hjD]; exact hxj
  have hLd_mem : LL d ∈ vanish Di := by
    rw [hLL]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hd) (Submodule.smul_mem _ _ hu)
  have hhL : hh (LL d) = 1 := by
    rw [hLL, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hhd, f2_L1]
  have hXL : X (LL d) j = 1 := by
    rw [← kill_of_nmem hjD (X (LL d)), ← hhh]; exact hhL
  have e1 := expand X (LL d)
  have hcoord2 : ∑ i ∈ (LL d).support, LL d i * X (Finsupp.single i 1) j = 1 := by
    have := congrArg (fun w => w j) e1
    simp only [fsum_apply, Finsupp.smul_apply, smul_eq_mul] at this
    rw [← this]; exact hXL
  have hne2 : ∑ i ∈ (LL d).support, LL d i * X (Finsupp.single i 1) j ≠ 0 := by
    rw [hcoord2]; exact one_ne_zero
  obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  obtain ⟨hLi, hxi⟩ := f2_mul_ne _ _ hi0
  have hiD : i ∉ Di := by
    intro hiD
    rw [mem_vanish.1 hLd_mem i hiD] at hLi
    exact zero_ne_one hLi
  have safe : (1 + kill Dj (X u) j) * d i + kill Dj (X d) j * u i = 1 := by
    rw [hLL, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, hhh, hhh] at hLi
    exact hLi
  exact ⟨(i, j), hiD, hjD, hxi, hb, step_concrete X Y hG hjD hk hu hd Ru Rd safe⟩

/-! ## Lists of chosen triples -/

def DI (T : List (I × J × K)) : Set I := {i | ∃ p ∈ T, p.1 = i}
def DJ (T : List (I × J × K)) : Set J := {j | ∃ p ∈ T, p.2.1 = j}
def DK (T : List (I × J × K)) : Set K := {k | ∃ p ∈ T, p.2.2 = k}

theorem mem_DI {T : List (I × J × K)} {i : I} : i ∈ DI T ↔ ∃ p ∈ T, p.1 = i := Iff.rfl
theorem mem_DJ {T : List (I × J × K)} {j : J} : j ∈ DJ T ↔ ∃ p ∈ T, p.2.1 = j := Iff.rfl
theorem mem_DK {T : List (I × J × K)} {k : K} : k ∈ DK T ↔ ∃ p ∈ T, p.2.2 = k := Iff.rfl

theorem D_cons {β : Type*} (f : I × J × K → β) (p : I × J × K) (T : List (I × J × K)) :
    {b | ∃ q ∈ p :: T, f q = b} = insert (f p) {b | ∃ q ∈ T, f q = b} := by
  ext b
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases List.mem_cons.1 hq with e | hq
    · rw [e]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  · rintro (e | ⟨q, hq, rfl⟩)
    · exact ⟨p, List.mem_cons.2 (Or.inl rfl), e.symm⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

theorem DI_cons (p : I × J × K) (T : List (I × J × K)) : DI (p :: T) = insert p.1 (DI T) :=
  D_cons (fun q => q.1) p T
theorem DJ_cons (p : I × J × K) (T : List (I × J × K)) : DJ (p :: T) = insert p.2.1 (DJ T) :=
  D_cons (fun q => q.2.1) p T
theorem DK_cons (p : I × J × K) (T : List (I × J × K)) : DK (p :: T) = insert p.2.2 (DK T) :=
  D_cons (fun q => q.2.2) p T

structure Inv (T : List (I × J × K)) : Prop where
  good : Good X Y (DI T) (DJ T) (DK T)
  ent : ∀ p ∈ T, X (Finsupp.single p.1 1) p.2.1 = 1 ∧ Y (Finsupp.single p.2.1 1) p.2.2 = 1
  u1 : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q
  u2 : ∀ p ∈ T, ∀ q ∈ T, p.2.1 = q.2.1 → p = q
  u3 : ∀ p ∈ T, ∀ q ∈ T, p.2.2 = q.2.2 → p = q

theorem uniq_cons {β : Type*} {f : I × J × K → β} {T : List (I × J × K)} {p : I × J × K}
    (hu : ∀ a ∈ T, ∀ b ∈ T, f a = f b → a = b) (hnew : ∀ q ∈ T, f p ≠ f q) :
    ∀ a ∈ p :: T, ∀ b ∈ p :: T, f a = f b → a = b := by
  intro a ha b hb e
  rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
  · rw [ha, hb]
  · rw [ha] at e; exact absurd e (hnew b hb)
  · rw [hb] at e; exact absurd e.symm (hnew a ha)
  · exact hu a ha b hb e

theorem inv_cons {T : List (I × J × K)} (hT : Inv X Y T) {p : I × J × K}
    (h1 : p.1 ∉ DI T) (h2 : p.2.1 ∉ DJ T) (h3 : p.2.2 ∉ DK T)
    (hx : X (Finsupp.single p.1 1) p.2.1 = 1) (hy : Y (Finsupp.single p.2.1 1) p.2.2 = 1)
    (hg : Good X Y (insert p.1 (DI T)) (insert p.2.1 (DJ T)) (insert p.2.2 (DK T))) :
    Inv X Y (p :: T) where
  good := by
    rw [DI_cons, DJ_cons, DK_cons]
    exact hg
  ent := by
    intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · rw [e]; exact ⟨hx, hy⟩
    · exact hT.ent q hq
  u1 := uniq_cons (f := fun q => q.1) hT.u1 (fun q hq e => h1 (mem_DI.2 ⟨q, hq, e.symm⟩))
  u2 := uniq_cons (f := fun q => q.2.1) hT.u2 (fun q hq e => h2 (mem_DJ.2 ⟨q, hq, e.symm⟩))
  u3 := uniq_cons (f := fun q => q.2.2) hT.u3 (fun q hq e => h3 (mem_DK.2 ⟨q, hq, e.symm⟩))

theorem inv_nil (hYX : Function.Bijective (Y.comp X)) : Inv X Y ([] : List (I × J × K)) where
  good := by
    have e1 : DI ([] : List (I × J × K)) = ∅ := by ext; simp [DI]
    have e2 : DJ ([] : List (I × J × K)) = ∅ := by ext; simp [DJ]
    have e3 : DK ([] : List (I × J × K)) = ∅ := by ext; simp [DK]
    have v1 : (vanish (∅ : Set I) : Set (I →₀ F)) = Set.univ := by
      ext v; simp [mem_vanish]
    have v2 : (vanish (∅ : Set K) : Set (K →₀ F)) = Set.univ := by
      ext v; simp [mem_vanish]
    have hres : (res X Y (∅ : Set J) (∅ : Set K) : (I →₀ F) → (K →₀ F)) = Y.comp X := by
      funext v
      simp only [res, LinearMap.comp_apply, kill_empty]
    unfold Good
    rw [e1, e2, e3, v1, v2, hres]
    refine ⟨fun x _ => Set.mem_univ _, fun a _ b _ hab => hYX.1 hab, fun y _ => ?_⟩
    obtain ⟨x, hx⟩ := hYX.2 y
    exact ⟨x, Set.mem_univ _, hx⟩
  ent := by simp
  u1 := by simp
  u2 := by simp
  u3 := by simp

/-! ## The alternating construction -/

variable [Encodable I] [Encodable K]

open Classical in
noncomputable def addI (S : {T : List (I × J × K) // Inv X Y T}) (i : I) :
    {T : List (I × J × K) // Inv X Y T} :=
  if h : i ∈ DI S.1 then S else
    have c := cover_i X Y S.2.good h
    ⟨(i, c.choose.1, c.choose.2) :: S.1,
      inv_cons X Y S.2 h c.choose_spec.1 c.choose_spec.2.1 c.choose_spec.2.2.1
        c.choose_spec.2.2.2.1 c.choose_spec.2.2.2.2⟩

open Classical in
noncomputable def addK (S : {T : List (I × J × K) // Inv X Y T}) (k : K) :
    {T : List (I × J × K) // Inv X Y T} :=
  if h : k ∈ DK S.1 then S else
    have c := cover_k X Y S.2.good h
    ⟨(c.choose.1, c.choose.2, k) :: S.1,
      inv_cons X Y S.2 c.choose_spec.1 c.choose_spec.2.1 h
        c.choose_spec.2.2.1 c.choose_spec.2.2.2.1 c.choose_spec.2.2.2.2⟩

theorem addI_sub (S : {T : List (I × J × K) // Inv X Y T}) (i : I) :
    ∀ p ∈ S.1, p ∈ (addI X Y S i).1 := by
  intro p hp
  unfold addI
  split_ifs
  · exact hp
  · exact List.mem_cons_of_mem _ hp

theorem addK_sub (S : {T : List (I × J × K) // Inv X Y T}) (k : K) :
    ∀ p ∈ S.1, p ∈ (addK X Y S k).1 := by
  intro p hp
  unfold addK
  split_ifs
  · exact hp
  · exact List.mem_cons_of_mem _ hp

theorem addI_mem (S : {T : List (I × J × K) // Inv X Y T}) (i : I) : i ∈ DI (addI X Y S i).1 := by
  unfold addI
  split_ifs with h
  · exact h
  · exact mem_DI.2 ⟨_, List.mem_cons.2 (Or.inl rfl), rfl⟩

theorem addK_mem (S : {T : List (I × J × K) // Inv X Y T}) (k : K) : k ∈ DK (addK X Y S k).1 := by
  unfold addK
  split_ifs with h
  · exact h
  · exact mem_DK.2 ⟨_, List.mem_cons.2 (Or.inl rfl), rfl⟩

variable (hYX : Function.Bijective (Y.comp X))

noncomputable def seq : ℕ → {T : List (I × J × K) // Inv X Y T}
  | 0 => ⟨[], inv_nil X Y hYX⟩
  | n + 1 =>
    if n % 2 = 0 then (Encodable.decode (n / 2) : Option I).elim (seq n) (addI X Y (seq n))
    else (Encodable.decode (n / 2) : Option K).elim (seq n) (addK X Y (seq n))

theorem seq_succ (n : ℕ) : seq X Y hYX (n + 1) =
    if n % 2 = 0 then (Encodable.decode (n / 2) : Option I).elim (seq X Y hYX n)
      (addI X Y (seq X Y hYX n))
    else (Encodable.decode (n / 2) : Option K).elim (seq X Y hYX n) (addK X Y (seq X Y hYX n)) :=
  rfl

theorem seq_step (n : ℕ) : ∀ p ∈ (seq X Y hYX n).1, p ∈ (seq X Y hYX (n + 1)).1 := by
  intro p hp
  rw [seq_succ]
  split_ifs
  · cases (Encodable.decode (n / 2) : Option I) with
    | none => exact hp
    | some i => exact addI_sub X Y _ i p hp
  · cases (Encodable.decode (n / 2) : Option K) with
    | none => exact hp
    | some k => exact addK_sub X Y _ k p hp

theorem seq_mono {m n : ℕ} (hmn : m ≤ n) :
    ∀ p ∈ (seq X Y hYX m).1, p ∈ (seq X Y hYX n).1 := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun p hp => hp
  | succ n _ ih => exact fun p hp => seq_step X Y hYX n p (ih p hp)

theorem seq_coverI (i : I) : i ∈ DI (seq X Y hYX (2 * Encodable.encode i + 1)).1 := by
  have h0 : 2 * Encodable.encode i % 2 = 0 := by omega
  have h1 : 2 * Encodable.encode i / 2 = Encodable.encode i := by omega
  rw [seq_succ, if_pos h0, h1, Encodable.encodek]
  exact addI_mem X Y (seq X Y hYX (2 * Encodable.encode i)) i

theorem seq_coverK (k : K) : k ∈ DK (seq X Y hYX (2 * Encodable.encode k + 1 + 1)).1 := by
  have h0 : ¬ (2 * Encodable.encode k + 1) % 2 = 0 := by omega
  have h1 : (2 * Encodable.encode k + 1) / 2 = Encodable.encode k := by omega
  rw [seq_succ, if_neg h0, h1, Encodable.encodek]
  exact addK_mem X Y (seq X Y hYX (2 * Encodable.encode k + 1)) k

theorem seq_uniq {β : Type*} (f : I × J × K → β)
    (hf : ∀ n, ∀ p ∈ (seq X Y hYX n).1, ∀ q ∈ (seq X Y hYX n).1, f p = f q → p = q)
    ⦃p q : I × J × K⦄ (hp : ∃ n, p ∈ (seq X Y hYX n).1) (hq : ∃ n, q ∈ (seq X Y hYX n).1)
    (e : f p = f q) : p = q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact hf (max a b) p (seq_mono X Y hYX (le_max_left a b) p ha) q
    (seq_mono X Y hYX (le_max_right a b) q hb) e

end Concrete

/-- **Countable two-sided matching.** For countable `I, J, K` and `ZMod 2`-linear maps
`X : (I →₀ ZMod 2) → (J →₀ ZMod 2)`, `Y : (J →₀ ZMod 2) → (K →₀ ZMod 2)` with `Y ∘ X`
bijective, there are an injection `f : I → J` and a bijection `g : I ≃ K` such that
`X_{f i, i} = 1` and `Y_{g i, f i} = 1` for every `i`. No row-finiteness is assumed. -/
theorem countable_two_sided_matching {I J K : Type*} [Countable I] [Countable J] [Countable K]
    (X : (I →₀ ZMod 2) →ₗ[ZMod 2] (J →₀ ZMod 2)) (Y : (J →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2))
    (hYX : Function.Bijective (Y.comp X)) :
    ∃ f : I → J, Function.Injective f ∧ ∃ g : I ≃ K,
      ∀ i, (X (Finsupp.single i 1)) (f i) = 1 ∧ (Y (Finsupp.single (f i) 1)) (g i) = 1 := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  letI : Encodable K := Encodable.ofCountable K
  have exI : ∀ i, ∃ p : I × J × K, (∃ n, p ∈ (seq X Y hYX n).1) ∧ p.1 = i := fun i => by
    obtain ⟨p, hp, e⟩ := mem_DI.1 (seq_coverI X Y hYX i)
    exact ⟨p, ⟨_, hp⟩, e⟩
  have exK : ∀ k, ∃ p : I × J × K, (∃ n, p ∈ (seq X Y hYX n).1) ∧ p.2.2 = k := fun k => by
    obtain ⟨p, hp, e⟩ := mem_DK.1 (seq_coverK X Y hYX k)
    exact ⟨p, ⟨_, hp⟩, e⟩
  choose t ht hte using exI
  have U1 := seq_uniq X Y hYX (fun p => p.1) (fun n => (seq X Y hYX n).2.u1)
  have U2 := seq_uniq X Y hYX (fun p => p.2.1) (fun n => (seq X Y hYX n).2.u2)
  have U3 := seq_uniq X Y hYX (fun p => p.2.2) (fun n => (seq X Y hYX n).2.u3)
  have inj : Function.Injective (fun i => (t i).2.2) := by
    intro i i' e
    have := U3 (ht i) (ht i') e
    calc i = (t i).1 := (hte i).symm
      _ = (t i').1 := by rw [this]
      _ = i' := hte i'
  have surj : Function.Surjective (fun i => (t i).2.2) := by
    intro k
    obtain ⟨p, hp, e⟩ := exK k
    refine ⟨p.1, ?_⟩
    have := U1 (ht p.1) hp (hte p.1)
    show (t p.1).2.2 = k
    rw [this, e]
  refine ⟨fun i => (t i).2.1, ?_, Equiv.ofBijective _ ⟨inj, surj⟩, fun i => ?_⟩
  · intro i i' e
    have := U2 (ht i) (ht i') e
    calc i = (t i).1 := (hte i).symm
      _ = (t i').1 := by rw [this]
      _ = i' := hte i'
  · obtain ⟨n, hn⟩ := ht i
    have := (seq X Y hYX n).2.ent (t i) hn
    rw [hte i] at this
    exact this

#print axioms countable_two_sided_matching

end CollatzConjecture.CountableTwoSidedMatching
