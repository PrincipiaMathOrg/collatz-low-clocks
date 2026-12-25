import Collatz.Reduction
import Collatz.Ledger.MixedResiduesMore

/-!
# Two substitutions on a finite-dimensional translate space

The variables are positive-characteristic or characteristic-zero field elements.
All sequence indices are natural numbers, and all the identities are one-sided.
-/
noncomputable section
namespace CollatzConjecture.ATG.Hankel
open Module

variable {K : Type*} [Field K]

/-- Restriction to an arithmetic progression. -/
def pick (a b : ℕ) : Module.End K (ℕ → K) where
  toFun f n := f (a*n+b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pick_apply (a b : ℕ) (f : ℕ → K) (n : ℕ) :
    pick a b f n = f (a*n+b) := rfl

/-- Span of shifts by multiples of a fixed stride. -/
def shifts (f : ℕ → K) (s : ℕ := 1) : Submodule K (ℕ → K) :=
  Submodule.span K (Set.range (fun j => pick 1 (s*j) f))

theorem in_shifts (f : ℕ → K) (s j : ℕ) : pick 1 (s*j) f ∈ shifts f s :=
  Submodule.subset_span ⟨j, rfl⟩

theorem in_all (f : ℕ → K) (j : ℕ) : pick 1 j f ∈ shifts f 1 := by
  simpa only [one_mul] using in_shifts f 1 j

theorem self_mem (f : ℕ → K) : f ∈ shifts f 1 := by
  have : pick 1 0 f = f := by ext; simp
  simpa only [this] using in_all f 0

/-- If a subspace of W maps onto a superset of W, all three spaces
have equal dimension, and both inclusions are equalities. -/
theorem full_image {W P : Submodule K (ℕ → K)} [FiniteDimensional K W]
    {L : Module.End K (ℕ → K)} (hP : P ≤ W) (hL : W ≤ P.map L) :
    P = W ∧ P.map L = W := by
  let _ : FiniteDimensional K P := FiniteDimensional.of_injective
    (Submodule.inclusion hP) (Submodule.inclusion_injective hP)
  have hd := Submodule.finrank_map_le L P
  exact ⟨Submodule.eq_of_le_of_finrank_le hP ((Submodule.finrank_mono hL).trans hd),
    (Submodule.eq_of_le_of_finrank_le hL (hd.trans (Submodule.finrank_mono hP))).symm⟩

theorem cancel_map {W : Submodule K (ℕ → K)} [FiniteDimensional K W]
    {L : Module.End K (ℕ → K)} (hL : W.map L = W)
    {x y : ℕ → K} (hx : x ∈ W) (hy : y ∈ W) (hxy : L x = L y) : x = y := by
  have hm : ∀ x ∈ W, L x ∈ W := fun x h =>
    hL ▸ (show L x ∈ W.map L from ⟨x, h, rfl⟩)
  let R : Module.End K W := L.restrict hm
  have hs : Function.Surjective R := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, rfl⟩ : z ∈ W.map L := hL.symm ▸ hz
    exact ⟨⟨a, ha⟩, rfl⟩
  have hi : Function.Injective R := LinearMap.injective_iff_surjective.mpr hs
  exact congrArg Subtype.val (hi (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Subtype.ext hxy))

theorem map_into {W : Submodule K (ℕ → K)} {L : Module.End K (ℕ → K)}
    (hL : W.map L = W) {x : ℕ → K} (hx : x ∈ W) : L x ∈ W := by
  rw [← hL]
  exact ⟨x, hx, rfl⟩

/-- Rigidity from two identities. No periodicity assumption, no restriction
on characteristic, and no divisibility assumption on the coefficients. -/
theorem substitutions (f : ℕ → K) [FiniteDimensional K (shifts f 1)]
    (hf : ∀ t, f (4*t+2) = f t) (hg : ∀ t, f (3*t) = f (4*t)) :
    ∀ t, f t = f 0 := by
  let W := shifts f 1
  let U : Module.End K (ℕ → K) := pick 4 0
  let V : Module.End K (ℕ → K) := pick 3 0
  have hU : W.map U = W := by
    apply (full_image le_rfl _).2
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨pick 1 (4*j+2) f, in_all f _, ?_⟩
    ext n
    simpa [U, mul_add, add_assoc] using hf (n+j)
  have h4 : shifts f 4 = W := by
    have hh : shifts f 4 ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact in_all f _
    apply (full_image (L := U.comp (pick 1 2)) hh _).1
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨pick 1 (4*j) f, in_shifts f 4 j, ?_⟩
    ext n
    simpa [U, mul_add, add_assoc, add_comm, add_left_comm] using hf (n+j)
  have hV : W.map V = W := by
    apply (full_image le_rfl _).2
    calc
      W = (shifts f 4).map U := by rw [h4,hU]
      _ ≤ W.map V := by
        rw [shifts, Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
        refine ⟨pick 1 (3*j) f, in_all f _, ?_⟩
        ext n
        simpa [U,V,mul_add] using hg (n+j)
  have h2 : U (pick 1 2 f) = f := by ext n; simpa [U] using hf n
  have hv2 : V (pick 1 2 f) = f := by
    apply cancel_map hU (map_into hV (in_all _ _)) (self_mem _)
    calc
      U (V (pick 1 2 f)) = V (U (pick 1 2 f)) := by
        ext n
        simp [U,V]
        ring_nf
      _ = U f := by rw [h2]; ext n; simpa [U,V] using hg n
  have hk : ∀ n, f (3*n+2) = f n := by
    intro n
    simpa [V] using congrFun hv2 n
  have h8 : pick 1 8 f = pick 1 10 f := by
    apply cancel_map hU (in_all _ _) (in_all _ _)
    apply cancel_map hV (map_into hU (in_all _ _)) (map_into hU (in_all _ _))
    ext n
    simp [U,V]
    rw [show 4*(3*n)+8 = 3*(4*n+2)+2 by ring,
        show 4*(3*n)+10 = 4*(3*n+2)+2 by ring, hk, hf n, hf, hk]
  have he : ∀ n, f (2*n+10) = f 10 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrFun h8 (2*n+2)
      simp at h
      rw [show 2*(n+1)+10 = 2*n+2+10 by omega, ← h,
        show 2*n+2+8 = 2*n+10 by omega, ih]
  have ha : ∀ n, f n = f 10 := by
    intro n
    rw [← hf n, ← hf (4*n+2), show 4*(4*n+2)+2 = 2*(8*n)+10 by omega]
    exact he _
  exact fun t => (ha t).trans (ha 0).symm


end CollatzConjecture.ATG.Hankel
end

/-!
# From a short dependence to a reversible sequence

A linear combination of columns may have zero initial coefficients. We extend
forwards first, then remove the transient by passing to the stable image. This
also handles an order-zero recurrence, including a single nonzero coefficient.
-/

noncomputable section
namespace CollatzConjecture.ATG.Hankel
open Module Finset
variable {K : Type*} [Field K]

theorem image_comp (W : Submodule K (ℕ → K)) (A B : Module.End K (ℕ → K)) :
    (W.map A).map B = W.map (B.comp A) := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A x,⟨x,hx,rfl⟩,rfl⟩

def Reversible (W : Submodule K (ℕ → K)) : Prop := W.map (pick 1 1) = W

theorem Reversible.shift {W : Submodule K (ℕ → K)} (hw : Reversible W) (s : ℕ) :
    W.map (pick 1 s) = W := by
  induction s with
  | zero =>
    rw [show (pick 1 0 : Module.End K (ℕ → K)) = LinearMap.id by ext; simp]
    exact Submodule.map_id W
  | succ s ih =>
    rw [show (pick 1 (s+1) : Module.End K (ℕ → K)) = (pick 1 1).comp (pick 1 s) by
      ext; simp; congr 1; omega, ← image_comp, ih]
    exact hw

theorem Reversible.progression {W : Submodule K (ℕ → K)} (hw : Reversible W)
    (p a : ℕ) : Reversible (W.map (pick p a)) := by
  rw [Reversible, image_comp,
    show (pick 1 1).comp (pick p a) = (pick p a).comp (pick 1 p : Module.End K (ℕ → K)) by
      ext; simp; congr 1; ring,
    ← image_comp, hw.shift]

theorem Reversible.sup {W U : Submodule K (ℕ → K)}
    (hw : Reversible W) (hu : Reversible U) : Reversible (W ⊔ U) := by
  unfold Reversible at *
  rw [Submodule.map_sup, hw, hu]

theorem Reversible.shift_span_finite {W : Submodule K (ℕ → K)} [FiniteDimensional K W]
    (hw : Reversible W) {g : ℕ → K} (hg : g ∈ W) :
    FiniteDimensional K (shifts g 1) := by
  have hle : shifts g 1 ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact map_into (hw.shift _) hg
  exact FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

/-- A shift-invariant space becomes reversible after at most its dimension
many one-place shifts. -/
theorem stabilize (d : ℕ) (W : Submodule K (ℕ → K)) [FiniteDimensional K W]
    (hd : finrank K W ≤ d) (h : W.map (pick 1 1) ≤ W) :
    ∃ V : Submodule K (ℕ → K), V ≤ W ∧ Reversible V ∧ W.map (pick 1 d) ≤ V := by
  induction d generalizing W with
  | zero =>
    refine ⟨W, le_rfl, Submodule.eq_of_le_of_finrank_le h (hd.trans (Nat.zero_le _)), ?_⟩
    rw [show (pick 1 0 : Module.End K (ℕ → K)) = LinearMap.id by ext; simp,
      Submodule.map_id]
  | succ d ih =>
    by_cases e : W.map (pick 1 1) = W
    · exact ⟨W, le_rfl, e, ((show Reversible W from e).shift _).le⟩
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h e)
    obtain ⟨V, hv, hrev, hds⟩ := ih (W.map (pick 1 1)) (by omega) (Submodule.map_mono h)
    refine ⟨V, hv.trans h, hrev, ?_⟩
    rw [image_comp,
      show (pick 1 d).comp (pick 1 1) = (pick 1 (d+1) : Module.End K (ℕ → K)) by
        ext; simp; congr 1] at hds
    exact hds

/-- Last nonzero index in a nonzero finite coefficient family. -/
theorem last_support {d : ℕ} (c : Fin d → K) (h : ∃ j, c j ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, c i ≠ 0 → i.val ≤ j.val := by
  classical
  have hn : (univ.filter fun j => c j ≠ 0).Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hj'⟩ := exists_max_image _ Fin.val hn
  exact ⟨j,(mem_filter.mp hj).2, fun i hi => hj' i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

/-- An initial zero interval of length at least the dimension suffices.
At the first putative nonzero coordinate the shifted vectors are triangular. -/
theorem initial_zero {W : Submodule K (ℕ → K)} [FiniteDimensional K W]
    (hw : Reversible W) {g : ℕ → K} (hg : g ∈ W)
    {D : ℕ} (hd : finrank K W ≤ D) (hz : ∀ t < D, g t = 0) : g = 0 := by
  classical
  by_contra hbad
  have hn : ∃ t, g t ≠ 0 := by
    by_contra! e
    exact hbad (funext e)
  let k := Nat.find hn
  have hk : g k ≠ 0 := Nat.find_spec hn
  have hdk : D ≤ k := le_of_not_gt fun h => hk (hz k h)
  let v : Fin (D+1) → W := fun i => ⟨pick 1 i.val g, map_into (hw.shift i.val) hg⟩
  have hdep : ¬ LinearIndependent K v := by
    intro e
    have hcard := e.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨c, hc, hc'⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨j, hj, hj'⟩ := last_support c hc'
  have hsum := congrArg W.subtype hc
  rw [map_sum,map_zero] at hsum
  have he := congrFun hsum (k-j.val)
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.subtype_apply,
    v, pick_apply, one_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single j] at he
  · rw [Nat.sub_add_cancel (by omega : j.val ≤ k)] at he
    exact mul_ne_zero hj hk he
  · intro i _ hij
    by_cases hci : c i = 0
    · rw [hci,zero_mul]
    have hle := hj' i hci
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hz' : g (k-j.val+i.val) = 0 :=
      not_ne_iff.mp (Nat.find_min hn (show k-j.val+i.val < k by omega))
    rw [hz',mul_zero]
  · simp

theorem block_zero {W : Submodule K (ℕ → K)} [FiniteDimensional K W]
    (hw : Reversible W) {g : ℕ → K} (hg : g ∈ W)
    {D : ℕ} (hd : finrank K W ≤ D) (s : ℕ) (hz : ∀ t < D, g (t+s) = 0) :
    g = 0 := by
  apply cancel_map (hw.shift s) hg W.zero_mem
  rw [map_zero]
  apply initial_zero hw (map_into (hw.shift s) hg) hd
  intro t ht
  simpa using hz t ht

/-- Finite propagation of an affine equality in a reversible space. -/
theorem propagate {W : Submodule K (ℕ → K)} [FiniteDimensional K W]
    (hw : Reversible W) {g : ℕ → K} (hg : g ∈ W) {d : ℕ} (hd : finrank K W ≤ d)
    (p a q b s : ℕ)
    (h : ∀ t < 2*d, g (p*(t+s)+a) = g (q*(t+s)+b)) :
    ∀ t, g (p*t+a) = g (q*t+b) := by
  let A := pick p a (K := K)
  let B := pick q b (K := K)
  have hw' := (hw.progression p a).sup (hw.progression q b)
  have hm : A g - B g ∈ W.map A ⊔ W.map B := by
    apply Submodule.sub_mem
    · exact (le_sup_left : W.map A ≤ W.map A ⊔ W.map B) ⟨g,hg,rfl⟩
    · exact (le_sup_right : W.map B ≤ W.map A ⊔ W.map B) ⟨g,hg,rfl⟩
  have hd' : finrank K ↥(W.map A ⊔ W.map B) ≤ 2*d := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (W.map A) (W.map B)
    have ha := Submodule.finrank_map_le A W
    have hb := Submodule.finrank_map_le B W
    omega
  have he : A g - B g = 0 := block_zero hw' hm hd' s fun t ht =>
    sub_eq_zero.mpr (h t ht)
  exact fun t => congrFun (sub_eq_zero.mp he) t

end CollatzConjecture.ATG.Hankel
end

/-!
# A reversible extension of a locally dependent Hankel block
-/
noncomputable section
namespace CollatzConjecture.ATG.Hankel
open Module Finset
variable {K : Type*} [Field K]

/-- The column indexed by j has the X entries indexed from X to 2X-1. -/
def column (f : ℕ → K) (X N : ℕ) (j : Fin N) (i : Fin X) : K := f (X+i.val+j.val)

theorem dependence {f : ℕ → K} {X N : ℕ}
    (h : ¬ LinearIndependent K (column f X N)) :
    ∃ E : LinearRecurrence K, E.order < N ∧
      ∀ n < X, f (X+n+E.order) = ∑ j, E.coeffs j * f (X+n+j.val) := by
  classical
  obtain ⟨c, hc, he⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨u, hu, hut⟩ := last_support c he
  let a : ℕ → K := fun j => if hj : j < N then c ⟨j, hj⟩ else 0
  let E : LinearRecurrence K := ⟨u.val,fun j => -(c u)⁻¹ * a j.val⟩
  refine ⟨E, u.isLt, ?_⟩
  intro n hn
  have hc' := congrFun hc (⟨n, hn⟩ : Fin X)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column, Pi.zero_apply] at hc'
  let b := fun j => a j * f (X+n+j)
  have hrange : ∑ j ∈ range N, b j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [b, a, Fin.isLt, dite_true, Fin.eta] using hc'
  have hsmall : ∑ j ∈ range (u.val+1), b j = ∑ j ∈ range N, b j := by
    apply sum_subset (range_mono u.isLt)
    intro j hj hj'
    have hjN := mem_range.mp hj
    have hjl := mt mem_range.mpr hj'
    have hzero : c ⟨j,hjN⟩ = 0 := by
      by_contra bad
      have := hut ⟨j,hjN⟩ bad
      simp at this
      omega
    simp [b,a,hjN,hzero]
  rw [← hsmall, sum_range_succ] at hrange
  have hu' : b u.val = c u * f (X+n+u.val) := by simp [b,a]
  rw [hu'] at hrange
  change f (X+n+u.val) = ∑ j : Fin u.val, (-(c u)⁻¹ * a j.val) * f (X+n+j.val)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change f (X+n+u.val) = -(c u)⁻¹ * ∑ j : Fin u.val, b j.val
  rw [Fin.sum_univ_eq_sum_range, eq_neg_of_add_eq_zero_left hrange,
    neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem extend_forward (f : ℕ → K) (X : ℕ) (E : LinearRecurrence K)
    (h : ∀ n < X, f (X+n+E.order) = ∑ j, E.coeffs j * f (X+n+j.val)) :
    ∃ g ∈ E.solSpace, ∀ n < X, g n = f (X+n) := by
  let init : Fin E.order → K := fun j => f (X+j.val)
  let g := E.mkSol init
  have hg : E.IsSolution g := E.is_sol_mkSol _
  refine ⟨g, hg, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases he : n < E.order
    · exact E.mkSol_eq_init init ⟨n, he⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + E.order := ⟨n - E.order, by omega⟩
    rw [hg m, ← add_assoc, h m (by omega)]
    apply sum_congr rfl
    intro i _
    rw [add_assoc, ih (m+i.val) (by omega) (by omega)]

theorem sol_shift (E : LinearRecurrence K) : E.solSpace.map (pick 1 1) ≤ E.solSpace := by
  rintro _ ⟨g,hg,rfl⟩
  change E.IsSolution g at hg
  intro n
  calc
    pick 1 1 g (n+E.order) = g (n+1+E.order) := by simp; congr 1; omega
    _ = _ := hg (n+1)
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp [add_assoc,add_comm,add_left_comm]

/-- Any dependence gives a reversible extension agreeing on the full interior
including X+N-1. Its dimension is strictly smaller than the width. -/
theorem extension {f : ℕ → K} {X N : ℕ} (h : ¬ LinearIndependent K (column f X N)) :
    ∃ W : Submodule K (ℕ → K), FiniteDimensional K W ∧ Reversible W ∧
      finrank K W < N ∧ ∃ g ∈ W, ∀ n, X+N ≤ n+1 → n < 2*X → g n = f n := by
  obtain ⟨E, hN, he⟩ := dependence h
  obtain ⟨g, hg, hf⟩ := extend_forward f X E he
  let _ : FiniteDimensional K E.solSpace :=
    FiniteDimensional.of_injective E.toInit.toLinearMap E.toInit.injective
  have hr : finrank K E.solSpace = E.order := by
    rw [E.toInit.finrank_eq, finrank_pi, Fintype.card_fin]
  obtain ⟨W, hw, hrev, hle⟩ := stabilize E.order E.solSpace hr.le (sol_shift E)
  have hm : pick 1 E.order g ∈ W := hle ⟨g, hg, rfl⟩
  have hm' : pick 1 E.order g ∈ W.map (pick 1 (X+E.order)) := by
    rw [hrev.shift]
    exact hm
  obtain ⟨k,hk,heq⟩ := hm'
  refine ⟨W, FiniteDimensional.of_injective (Submodule.inclusion hw)
      (Submodule.inclusion_injective hw), hrev,
      lt_of_le_of_lt (Submodule.finrank_mono hw) (hr.trans_lt hN), k, hk, ?_⟩
  intro n hn hn'
  have e := congrFun heq (n-(X+E.order))
  simp only [pick_apply,one_mul] at e
  rw [Nat.sub_add_cancel (by omega : X + E.order ≤ n), hf _ (by omega)] at e
  simpa only [show X+(n-(X+E.order)+E.order) = n by omega] using e

end CollatzConjecture.ATG.Hankel
end

/-!
# Local rigidity of the Hankel matrix of Collatz labels
-/
noncomputable section
namespace CollatzConjecture.ATG.Hankel
open Module
variable {K : Type*}

def Inside (X n : ℕ) : Prop := X + X/32 ≤ n+1 ∧ n < 2*X

/-- The edge condition is local. It has no implications for an edge crossing
the upper boundary. -/
def Internal (f : ℕ → K) (L : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ L → shortcutStep n ≤ L → f n = f (shortcutStep n)

theorem step_even (t : ℕ) : shortcutStep (2*t) = t := by
  simp [shortcutStep]

theorem step_odd (t : ℕ) : shortcutStep (2*t+1) = 3*t+2 := by
  rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

theorem Internal.even {f : ℕ → K} {L : ℕ} (h : Internal f L)
    (t : ℕ) (ht : 0 < t) (hl : 2*t ≤ L) : f (2*t) = f t := by
  simpa only [step_even] using h (2*t) (by omega) hl (by rw [step_even]; omega)

theorem Internal.odd {f : ℕ → K} {L : ℕ} (h : Internal f L)
    (t : ℕ) (hl : 3*t+2 ≤ L) : f (2*t+1) = f (3*t+2) := by
  simpa only [step_odd] using h (2*t+1) (by omega) (by omega) (by rwa [step_odd])

theorem Internal.raise_one {f : ℕ → K} {L : ℕ} (h : Internal f L)
    (t : ℕ) (hl : 6*t+2 ≤ L) : f (4*t+1) = f (6*t+2) := by
  simpa only [← mul_assoc, show 2*2 = 4 by rfl, show 3*2 = 6 by rfl] using
    h.odd (2*t) (by omega)

theorem Internal.down_one {f : ℕ → K} {L : ℕ} (h : Internal f L)
    (t : ℕ) (hl : 6*t+2 ≤ L) : f (3*t+1) = f (4*t+1) := by
  rw [h.raise_one t hl, show 6*t+2=2*(3*t+1) by omega, h.even _ (by omega) (by omega)]

theorem Internal.down_two {f : ℕ → K} {L : ℕ} (h : Internal f L)
    (t : ℕ) (hl : 4*t+2 ≤ L) : f (3*t+2) = f (4*t+2) := by
  rw [show 4*t+2=2*(2*t+1) by omega, h.even _ (by omega) (by omega), h.odd t (by omega)]

theorem Internal.raise_two {f : ℕ → K} {L : ℕ} (h : Internal f L)
    (t : ℕ) (hl : 6*t+4 ≤ L) : f (4*t+2) = f (6*t+4) := by
  rw [← h.down_two t (by omega), show 6*t+4=2*(3*t+2) by omega,
      h.even _ (by omega) (by omega)]

variable [Field K]

/-- Five pairs of affine identities on the interior force a constant label
on its integers coprime to three, provided there is any column dependence. -/
theorem constant_on_units {f : ℕ → K} {X L : ℕ} (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (h : Internal f L) (hdep : ¬ LinearIndependent K (column f X (X/32))) :
    ∃ c, ∀ n, Inside X n → n % 3 ≠ 0 → f n = c := by
  obtain ⟨W, hfin, hw, hd, g, hg, he⟩ := extension hdep
  let _ : FiniteDimensional K W := hfin
  have hdim : finrank K W ≤ X/32-1 := by omega
  have h1 : ∀ t, g (2*t+1) = g (3*t+2) := by
    apply propagate hw hg hdim 2 1 3 2 ((X+X/32+1)/2)
    intro t ht
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
    exact h.odd _ (by omega)
  have h2 : ∀ t, g (3*t+1) = g (4*t+1) := by
    apply propagate hw hg hdim 3 1 4 1 ((X+X/32+2)/3)
    intro t ht
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
    exact h.down_one _ (by omega)
  have h3 : ∀ t, g (4*t+1) = g (6*t+2) := by
    apply propagate hw hg hdim 4 1 6 2 ((X+X/32+3)/4)
    intro t ht
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
    exact h.raise_one _ (by omega)
  have h4 : ∀ t, g (3*t+2) = g (4*t+2) := by
    apply propagate hw hg hdim 3 2 4 2 ((X+X/32+2)/3)
    intro t ht
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
    exact h.down_two _ (by omega)
  have h5 : ∀ t, g (4*t+2) = g (6*t+4) := by
    apply propagate hw hg hdim 4 2 6 4 ((X+X/32+3)/4)
    intro t ht
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
    exact h.raise_two _ (by omega)
  let B := pick 3 2 g
  have hB : B ∈ W.map (pick 3 2) := ⟨g,hg,rfl⟩
  let _ : FiniteDimensional K (shifts B 1) := (hw.progression 3 2).shift_span_finite hB
  have ha : ∀ t, g (3*t+1) = B (2*t) := by
    intro t
    rw [h2 t, h3 t, show 6*t+2 = 3*(2*t)+2 by omega]
    rfl
  have hb : ∀ t, B t = g (3*(2*t+1)+1) := by
    intro t
    change g (3*t+2) = _
    rw [h4 t, h5 t, show 6*t+4 = 3*(2*t+1)+1 by omega]
  have hf : ∀ t, B (4*t+2) = B t := by
    intro t
    conv => rhs; rw [hb t, ha]
    rw [show 4*t+2 = 2*(2*t+1) by omega]
  have hg' : ∀ t, B (3*t) = B (4*t) := by
    intro t
    change g (3*(3*t)+2) = B (4*t)
    rw [← h1, show 2*(3*t)+1 = 3*(2*t)+1 by omega, ha,
        show 2*(2*t) = 4*t by omega]
  have hc := substitutions B hf hg'
  refine ⟨B 0, ?_⟩
  rintro n ⟨hn, hn'⟩ h3n
  rw [← he n hn hn']
  rcases (show n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega) with e | e
  · rw [e, ha]
    exact hc _
  · rw [e]
    exact hc _

/-- Local full rank over an arbitrary field. -/
theorem local_hankel {f : ℕ → K} {X L : ℕ} (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (h : Internal f L) {m n : ℕ} (hm : Inside X m) (hm' : m % 3 ≠ 0)
    (hn : Inside X n) (hn' : n % 3 ≠ 0) (hne : f m ≠ f n) :
    LinearIndependent K (column f X (X/32)) := by
  by_contra hdep
  obtain ⟨_,hc⟩ := constant_on_units hx hl h hdep
  exact hne ((hc m hm hm').trans (hc n hn hn').symm)


end CollatzConjecture.ATG.Hankel
end

/-!
# Transport to every large octave

A dependence forces equality of all labels already below X/64, even
if the labels are only invariant in a box.
-/
noncomputable section
namespace CollatzConjecture.ATG.Hankel

variable {K : Type*} {f : ℕ → K} {X L : ℕ}

theorem Internal.to_unit (h : Internal f L) (z : ℕ) (hz : 0 < z) (hb : 2*z ≤ L) :
    ∃ u, 0 < u ∧ u ≤ 2*z ∧ u % 3 ≠ 0 ∧ f u = f z := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    rcases (show z = 2*(z/2) ∨ z = 2*(z/2)+1 by omega) with e | e
    · obtain ⟨u,hu,hu',hu3,hf⟩ := ih (z/2) (by omega) (by omega) (by omega)
      refine ⟨u,hu,by omega,hu3,hf.trans ?_⟩
      exact ((congrArg f e).trans (h.even _ (by omega) (by omega))).symm
    · exact ⟨3*(z/2)+2,by omega,by omega,by omega,
        ((congrArg f e).trans (h.odd _ (by omega))).symm⟩

/-- Two representatives of a colour whose ratio lies in [7/6,4/3].
Choosing r in {4,8,16,32} makes 2ru congruent to 4 or 7 modulo 9. -/
theorem Internal.pair (h : Internal f L) (u : ℕ) (hu : 0 < u)
    (hu3 : u % 3 ≠ 0) (hb : 64*u ≤ L) :
    ∃ x y, 0 < x ∧ x ≤ 32*u ∧ x%3 ≠ 0 ∧ y%3 ≠ 0 ∧
      7*x ≤ 6*y ∧ 3*y ≤ 4*x ∧ f x = f u ∧ f y = f u := by
  have h2 : f (2*u) = f u := h.even _ hu (by omega)
  have h4 : f (4*u) = f u := by
    rw [show 4*u = 2*(2*u) by omega, h.even _ (by omega) (by omega), h2]
  have h8 : f (8*u) = f u := by
    rw [show 8*u = 2*(4*u) by omega, h.even _ (by omega) (by omega), h4]
  have h16 : f (16*u) = f u := by
    rw [show 16*u = 2*(8*u) by omega, h.even _ (by omega) (by omega), h8]
  have h32 : f (32*u) = f u := by
    rw [show 32*u = 2*(16*u) by omega, h.even _ (by omega) (by omega), h16]
  have hv : ∃ v, 4*u ≤ v ∧ v ≤ 32*u ∧ (2*v%9 = 4 ∨ 2*v%9 = 7) ∧ f v = f u := by
    have ho : (2*(4*u)%9 = 4 ∨ 2*(4*u)%9 = 7) ∨
        (2*(8*u)%9 = 4 ∨ 2*(8*u)%9 = 7) ∨
        (2*(16*u)%9 = 4 ∨ 2*(16*u)%9 = 7) ∨
        (2*(32*u)%9 = 4 ∨ 2*(32*u)%9 = 7) := by
      have hm : u%9 < 9 := Nat.mod_lt _ (by decide)
      interval_cases hcase : u%9 <;> omega
    rcases ho with ho|ho|ho|ho
    · exact ⟨4*u,by omega,by omega,ho,h4⟩
    · exact ⟨8*u,by omega,by omega,ho,h8⟩
    · exact ⟨16*u,by omega,by omega,ho,h16⟩
    · exact ⟨32*u,by omega,by omega,ho,h32⟩
  obtain ⟨v,hv0,hv1,hv3,hf⟩ := hv
  let w := (2*v-1)/3
  have he : w = 2*(w/2)+1 ∧ 3*(w/2)+2 = v := by dsimp [w]; omega
  refine ⟨v,2*w,by omega,hv1,by omega,?_,?_,?_,hf,?_⟩
  · dsimp [w]; omega
  · dsimp [w]; omega
  · dsimp [w]; omega
  rw [h.even w (by omega) (by omega)]
  exact (congrArg f he.1).trans ((h.odd _ (by omega)).trans ((congrArg f he.2).trans hf))

/-- Double the pair together until one member reaches the interior. -/
theorem Internal.lift_pair (h : Internal f L) (hl : 3*X ≤ L) (c : K)
    (x y : ℕ) (hx : 0 < x) (hb : x < 2*X) (hx3 : x%3 ≠ 0) (hy3 : y%3 ≠ 0)
    (hs : 7*x ≤ 6*y) (ht : 3*y ≤ 4*x) (hfx : f x = c) (hfy : f y = c) :
    ∃ n, Inside X n ∧ n%3 ≠ 0 ∧ f n = c := by
  by_cases e : X ≤ x
  · by_cases hx' : X+X/32 ≤ x+1
    · exact ⟨x, ⟨hx',hb⟩, hx3, hfx⟩
    exact ⟨y, ⟨by omega,by omega⟩, hy3, hfy⟩
  exact Internal.lift_pair h hl c (2*x) (2*y) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ((h.even x hx (by omega)).trans hfx)
    ((h.even y (by omega) (by omega)).trans hfy)
termination_by X-x
decreasing_by omega

theorem Internal.represent (h : Internal f L) (hl : 3*X ≤ L)
    (z : ℕ) (hz : 0 < z) (hb : 64*z ≤ X) :
    ∃ n, Inside X n ∧ n%3 ≠ 0 ∧ f n = f z := by
  obtain ⟨u,hu,hb',hu3,hf⟩ := h.to_unit z hz (by omega)
  obtain ⟨x,y,hx,hx',hx3,hy3,hs,ht,hfx,hfy⟩ := h.pair u hu hu3 (by omega)
  exact h.lift_pair hl _ x y hx (by omega) hx3 hy3 hs ht (hfx.trans hf) (hfy.trans hf)

variable [Field K]

theorem full_rank {m n : ℕ} (h : Internal f L) (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (hm : 0 < m) (hm' : 64*m ≤ X) (hn : 0 < n) (hn' : 64*n ≤ X) (hne : f m ≠ f n) :
    LinearIndependent K (column f X (X/32)) := by
  obtain ⟨u,hu,hu3,hfu⟩ := h.represent hl m hm hm'
  obtain ⟨v,hv,hv3,hfv⟩ := h.represent hl n hn hn'
  apply local_hankel hx hl h hu hu3 hv hv3
  rwa [hfu,hfv]

theorem prefix_constant (h : Internal f L) (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (hd : ¬ LinearIndependent K (column f X (X/32))) (n : ℕ) (hn : 0 < n)
    (hn' : 64*n ≤ X) : f n = f 1 := by
  by_contra e
  exact hd (full_rank h hx hl hn hn' (by decide) (by omega) e)

end CollatzConjecture.ATG.Hankel
end

/-!
# Finite labels and the two official steps

A box test at height L uses only L+1 states, including the starting state.
-/

namespace CollatzConjecture.ATG.Hankel
open Function

theorem shortcut_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < shortcutStep^[i] n := by
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
  rw [← hj]
  exact iterate_collatzStep_pos hn j

/-- A prefix of length L+1 in a set of at most L positive values contains
a repeat. Any first failure of P after that prefix occurs earlier as well. -/
theorem in_box_iff (P : ℕ → Prop) {L n : ℕ} (hn : 0 < n)
    (hp : ∀ y, P y → y ≤ L) :
    (∀ i : Fin (L+1), P (shortcutStep^[i.val] n)) ↔
      ∀ i, P (shortcutStep^[i] n) := by
  classical
  refine ⟨fun h => ?_, fun h i => h _⟩
  by_contra! bad
  let k := Nat.find bad
  have hk : ¬ P (shortcutStep^[k] n) := Nat.find_spec bad
  have hlo : L < k := by
    by_contra! e
    exact hk (h ⟨k,by omega⟩)
  let v : Fin (L+1) → Fin L := fun i =>
    ⟨shortcutStep^[i.val] n - 1, by
      have ht := hp _ (h i)
      have ht' := shortcut_pos hn i.val
      omega⟩
  have hni : ¬ Injective v := by
    intro e
    have hcard := Fintype.card_le_of_injective v e
    simp at hcard
  unfold Injective at hni
  push Not at hni
  obtain ⟨a,b,he,hne⟩ := hni
  have he' := congrArg Fin.val he
  simp only [v] at he'
  have ha := shortcut_pos hn a.val
  have hb := shortcut_pos hn b.val
  have hs : shortcutStep^[a.val] n = shortcutStep^[b.val] n := by omega
  have step : ∀ i j, i < j → j ≤ L →
      shortcutStep^[i] n = shortcutStep^[j] n → False := by
    intro i j hij hj hh
    have heq : shortcutStep^[k-j+i] n = shortcutStep^[k] n := by
      rw [iterate_add_apply, hh, ← iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ k)]
    exact Nat.find_min bad (show k-j+i < k by omega) (heq.symm ▸ hk)
  rcases lt_or_gt_of_ne hne with e|e
  · exact step a.val b.val e (by omega) hs
  · exact step b.val a.val e (by omega) hs.symm

/-- Stay forever in the cap, decided by a finite universal test. -/
def stayBit (L n : ℕ) : Bool :=
  decide (∀ i : Fin (L+1), shortcutStep^[i.val] n ≤ L)

/-- Exit the cap or reach 1, decided by the complementary finite test. -/
def cycleBit (L n : ℕ) : Bool :=
  !decide (∀ i : Fin (L+1), shortcutStep^[i.val] n ≤ L ∧ shortcutStep^[i.val] n ≠ 1)

theorem stay_spec (L : ℕ) {n : ℕ} (hn : 0 < n) :
    stayBit L n = true ↔ ∀ i, shortcutStep^[i] n ≤ L := by
  rw [stayBit, decide_eq_true_eq]
  exact in_box_iff (· ≤ L) hn fun _ hy => hy

theorem cycle_spec (L : ℕ) {n : ℕ} (hn : 0 < n) :
    cycleBit L n = false ↔ ∀ i, shortcutStep^[i] n ≤ L ∧ shortcutStep^[i] n ≠ 1 := by
  simp only [cycleBit, Bool.not_eq_false', decide_eq_true_eq]
  exact in_box_iff (fun y => y ≤ L ∧ y ≠ 1) hn fun _ hy => hy.1

theorem tail_iff (P : ℕ → Prop) (n : ℕ) (hp : P n) :
    (∀ i, P (shortcutStep^[i] n)) ↔ ∀ i, P (shortcutStep^[i] (shortcutStep n)) := by
  refine ⟨fun h i => h (i+1), ?_⟩
  rintro h (_|i)
  · exact hp
  · exact h i

theorem stay_internal (L n : ℕ) (hn : 0 < n) (hb : n ≤ L) :
    stayBit L n = stayBit L (shortcutStep n) := by
  have hpos : 0 < shortcutStep n := shortcut_pos hn 1
  apply Bool.eq_iff_iff.mpr
  rw [stay_spec _ hn, stay_spec _ hpos]
  exact tail_iff (· ≤ L) n hb

theorem cycle_internal (L n : ℕ) (hn : 0 < n) (hb : n ≤ L) :
    cycleBit L n = cycleBit L (shortcutStep n) := by
  have hpos : 0 < shortcutStep n := shortcut_pos hn 1
  suffices e : cycleBit L n = false ↔ cycleBit L (shortcutStep n) = false by
    cases h₁ : cycleBit L n <;> cases h₂ : cycleBit L (shortcutStep n) <;>
      simp_all
  rw [cycle_spec _ hn, cycle_spec _ hpos]
  by_cases e : n = 1
  · subst n
    exact ⟨fun hh => False.elim ((hh 0).2 rfl),
      fun hh => False.elim ((hh 1).2 (by decide))⟩
  exact tail_iff (fun y => y ≤ L ∧ y ≠ 1) n ⟨hb,e⟩

/-- Restoring the omitted even steps costs at most a factor of two. -/
theorem compare_steps (n m : ℕ) : ∃ i, collatzStep^[m] n = shortcutStep^[i] n ∨
    collatzStep^[m] n = 2 * shortcutStep^[i] n := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨i, hi|hi⟩ := ih
    · refine ⟨i+1, ?_⟩
      rw [iterate_succ_apply', hi, iterate_succ_apply', collatzStep, shortcutStep]
      split
      · exact Or.inl rfl
      · rename_i h
        rw [Nat.even_iff] at h
        omega
    · refine ⟨i, Or.inl ?_⟩
      rw [iterate_succ_apply', hi]
      simp [collatzStep]


end CollatzConjecture.ATG.Hankel

/-!
# Constructive tasks whose successful resolution would settle each open step
-/
namespace CollatzConjecture.ATG.Hankel
open Function

def entries (K : Type*) [Field K] (b : ℕ → Bool) (n : ℕ) : K := if b n then 1 else 0

/-- The field can change at every window. -/
def Defect (b : ℕ → Bool) (X : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K), ¬ LinearIndependent K (column (entries K b) X (X/32))

theorem Defect.propagate {b : ℕ → Bool} {X L : ℕ} (hd : Defect b X)
    (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (h : ∀ n, 0 < n → n ≤ L → b n = b (shortcutStep n))
    (h1 : b 1 = true) (n : ℕ) (hn : 0 < n) (hn' : 64*n ≤ X) : b n = true := by
  obtain ⟨K,hK,hd⟩ := hd
  have hI : Internal (entries K b) L := by
    intro y hy hy' _
    simp only [entries, h y hy hy']
  have e := prefix_constant hI hx hl hd n hn hn'
  by_contra bad
  simp [entries,bad,h1] at e

def StayTarget : Prop :=
  ∀ M, ∃ X L, M ≤ X ∧ 3*X ≤ L ∧ Defect (stayBit L) X

def CycleTarget : Prop :=
  ∀ M, ∃ X, M ≤ X ∧ Defect (cycleBit (3*X)) X

theorem noDivergentOrbit_of_stay (ht : StayTarget) : NoDivergentOrbit := by
  intro n hn
  obtain ⟨X,L,hx,hl,hd⟩ := ht (512+64*n)
  have h1 : stayBit L 1 = true := by
    apply (stay_spec _ (by decide : 0 < 1)).mpr
    intro i
    obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i 1
    rcases iterate_one_mem j with h|h|h <;> omega
  have hs := (stay_spec _ hn).mp
    (hd.propagate (by omega) hl (stay_internal L) h1 n hn (by omega))
  refine ⟨2*L, fun m => ?_⟩
  obtain ⟨i,hi|hi⟩ := compare_steps n m <;> have := hs i <;> omega

theorem noNontrivialCycle_of_cycle (ht : CycleTarget) : NoNontrivialCycle := by
  intro n p hn hp he
  let B := ∑ j ∈ Finset.range p, collatzStep^[j] n
  have hB : ∀ j, collatzStep^[j] n ≤ B := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j < p
      · exact Finset.single_le_sum (f := fun j => collatzStep^[j] n)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
      have eh : collatzStep^[j-p+p] n = collatzStep^[j-p] n := by
        rw [iterate_add_apply,he]
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at eh
      rw [eh]
      exact ih _ (by omega)
  obtain ⟨X,hx,hd⟩ := ht (512+64*n+B)
  have h1 : cycleBit (3*X) 1 = true := by
    by_contra! bad
    have ht' := (cycle_spec _ (by decide : 0 < 1)).mp (by simpa using bad)
    exact (ht' 0).2 rfl
  have hs := hd.propagate (by omega) le_rfl (cycle_internal (3*X)) h1 n hn (by omega)
  have hh : ∃ i, shortcutStep^[i] n = 1 := by
    by_contra! bad
    have he' : cycleBit (3*X) n = false := by
      apply (cycle_spec _ hn).mpr
      intro i
      obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
      exact ⟨by rw [← hj]; have := hB j; omega,bad i⟩
    simp [hs] at he'
  obtain ⟨i,hi⟩ := hh
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
  have hpt : IsPeriodicPt collatzStep p n := he
  have hjp : collatzStep^[p*j] n = n := (hpt.mul_const j).eq
  have hle : j ≤ p*j := Nat.le_mul_of_pos_left j hp
  have htail : collatzStep^[p*j-j] 1 = n := by
    rw [← hi, ← hj, ← iterate_add_apply, Nat.sub_add_cancel hle, hjp]
  rw [← htail]
  exact iterate_one_mem _

open scoped Classical in
/-- The original (unbounded-time) reaches-one bit, used for the direct test. -/
noncomputable def reachesBit (n : ℕ) : Bool := decide (∃ m, collatzStep^[m] n = 1)

theorem reaches_one_step (n : ℕ) : reachesBit n = reachesBit (collatzStep n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [reachesBit, decide_eq_true_eq]
  constructor
  · rintro ⟨_|i,hi⟩
    · change n = 1 at hi
      subst n
      exact ⟨2,by decide⟩
    · exact ⟨i,hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i+1,hi⟩

theorem reaches_shortcut (n : ℕ) : reachesBit n = reachesBit (shortcutStep n) := by
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
  change collatzStep^[k] n = shortcutStep n at hk
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ← reaches_one_step, ih]

def DirectTarget : Prop := ∀ M, ∃ X, M ≤ X ∧ Defect reachesBit X

theorem open_steps_of_hankel (ht : DirectTarget) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  intro n hn
  obtain ⟨X,hx,hd⟩ := ht (512+64*n)
  have h1 : reachesBit 1 = true := by
    simp only [reachesBit, decide_eq_true_eq]
    exact ⟨0,rfl⟩
  have h := hd.propagate (by omega) le_rfl
    (fun x _ _ => reaches_shortcut x) h1 n hn (by omega)
  simpa only [reachesBit, decide_eq_true_eq] using h


end CollatzConjecture.ATG.Hankel
