import Mathlib

/-! Classical integer packing and exact cyclic energy identities.
Supporting mathematics for the existing cycle Fourier part. -/

namespace CollatzConjecture.CyclicIntegerEnergy

open Finset
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-!
The finite Parseval argument below replays the proof in the already accepted
Erdos1135/Tao/Section6/FiniteFourierParseval.lean
(SHA53a7a390a0a0), with private local names. Principia's Collatz checker only
allows Mathlib/Collatz/Challenge imports, so that module cannot be imported.
Every step is replayed from Mathlib's proved discrete Fourier transform.
No Syracuse or probability premise from its former import path is needed.
-/
open scoped ComplexConjugate ZMod

private theorem dft_bilinear_parseval
    {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k : ZMod N, ZMod.dft f k * ZMod.dft g (-k)) =
      (N : ℂ) * ∑ x : ZMod N, f x * g x := by
  calc
    (∑ k : ZMod N, ZMod.dft f k * ZMod.dft g (-k)) =
      ∑ k : ZMod N, ZMod.dft f k *
        (∑ x : ZMod N,
          ZMod.stdAddChar (-(x * (-k))) * g x) := by
            apply Finset.sum_congr rfl
            intro k _hk
            congr 1
    _ = ∑ k : ZMod N, ∑ x : ZMod N,
        ZMod.dft f k *
          (ZMod.stdAddChar (-(x * (-k))) * g x) := by
            simp only [Finset.mul_sum]
    _ = ∑ x : ZMod N, ∑ k : ZMod N,
        ZMod.dft f k *
          (ZMod.stdAddChar (-(x * (-k))) * g x) := by
            rw [Finset.sum_comm]
    _ = ∑ x : ZMod N,
        ZMod.dft (ZMod.dft f) (-x) * g x := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [ZMod.dft_apply]
            simp only [smul_eq_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _hk
            have hphase : -(x * (-k)) = -(k * (-x)) := by ring
            rw [hphase]
            ring
    _ = ∑ x : ZMod N, ((N : ℂ) * f x) * g x := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [congrFun (ZMod.dft_dft f) (-x)]
            simp [smul_eq_mul]
    _ = (N : ℂ) * ∑ x : ZMod N, f x * g x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _hx
            ring

private theorem conj_stdAddChar_neg
    {N : ℕ} [NeZero N] (x : ZMod N) :
    conj (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
  change conj ((ZMod.toCircle (-x) : Circle) : ℂ) =
    ((ZMod.toCircle x : Circle) : ℂ)
  rw [show ZMod.toCircle (-x) = (ZMod.toCircle x)⁻¹ by
    exact AddChar.map_neg_eq_inv (ZMod.toCircle (N := N)) x]
  rw [Circle.coe_inv_eq_conj]
  simp

private theorem dft_conj_apply_neg
    {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun x => conj (f x)) (-k) =
      conj (ZMod.dft f k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply]
  simp only [smul_eq_mul, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro x _hx
  have hphase : -(x * (-k)) = -(-(x * k)) := by ring
  rw [hphase, conj_stdAddChar_neg]
  ring

private theorem dft_norm_sq_parseval
    {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2) =
      (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have h := dft_bilinear_parseval f (fun x => conj (f x))
  simp_rw [dft_conj_apply_neg] at h
  have hcomplex :
      (((∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2) : ℝ) : ℂ) =
        (((N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.mul_conj'] using h
  exact_mod_cast hcomplex

noncomputable def mean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

noncomputable def centered {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ i, (f i-mean f)^2

noncomputable def pairEnergy {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (f i-f j)^2

theorem mean_comp {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (f : ι → ℝ) :
    mean (f ∘ σ) = mean f := by
  unfold mean
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ]

theorem centered_comp {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (f : ι → ℝ) :
    centered (f ∘ σ) = centered f := by
  unfold centered
  rw [mean_comp]
  exact Equiv.sum_comp σ (fun i => (f i-mean f)^2)

theorem pairEnergy_comp {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (f : ι → ℝ) :
    pairEnergy (f ∘ σ) = pairEnergy f := by
  unfold pairEnergy
  simp only [Function.comp_apply]
  calc
    _ = ∑ i, ∑ j, (f (σ i)-f j)^2 := by
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp σ (fun j => (f (σ i)-f j)^2)
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, (f i-f j)^2)

theorem pairEnergy_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    pairEnergy f =
      2*((Fintype.card ι:ℝ)*(∑ i, (f i)^2)-(∑ i, f i)^2) := by
  have hi (i : ι) : (∑ j, (f i-f j)^2) =
      (Fintype.card ι:ℝ)*(f i)^2 - 2*f i*(∑ j, f j) + ∑ j, (f j)^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [← mul_sum]
  unfold pairEnergy
  simp_rw [hi, sum_add_distrib, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← mul_sum, ← sum_mul, ← mul_sum]
  ring

theorem pairEnergy_eq_centered {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≠ 0) (f : ι → ℝ) :
    pairEnergy f = 2*(Fintype.card ι:ℝ)*centered f := by
  rw [pairEnergy_eq]
  unfold centered
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ, mean]
  simp_rw [← sum_mul, ← mul_sum]
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast hι
  field_simp
  ring

theorem mean_smul {ι : Type*} [Fintype ι] (b : ℝ) (f : ι → ℝ) :
    mean (fun i => b*f i) = b*mean f := by
  unfold mean
  rw [← mul_sum]
  ring

theorem centered_smul {ι : Type*} [Fintype ι] (b : ℝ) (f : ι → ℝ) :
    centered (fun i => b*f i) = b^2*centered f := by
  unfold centered
  rw [mean_smul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Exact full-spectrum energy of a cyclic affine difference. -/
theorem centered_affine_difference {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (f : ι → ℝ) (A B : ℝ) :
    centered (fun i => A*f (σ i)-B*f i) =
      (A-B)^2*centered f + A*B*(∑ i, (f (σ i)-f i)^2) := by
  have hs := Equiv.sum_comp σ f
  have hm : mean (fun i => A*f (σ i)-B*f i) = (A-B)*mean f := by
    unfold mean
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hs]
    ring
  have hsq := Equiv.sum_comp σ (fun i => (f i-mean f)^2)
  unfold centered
  rw [hm, mul_sum, mul_sum, ← sum_add_distrib]
  have he : ∀ i,
      (A*f (σ i)-B*f i-(A-B)*mean f)^2 =
      ((A-B)^2*(f i-mean f)^2+A*B*(f (σ i)-f i)^2) +
        A*(A-B)*((f (σ i)-mean f)^2-(f i-mean f)^2) := by
    intro i
    ring
  simp_rw [he, sum_add_distrib, ← mul_sum, sum_sub_distrib, hsq, sub_self, mul_zero,
    add_zero]

theorem strictMono_integer_gap {n : ℕ} (f : Fin n → ℤ) (hf : StrictMono f)
    (i j : Fin n) (hij : i ≤ j) :
    (j.val:ℤ)-i.val ≤ f j-f i := by
  have hsub : (Icc i j).image f ⊆ Icc (f i) (f j) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨hf.monotone (mem_Icc.mp ha).1, hf.monotone (mem_Icc.mp ha).2⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hf.injective, Fin.card_Icc, Int.card_Icc] at hc
  have hh := hf.monotone hij
  have hi : i.val ≤ j.val := hij
  omega

private theorem index_sum (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem index_sq_sum (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)^2) = (n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem pairEnergy_indices (n : ℕ) :
    pairEnergy (fun i : Fin n => (i.val:ℝ)) =
      (n:ℝ)^2*((n:ℝ)^2-1)/6 := by
  rw [pairEnergy_eq]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)^2),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)), index_sum, index_sq_sum]
  ring

theorem pairEnergy_sorted {n : ℕ} (f : Fin n → ℤ) (hf : StrictMono f) :
    (n:ℝ)^2*((n:ℝ)^2-1)/6 ≤ pairEnergy (fun i => (f i:ℝ)) := by
  rw [← pairEnergy_indices n]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases le_total i j with hij | hij
  · have hgap : (j.val:ℝ)-i.val ≤ (f j:ℝ)-f i := by
      exact_mod_cast strictMono_integer_gap f hf i j hij
    have hv : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    have h0 := sub_nonneg.mpr hv
    have hsq := (sq_le_sq₀ h0 (h0.trans hgap)).mpr hgap
    nlinarith only [hsq]
  · have hgap : (i.val:ℝ)-j.val ≤ (f i:ℝ)-f j := by
      exact_mod_cast strictMono_integer_gap f hf j i hij
    have hv : (j.val:ℝ) ≤ i.val := by exact_mod_cast (show j.val ≤ i.val from hij)
    have h0 := sub_nonneg.mpr hv
    have hsq := (sq_le_sq₀ h0 (h0.trans hgap)).mpr hgap
    nlinarith only [hsq]

/-- Sharp variance packing for any injective tuple of integers. -/
theorem integer_variance {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ)
    (hf : Function.Injective f) :
    (n:ℝ)*((n:ℝ)^2-1) ≤ 12*centered (fun i => (f i:ℝ)) := by
  classical
  let S : Finset ℤ := univ.image f
  have hcard : S.card = n := by simp [S,card_image_of_injective _ hf]
  let v : Fin n → ℤ := S.orderEmbOfFin hcard
  have hv : StrictMono v := (S.orderEmbOfFin hcard).strictMono
  let e : Fin n ≃ S := Equiv.ofBijective
    (fun i => (⟨f i, by simp [S]⟩ : S)) ⟨(by
      intro i j h
      exact hf (congrArg Subtype.val h)), (by
      intro x
      obtain ⟨i,_,hi⟩ := mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩)⟩
  let σ : Equiv.Perm (Fin n) := (S.orderIsoOfFin hcard).toEquiv.trans e.symm
  have hσ : ∀ i, f (σ i) = v i := by
    intro i
    change (e (e.symm ((S.orderIsoOfFin hcard) i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hp := pairEnergy_sorted v hv
  have hcomp : pairEnergy (fun i => (v i:ℝ)) =
      pairEnergy (fun i => (f i:ℝ)) := by
    calc
      _ = pairEnergy ((fun i => (f i:ℝ)) ∘ σ) := by
        congr 1
        funext i
        simp only [Function.comp_apply,hσ]
      _ = _ := pairEnergy_comp σ _
  rw [hcomp,pairEnergy_eq_centered (by simpa using hn.ne')] at hp
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  norm_num only [Fintype.card_fin] at hp
  apply (mul_le_mul_iff_right₀ hnR).mp
  nlinarith only [hp]


private theorem twice_partial_sum {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (hT : T ⊆ S) (d : ι → ℝ) (hzero : ∑ i ∈ S, d i = 0) :
    2*|∑ i ∈ T, d i| ≤ ∑ i ∈ S, |d i| := by
  have he := sum_sdiff (f:=d) hT
  have heabs := sum_sdiff (f:=fun i => |d i|) hT
  have hc : ∑ i ∈ S \ T, d i = -(∑ i ∈ T, d i) := by linarith
  have h1 := abs_sum_le_sum_abs d T
  have h2 := abs_sum_le_sum_abs d (S \ T)
  rw [hc,abs_neg] at h2
  linarith

private theorem variation_between_ordered (f : ℕ → ℝ) (n a b : ℕ)
    (hcycle : f n = f 0) (hab : a ≤ b) (hb : b ≤ n) :
    2*|f b-f a| ≤ ∑ j ∈ range n, |f (j+1)-f j| := by
  have hsub : Ico a b ⊆ range n := by
    intro j hj
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hj).2 hb)
  have hz : ∑ j ∈ range n, (f (j+1)-f j) = 0 := by
    rw [sum_range_sub,hcycle,sub_self]
  have ht : ∑ j ∈ Ico a b, (f (j+1)-f j) = f b-f a := by
    rw [sum_Ico_eq_sub _ hab,sum_range_sub,sum_range_sub]
    ring
  simpa only [ht] using twice_partial_sum (range n) (Ico a b) hsub
    (fun j => f (j+1)-f j) hz

private theorem variation_between (f : ℕ → ℝ) (n a b : ℕ)
    (hcycle : f n = f 0) (ha : a ≤ n) (hb : b ≤ n) :
    2*|f b-f a| ≤ ∑ j ∈ range n, |f (j+1)-f j| := by
  rcases le_total a b with hab | hba
  · exact variation_between_ordered f n a b hcycle hab hb
  · simpa only [abs_sub_comm] using variation_between_ordered f n b a hcycle hba ha

private theorem integer_jump_square {d : ℤ} (hd : d ≠ 0) :
    3*|d|-2 ≤ d^2 := by
  have hpos : 1 ≤ |d| := by have := abs_pos.mpr hd; omega
  by_cases h : |d| = 1
  · nlinarith only [sq_abs d,h]
  · have htwo : 2 ≤ |d| := by omega
    have hp := mul_nonneg (show 0 ≤ |d|-1 by omega) (show 0 ≤ |d|-2 by omega)
    nlinarith only [hp,sq_abs d]

/-- Sharp squared variation of a closed tour through distinct integers. -/
theorem integer_cyclic_jump_nat (n : ℕ) (hn : 2 ≤ n) (z : ℕ → ℤ)
    (hcycle : z n = z 0) (hz : Set.InjOn z (range n)) :
    4*(n:ℝ)-6 ≤ ∑ j ∈ range n, ((z (j+1):ℝ)-z j)^2 := by
  classical
  have hne : (range n).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image (range n) z hne
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range n) z hne
  have hsub : (range n).image z ⊆ Icc (z a) (z b) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨hmin j hj,hmax j hj⟩
  have hcard : ((range n).image z).card = n :=
    (card_image_iff.mpr hz).trans (card_range n)
  have hc := card_le_card hsub
  rw [hcard,Int.card_Icc] at hc
  have hminmax := hmin b hb
  have hdiam : (n:ℤ)-1 ≤ z b-z a := by omega
  have hdiamR : (n:ℝ)-1 ≤ (z b:ℝ)-z a := by exact_mod_cast hdiam
  have hcycleR : (z n:ℝ) = (z 0:ℝ) := by exact_mod_cast hcycle
  have htv := variation_between (fun j => (z j:ℝ)) n a b hcycleR
    (mem_range.mp ha).le (mem_range.mp hb).le
  rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hminmax : 0 ≤ (z b:ℝ)-z a)] at htv
  have hjump (j : ℕ) (hj : j ∈ range n) : z (j+1) ≠ z j := by
    intro he
    by_cases h : j+1<n
    · have hh := hz (mem_range.mpr h) hj he
      omega
    · have hlast : j+1=n := by have := mem_range.mp hj; omega
      rw [hlast,hcycle] at he
      have hh := hz (mem_range.mpr (by omega : 0<n)) hj he
      omega
  have hsq : ∑ j ∈ range n, (3*|((z (j+1):ℝ)-z j)|-2) ≤
      ∑ j ∈ range n, ((z (j+1):ℝ)-z j)^2 := by
    apply sum_le_sum
    intro j hj
    exact_mod_cast integer_jump_square (sub_ne_zero.mpr (hjump j hj))
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range] at hsq
  linarith only [hsq,htv,hdiamR]

theorem integer_cyclic_jump {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℤ)
    (hf : Function.Injective f) :
    4*(n:ℝ)-6 ≤ ∑ i : Fin n, ((f (finRotate n i):ℝ)-f i)^2 := by
  have hn0 : 0<n := by omega
  let : NeZero n := ⟨hn0.ne'⟩
  let z : ℕ → ℤ := fun j => f ⟨j%n,Nat.mod_lt _ hn0⟩
  have hz : Set.InjOn z (range n) := by
    intro i hi j hj he
    have h := congrArg Fin.val (hf he)
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using h
  have hc : z n = z 0 := by simp [z]
  have h := integer_cyclic_jump_nat n hn z hc hz
  have he : (∑ j ∈ range n, ((z (j+1):ℝ)-z j)^2) =
      ∑ i : Fin n, ((f (finRotate n i):ℝ)-f i)^2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((z (j+1):ℝ)-z j)^2)]
    apply sum_congr rfl
    intro i _
    have hi : (⟨(i.val+1)%n,Nat.mod_lt _ hn0⟩ : Fin n) = finRotate n i := by
      apply Fin.ext
      simp [finRotate_apply,Fin.val_add,Nat.add_mod]
    simp only [z,Nat.mod_eq_of_lt i.isLt,hi]
  rwa [he] at h

/-- A universal lattice-energy bound, with no spectral vanishing assumption. -/
theorem integer_affine_energy {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℤ)
    (hf : Function.Injective f) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A-B)^2*(n:ℝ)*((n:ℝ)^2-1)+12*A*B*(4*(n:ℝ)-6) ≤
      12*centered (fun i => A*(f (finRotate n i):ℝ)-B*(f i:ℝ)) := by
  have hv := integer_variance (by omega : 0<n) f hf
  have hj := integer_cyclic_jump hn f hf
  have he := centered_affine_difference (finRotate n) (fun i => (f i:ℝ)) A B
  have hv' := mul_le_mul_of_nonneg_left hv (sq_nonneg (A-B))
  have hj' := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ 12*A*B by positivity)
  nlinarith only [he,hv',hj']


/- A private finite equivalence avoids generating a public congruence helper
for ZMod.finEquiv that is already owned by an older Collatz support file. -/
private def finCyclicEquiv : ∀ (n : ℕ) [NeZero n], Fin n ≃ ZMod n
  | 0, h => (h.ne _ rfl).elim
  | _ + 1, _ => Equiv.refl _

/-- All nonconstant Fourier modes, with the constant mode centered away. -/
noncomputable def centeredDFT {n : ℕ} [NeZero n] (f : Fin n → ℝ) : ZMod n → ℂ :=
  ZMod.dft (fun x => ((f ((finCyclicEquiv n).symm x)-mean f:ℝ):ℂ))

noncomputable def spectralEnergy {n : ℕ} [NeZero n] (f : Fin n → ℝ) : ℝ :=
  ∑ ξ : ZMod n, ‖centeredDFT f ξ‖^2

theorem centeredDFT_zero {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    centeredDFT f 0 = 0 := by
  unfold centeredDFT
  rw [ZMod.dft_apply_zero]
  have hs : (∑ i : Fin n, (f i-mean f))=0 := by
    rw [sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mean]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
    ring
  have he := Equiv.sum_comp (finCyclicEquiv n).symm
    (fun i => ((f i-mean f:ℝ):ℂ))
  have hzero : (∑ i : Fin n, ((f i-mean f:ℝ):ℂ))=0 := by exact_mod_cast hs
  simpa using he.trans hzero

/-- Parseval uses the credited finite Fourier proof replayed above. -/
theorem spectralEnergy_eq {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    spectralEnergy f=(n:ℝ)*centered f := by
  unfold spectralEnergy centeredDFT
  rw [dft_norm_sq_parseval]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  congr 1
  exact Equiv.sum_comp (finCyclicEquiv n).symm (fun i => (f i-mean f)^2)


theorem spectralEnergy_eq_moment {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    spectralEnergy f=(n:ℝ)*(∑ i, (f i)^2)-(∑ i, f i)^2 := by
  rw [spectralEnergy_eq]
  have h := pairEnergy_eq_centered (show Fintype.card (Fin n) ≠ 0 by
    simpa using NeZero.ne n) f
  rw [pairEnergy_eq] at h
  simp only [Fintype.card_fin] at h
  linarith only [h]

end CollatzConjecture.CyclicIntegerEnergy
