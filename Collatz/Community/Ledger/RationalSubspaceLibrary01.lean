/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Original author: Ralf Stephan. Port/adaptation for the user-requested Principia rational Subspace Theorem.
Vendored from https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
No mathematical novelty or authorship of this library is claimed.
Apache 2.0 license: full copy follows.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Algebra.GelfandMazur
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sum.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Northcott
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.NumberTheory.Height.Basic

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- The following public support lemma reproduces Michael Stoll's proof from
Mathlib/NumberTheory/Height/Basic.lean (copyright 2025, Apache 2.0).
It avoids importing that module's private declarations. -/
namespace Height
open AdmissibleAbsValues Function
@[fun_prop]
theorem hasFiniteMulSupport_iSup_nonarchAbsVal_STPort
    {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]
    {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact HasFiniteMulSupport.iSup fun i ↦ AdmissibleAbsValues.hasFiniteMulSupport i.prop
end Height

/- Upstream proof source: DiophantineApproximation.Nonarchimedean; private names suffixed STV0. -/
section SubspaceVendoredSource0
 

public section

open Filter

namespace AbsoluteValue

variable {F : Type*} [Field F]

theorem isNonarchimedean_of_natCast_le_one {w : AbsoluteValue F ℝ}
    (h : ∀ n : ℕ, w (n : F) ≤ 1) : IsNonarchimedean (w : F → ℝ) := by
  intro x y
  set M := max (w x) (w y) with hM
  have hM0 : (0 : ℝ) ≤ M := le_trans (w.nonneg x) (le_max_left _ _)
  have key : ∀ n : ℕ, w (x + y) ^ (n + 1) ≤ (n + 2 : ℝ) * M ^ (n + 1) := by
    intro n
    rw [← map_pow, add_pow]
    refine le_trans (w.sum_le _ _) ?_
    have hb : ∀ k ∈ Finset.range (n + 2),
        w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F)) ≤ M ^ (n + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : w x ^ k ≤ M ^ k := pow_le_pow_left₀ (w.nonneg x) (le_max_left _ _) k
      have h2 : w y ^ (n + 1 - k) ≤ M ^ (n + 1 - k) :=
        pow_le_pow_left₀ (w.nonneg y) (le_max_right _ _) _
      calc w x ^ k * w y ^ (n + 1 - k) * w ((n + 1).choose k : F)
          ≤ M ^ k * M ^ (n + 1 - k) * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
              (h _) (w.nonneg _) (by positivity)
        _ = M ^ (n + 1) := by rw [mul_one, ← pow_add]; congr 1; omega
    calc ∑ k ∈ Finset.range (n + 2), w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F))
        ≤ ∑ _k ∈ Finset.range (n + 2), M ^ (n + 1) := Finset.sum_le_sum hb
      _ = (n + 2 : ℝ) * M ^ (n + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hcon
  rw [not_le] at hcon
  have ha : 0 < w (x + y) := lt_of_le_of_lt hM0 hcon
  set q : ℝ := M / w (x + y) with hq
  have hq0 : 0 ≤ q := div_nonneg hM0 ha.le
  have hq1 : q < 1 := (div_lt_one ha).mpr hcon
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ (n + 2 : ℝ) * q ^ (n + 1) := by
    intro n
    rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), one_mul]
    exact key n
  have habs : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hlim : Tendsto (fun n : ℕ => (n + 2 : ℝ) * q ^ (n + 1)) atTop (nhds 0) := by
    have h0 := ((tendsto_self_mul_const_pow_of_abs_lt_one habs).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul 2)).mul_const q
    simp only [mul_zero, zero_add, zero_mul] at h0
    refine h0.congr fun n => ?_
    rw [pow_succ]
    ring
  linarith [ge_of_tendsto' hlim hone]

theorem le_one_of_isIntegral {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    (h : ∀ n : ℤ, w (n : F) ≤ 1) {y : F} (hy : IsIntegral ℤ y) : w y ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, hmonic, hp⟩ := hy
  set n := p.natDegree with hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hmonic h0] at hp
      simp at hp
    · exact h0
  have hsum : (0 : F) = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * y ^ i := by
    rw [← hp, Polynomial.eval₂_eq_sum_range]
    simp [hn]
  rw [Finset.sum_range_succ, hmonic.coeff_natDegree] at hsum
  have hpow : y ^ n = -∑ i ∈ Finset.range n, (p.coeff i : F) * y ^ i := by
    rw [Int.cast_one, one_mul] at hsum
    linear_combination -hsum
  obtain ⟨b, hb, hble⟩ := hna.finset_image_add_of_nonempty
    (fun i => (p.coeff i : F) * y ^ i) (Finset.nonempty_range_iff.mpr hn0.ne')
  have hle : w y ^ n ≤ w y ^ b := by
    rw [← map_pow, hpow, w.map_neg]
    refine hble.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left (by positivity) (h _)
  have hbn : b + 1 ≤ n := Finset.mem_range.mp hb
  have : w y ^ b < w y ^ n := pow_lt_pow_right₀ hcon (by omega)
  linarith

@[expose] noncomputable def nonarchRpow {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) : AbsoluteValue F ℝ where
  toFun x := w x ^ t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  nonneg' x := Real.rpow_nonneg (w.nonneg x) t
  eq_zero' x := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (w.nonneg x)]
    simp [ht.ne', w.eq_zero]
  add_le' x y := by
    have h1 : w (x + y) ^ t ≤ max (w x) (w y) ^ t :=
      Real.rpow_le_rpow (w.nonneg _) (hna x y) ht.le
    have h2 : max (w x) (w y) ^ t = max (w x ^ t) (w y ^ t) := by
      rcases max_cases (w x) (w y) with ⟨he, hle⟩ | ⟨he, hlt⟩
      · rw [he, max_eq_left (Real.rpow_le_rpow (w.nonneg y) hle ht.le)]
      · rw [he, max_eq_right (Real.rpow_le_rpow (w.nonneg x) hlt.le ht.le)]
    rw [h2] at h1
    exact h1.trans (max_le_add_of_nonneg (Real.rpow_nonneg (w.nonneg x) t)
      (Real.rpow_nonneg (w.nonneg y) t))

@[simp] theorem nonarchRpow_apply {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) (x : F) : nonarchRpow hna ht x = w x ^ t := rfl

end AbsoluteValue

section Examples

example : ¬ ∃ N : AbsoluteValue ℚ ℝ, ∀ x : ℚ, N x = |(x : ℝ)| ^ (2 : ℕ) := by
  rintro ⟨N, hN⟩
  have h1 := N.add_le 1 1
  rw [hN] at h1
  norm_num at h1

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (a + b) ^ t ≤ a ^ t + b ^ t :=
  Real.rpow_add_le_add_rpow ha hb ht.le ht1

end Examples

end

end SubspaceVendoredSource0

/- Upstream proof source: DiophantineApproximation.PlacesOverFinite; private names suffixed STV1. -/
section SubspaceVendoredSource1
 

public section

open IsDedekindDomain NumberField

namespace NumberField.FinitePlace

variable {F : Type*} [Field F] [NumberField F]

theorem mk_le_one_iff (P : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk P x ≤ 1 ↔ P.valuation F x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
    ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P)

theorem apply_intCast_le_one (v : FinitePlace F) (n : ℤ) : v (n : F) ≤ 1 := by
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_intCast_le_one F v.maximalIdeal n

theorem mk_lt_one_iff_mem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) < 1 ↔ y ∈ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F P y

theorem mk_eq_one_iff_notMem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) = 1 ↔ y ∉ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_eq_one_iff_notMem F P y

theorem isNonarchimedean_mk (P : HeightOneSpectrum (𝓞 F)) :
    IsNonarchimedean ((FinitePlace.mk P).1 : F → ℝ) :=
  fun x y => FinitePlace.add_le (FinitePlace.mk P) x y

theorem mk_algebraMap {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (v : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.asIdeal] (u : K) :
    FinitePlace.mk P (algebraMap K F u)
      = FinitePlace.mk v u ^ (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K)) := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v P u
  simpa [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.mk_apply] using h

end NumberField.FinitePlace

namespace AbsoluteValue

section Ideal

variable {F : Type*} [Field F] {w : AbsoluteValue F ℝ}

def integerLtIdeal (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) : Ideal (𝓞 F) where
  carrier := {y : 𝓞 F | w (y : F) < 1}
  add_mem' {a b} ha hb := by
    have ha' : w (a : F) < 1 := ha
    have hb' : w (b : F) < 1 := hb
    change w ((a + b : 𝓞 F) : F) < 1
    refine lt_of_le_of_lt ?_ (max_lt ha' hb')
    push_cast
    exact hna (a : F) (b : F)
  zero_mem' := by change w ((0 : 𝓞 F) : F) < 1; simp
  smul_mem' c y hy := by
    have hy' : w (y : F) < 1 := hy
    change w ((c • y : 𝓞 F) : F) < 1
    rw [smul_eq_mul]
    push_cast
    rw [map_mul]
    calc w (c : F) * w (y : F) ≤ 1 * w (y : F) :=
          mul_le_mul_of_nonneg_right (hle c) (w.nonneg _)
      _ < 1 := by rw [one_mul]; exact hy'

@[simp] theorem mem_integerLtIdeal {hna : IsNonarchimedean (w : F → ℝ)}
    {hle : ∀ y : 𝓞 F, w (y : F) ≤ 1} {y : 𝓞 F} :
    y ∈ w.integerLtIdeal hna hle ↔ w (y : F) < 1 := Iff.rfl

theorem isPrime_integerLtIdeal (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) : (w.integerLtIdeal hna hle).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : 𝓞 F) ∈ w.integerLtIdeal hna hle := htop ▸ Submodule.mem_top
    rw [mem_integerLtIdeal] at h1
    simp at h1
  · intro a b hab
    rw [mem_integerLtIdeal] at hab
    push_cast at hab
    rw [map_mul] at hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [mem_integerLtIdeal] at ha hb
    have ha1 : (1 : ℝ) ≤ w (a : F) := le_of_not_gt ha
    have hb1 : (1 : ℝ) ≤ w (b : F) := le_of_not_gt hb
    nlinarith [w.nonneg (a : F), w.nonneg (b : F)]

end Ideal

variable {F : Type*} [Field F] [NumberField F] {w : AbsoluteValue F ℝ}

theorem mem_iff_apply_lt_one_of_rpow_eq {P : HeightOneSpectrum (𝓞 F)} {t : ℝ} (ht : 0 < t)
    (h : ∀ y : F, w y = FinitePlace.mk P y ^ t) (y : 𝓞 F) :
    y ∈ P.asIdeal ↔ w (y : F) < 1 := by
  rw [← FinitePlace.mk_lt_one_iff_mem, h, Real.rpow_lt_one_iff' (apply_nonneg _ _) ht]

theorem heightOneSpectrum_eq_of_rpow_eq {P P' : HeightOneSpectrum (𝓞 F)} {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t') (h : ∀ y : F, w y = FinitePlace.mk P y ^ t)
    (h' : ∀ y : F, w y = FinitePlace.mk P' y ^ t') : P = P' :=
  HeightOneSpectrum.ext (SetLike.ext fun y =>
    (mem_iff_apply_lt_one_of_rpow_eq ht h y).trans (mem_iff_apply_lt_one_of_rpow_eq ht' h' y).symm)

theorem exists_heightOneSpectrum_rpow_eq (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) (hnt : ∃ y : 𝓞 F, y ≠ 0 ∧ w (y : F) < 1) :
    ∃ (P : HeightOneSpectrum (𝓞 F)) (t : ℝ), 0 < t ∧
      ∀ y : F, w y = FinitePlace.mk P y ^ t := by
  obtain ⟨y₀, hy₀0, hy₀1⟩ := hnt
  have hIbot : w.integerLtIdeal hna hle ≠ ⊥ := by
    intro h
    have hmem : y₀ ∈ w.integerLtIdeal hna hle := hy₀1
    rw [h, Ideal.mem_bot] at hmem
    exact hy₀0 hmem
  set P : HeightOneSpectrum (𝓞 F) :=
    ⟨w.integerLtIdeal hna hle, isPrime_integerLtIdeal hna hle, hIbot⟩ with hPdef
  have hmemP : ∀ y : 𝓞 F, y ∈ P.asIdeal ↔ w (y : F) < 1 := fun _ => Iff.rfl
  have himp : ∀ x : F, (FinitePlace.mk P).1 x < 1 → w x < 1 := by
    intro x hx
    have hx' : FinitePlace.mk P x < 1 := hx
    obtain ⟨n, d, hnd⟩ :=
      P.exists_primeCompl_mul_eq_of_integer x ((FinitePlace.mk_le_one_iff P x).mp hx'.le)
    have hd_notin : (d : 𝓞 F) ∉ P.asIdeal := d.2
    have hwd1 : w ((d : 𝓞 F) : F) = 1 :=
      le_antisymm (hle d) (le_of_not_gt fun h => hd_notin ((hmemP _).mpr h))
    have hWd1 : FinitePlace.mk P ((d : 𝓞 F) : F) = 1 :=
      (FinitePlace.mk_eq_one_iff_notMem P _).mpr hd_notin
    have hWn : FinitePlace.mk P ((n : 𝓞 F) : F) < 1 := by
      have h1 : FinitePlace.mk P x * FinitePlace.mk P ((d : 𝓞 F) : F)
          = FinitePlace.mk P ((n : 𝓞 F) : F) := by
        rw [← map_mul]; exact congrArg (FinitePlace.mk P) hnd
      rw [hWd1, mul_one] at h1
      rw [← h1]
      exact hx'
    have hwn : w ((n : 𝓞 F) : F) < 1 :=
      (hmemP _).mp ((FinitePlace.mk_lt_one_iff_mem P n).mp hWn)
    have hxd : w x * w ((d : 𝓞 F) : F) = w ((n : 𝓞 F) : F) := by
      rw [← map_mul]; exact congrArg w hnd
    rw [hwd1, mul_one] at hxd
    rw [hxd]
    exact hwn
  have hWnt : (FinitePlace.mk P).1.IsNontrivial := by
    refine ⟨(y₀ : F), by simpa using hy₀0, ?_⟩
    exact ne_of_lt ((FinitePlace.mk_lt_one_iff_mem P y₀).mpr ((hmemP _).mpr hy₀1))
  obtain ⟨t, ht, hfun⟩ := isEquiv_iff_exists_rpow_eq.mp (isEquiv_of_lt_one_imp hWnt himp)
  exact ⟨P, t, ht, fun y => (congrFun hfun y).symm⟩

end AbsoluteValue

namespace AbsoluteValue

theorem apply_algebraMap_of_liesOver {K F : Type*} [Field K] [Field F] [Algebra K F]
    {v : AbsoluteValue K ℝ} (w : AbsoluteValue F ℝ) [w.LiesOver v] (y : K) :
    w (algebraMap K F y) = v y := by
  conv_rhs => rw [← AbsoluteValue.LiesOver.under_eq w v]
  rfl

end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem isNonarchimedean_of_liesOver_finitePlace (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : IsNonarchimedean (w : F → ℝ) :=
  AbsoluteValue.isNonarchimedean_of_natCast_le_one fun n => by
    rw [show ((n : ℕ) : F) = algebraMap K F ((n : ℕ) : K) by push_cast; rfl,
      AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w]
    exact_mod_cast v.apply_intCast_le_one (n : ℤ)

theorem apply_le_one_of_liesOver_finitePlace (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] (y : 𝓞 F) : w (y : F) ≤ 1 :=
  AbsoluteValue.le_one_of_isIntegral (isNonarchimedean_of_liesOver_finitePlace v w)
    (fun n => by
      rw [← map_intCast (algebraMap K F) n, AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w]
      exact v.apply_intCast_le_one n)
    (RingOfIntegers.isIntegral_coe y)

theorem exists_finitePlace_rpow_inv_eq_of_liesOver (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] :
    ∃ P : HeightOneSpectrum (𝓞 F), P.asIdeal.LiesOver v.maximalIdeal.asIdeal ∧
      ∀ y : F, w y = FinitePlace.mk P y ^
        (((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ := by
  have hres : ∀ y : K, w (algebraMap K F y) = v y :=
    AbsoluteValue.apply_algebraMap_of_liesOver w
  have hint : ∀ n : ℤ, w ((n : ℤ) : F) ≤ 1 := by
    intro n
    rw [← map_intCast (algebraMap K F) n, hres]
    exact v.apply_intCast_le_one n
  have hna : IsNonarchimedean (w : F → ℝ) := isNonarchimedean_of_liesOver_finitePlace v w
  have hle : ∀ y : 𝓞 F, w (y : F) ≤ 1 := apply_le_one_of_liesOver_finitePlace v w
  have hcoe : ∀ u : 𝓞 K,
      ((algebraMap (𝓞 K) (𝓞 F) u : 𝓞 F) : F) = algebraMap K F ((u : 𝓞 K) : K) := by
    intro u
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, ← IsScalarTower.algebraMap_apply (𝓞 K) K F]
  have hvmem : ∀ u : 𝓞 K, u ∈ v.maximalIdeal.asIdeal ↔ v ((u : 𝓞 K) : K) < 1 := by
    intro u
    rw [← FinitePlace.mk_lt_one_iff_mem, FinitePlace.mk_maximalIdeal]
  obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun h => hz0 (by exact_mod_cast h)
  have hvz : v ((z : 𝓞 K) : K) < 1 := (hvmem z).mp hzmem
  have hzF0 : algebraMap (𝓞 K) (𝓞 F) z ≠ 0 := fun h => hz0 <|
    (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 F))).mp h
  have hwzF : w ((algebraMap (𝓞 K) (𝓞 F) z : 𝓞 F) : F) < 1 := by
    rw [hcoe z, hres]; exact hvz
  obtain ⟨P, t, ht, hPt⟩ :=
    AbsoluteValue.exists_heightOneSpectrum_rpow_eq hna hle ⟨_, hzF0, hwzF⟩
  have hmem : ∀ y : 𝓞 F, y ∈ P.asIdeal ↔ w (y : F) < 1 := by
    intro y
    rw [← FinitePlace.mk_lt_one_iff_mem, hPt, Real.rpow_lt_one_iff' (by positivity) ht]
  have hover : P.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
    refine ⟨?_⟩
    ext u
    rw [Ideal.under_def, Ideal.mem_comap, hmem, hcoe u, hres, ← hvmem u]
  refine ⟨P, hover, ?_⟩
  set e := P.asIdeal.ramificationIdx (𝓞 K) with he
  set f := P.asIdeal.inertiaDeg (𝓞 K) with hf
  have hef : 0 < e * f :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have hloc : ∀ u : K,
      FinitePlace.mk P (algebraMap K F u) = FinitePlace.mk v.maximalIdeal u ^ (e * f) := fun u =>
    FinitePlace.mk_algebraMap v.maximalIdeal P u
  have hb0 : 0 < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
  have hb1 : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) < 1 := by
    rw [FinitePlace.mk_maximalIdeal]; exact hvz
  have hkey : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ (((e * f : ℕ) : ℝ) * t)
      = FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ (1 : ℝ) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast, Real.rpow_one, ← hloc ((z : 𝓞 K) : K), ← hPt,
      hres, FinitePlace.mk_maximalIdeal]
  have htef : ((e * f : ℕ) : ℝ) * t = 1 := (Real.rpow_right_inj hb0 hb1.ne).mp hkey
  have ht' : t = (((e * f : ℕ) : ℝ))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact htef)
  intro y
  rw [hPt y, ht']

theorem exists_finitePlace_rpow_eq_of_liesOver (v : FinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] :
    ∃ (P : HeightOneSpectrum (𝓞 F)) (t : ℝ), 0 < t ∧ t ≤ 1 ∧
      ∀ y : F, w y = FinitePlace.mk P y ^ t := by
  obtain ⟨P, hover, hPt⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver (K := K) v w
  have hef : 0 < P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have hefR : (1 : ℝ) ≤ ((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :=
    by exact_mod_cast hef
  exact ⟨P, _, by positivity, inv_le_one_of_one_le₀ hefR, hPt⟩

end NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem exists_apply_algebraMap_eq_mk_rpow (P : HeightOneSpectrum (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    ∃ w : AbsoluteValue F ℝ, ∀ u : K, w (algebraMap K F u) = FinitePlace.mk P u ^ t := by
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ :=
    (inferInstance : Nonempty (Ideal.primesOver P.asIdeal (𝓞 F)))
  have hQbot : Q ≠ ⊥ := fun h => P.ne_bot (by
    rw [hQover.over, h, Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 F))])
  set R : HeightOneSpectrum (𝓞 F) := ⟨Q, hQprime, hQbot⟩ with hR
  have hover : R.asIdeal.LiesOver P.asIdeal := hQover
  set n := R.asIdeal.ramificationIdx (𝓞 K) * R.asIdeal.inertiaDeg (𝓞 K) with hn
  have hn0 : 0 < n :=
    Nat.mul_pos (R.asIdeal.ramificationIdx_pos (𝓞 K)) (R.asIdeal.inertiaDeg_pos (𝓞 K))
  have hnR : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn0
  refine ⟨AbsoluteValue.nonarchRpow (FinitePlace.isNonarchimedean_mk R) (div_pos ht hnR),
    fun u => ?_⟩
  have hb : (0 : ℝ) ≤ FinitePlace.mk P u := apply_nonneg _ u
  change FinitePlace.mk R (algebraMap K F u) ^ (t / (n : ℝ)) = FinitePlace.mk P u ^ t
  rw [FinitePlace.mk_algebraMap P R u, ← Real.rpow_natCast _ n, ← Real.rpow_mul hb]
  congr 1
  field_simp

theorem exists_liesOver_finitePlace (v : FinitePlace K) :
    ∃ w : AbsoluteValue F ℝ, w.LiesOver v.1 := by
  obtain ⟨w, hw⟩ := exists_apply_algebraMap_eq_mk_rpow (F := F) v.maximalIdeal zero_lt_one
  refine ⟨w, ⟨AbsoluteValue.ext fun u => ?_⟩⟩
  rw [show (w.under K) u = w (algebraMap K F u) from rfl, hw u, Real.rpow_one,
    FinitePlace.mk_maximalIdeal]
  rfl

end NumberField

end

end SubspaceVendoredSource1

/- Upstream proof source: DiophantineApproximation.PlacesOverInfinite; private names suffixed STV2. -/
section SubspaceVendoredSource2
 

public section

open Filter NumberField

theorem AbsoluteValue.eq_norm_of_apply_ofReal {N : AbsoluteValue ℂ ℝ}
    (h : ∀ r : ℝ, N (r : ℂ) = |r|) (z : ℂ) : N z = ‖z‖ := by
  have hI : N Complex.I = 1 := by
    have h2 : N Complex.I ^ 2 = 1 := by
      rw [← map_pow, Complex.I_sq, show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num, h]
      norm_num
    nlinarith [N.nonneg Complex.I]
  have hupper : ∀ y : ℂ, N y ≤ 2 * ‖y‖ := by
    intro y
    have hy : y = (y.re : ℂ) + (y.im : ℂ) * Complex.I := (Complex.re_add_im y).symm
    calc N y ≤ N ((y.re : ℂ)) + N ((y.im : ℂ) * Complex.I) := by
          conv_lhs => rw [hy]
          exact N.add_le _ _
      _ = |y.re| + |y.im| := by rw [map_mul, hI, mul_one, h, h]
      _ ≤ 2 * ‖y‖ := by
          have h1 := Complex.abs_re_le_norm y
          have h2 := Complex.abs_im_le_norm y
          linarith
  have hle : ∀ y : ℂ, N y ≤ ‖y‖ := by
    intro y
    by_contra hcon
    push Not at hcon
    have hNy : 0 < N y := lt_of_le_of_lt (norm_nonneg y) hcon
    set q := ‖y‖ / N y with hq
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg y) hNy.le
    have hq1 : q < 1 := (div_lt_one hNy).mpr hcon
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ 2 * q ^ n := by
      intro n
      have hn := hupper (y ^ n)
      rw [map_pow, norm_pow] at hn
      rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hNy n), one_mul]
      exact hn
    have hlim : Tendsto (fun n : ℕ => 2 * q ^ n) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).const_mul 2
    linarith [ge_of_tendsto' hlim hone]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · refine le_antisymm (hle z) ?_
    have h1 := hle z⁻¹
    rw [map_inv₀, norm_inv] at h1
    have hNz : 0 < N z := N.pos hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact (inv_le_inv₀ hNz hnz).mp h1

theorem AbsoluteValue.isInfinitePlace_of_realRingHom {F : Type*} [Field F]
    {w : AbsoluteValue F ℝ} (ι : ℝ →+* w.Completion) (hι : ∀ r : ℝ, ‖ι r‖ = ‖r‖) :
    IsInfinitePlace w := by
  let _ : Algebra ℝ w.Completion := ι.toAlgebra
  have hmap : ∀ r : ℝ, algebraMap ℝ w.Completion r = ι r := fun _ => rfl
  let _ : NormedAlgebra ℝ w.Completion :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, hmap, norm_mul, hι] }
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w.Completion →+* ℂ, ∀ x, ‖ψ x‖ = ‖x‖ := by
    rcases NormedAlgebra.Real.nonempty_algEquiv_or w.Completion with hr | hr
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm r‖ = ‖r‖ := fun r => by
        rw [show e.symm r = algebraMap ℝ w.Completion r by simpa using e.symm.commutes r, hmap, hι]
      refine ⟨Complex.ofRealHom.comp e.toRingHom, fun x => ?_⟩
      rw [RingHom.comp_apply]
      rw [show (Complex.ofRealHom (e.toRingHom x)) = ((e x : ℝ) : ℂ) from rfl,
        Complex.norm_real, ← hs (e x), AlgEquiv.symm_apply_apply]
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm (r : ℂ)‖ = ‖r‖ := fun r => by
        rw [show e.symm (r : ℂ) = algebraMap ℝ w.Completion r by
          simpa using e.symm.commutes r, hmap, hι]
      let N : AbsoluteValue ℂ ℝ :=
        { toFun := fun z => ‖e.symm z‖,
          map_mul' := fun x y => by rw [map_mul, norm_mul],
          nonneg' := fun _ => norm_nonneg _,
          eq_zero' := fun z => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff],
          add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }
      have hNr : ∀ r : ℝ, N (r : ℂ) = |r| := fun r => by
        change ‖e.symm (r : ℂ)‖ = |r|
        rw [hs r, Real.norm_eq_abs]
      have hN : ∀ z : ℂ, ‖e.symm z‖ = ‖z‖ := AbsoluteValue.eq_norm_of_apply_ofReal hNr
      refine ⟨e.toRingHom, fun x => ?_⟩
      change ‖e x‖ = ‖x‖
      rw [← hN (e x), AlgEquiv.symm_apply_apply]
  refine ⟨ψ.comp (((AbsoluteValue.Completion.equiv w).symm.toRingHom.comp
    UniformSpace.Completion.coeRingHom).comp (WithAbs.equiv w).symm.toRingHom), ?_⟩
  refine AbsoluteValue.ext fun x => ?_
  rw [place_apply, RingHom.comp_apply, hψ]
  simp only [RingHom.comp_apply]
  change ‖(AbsoluteValue.Completion.equiv w).symm
    (UniformSpace.Completion.coeRingHom ((WithAbs.equiv w).symm x))‖ = w x
  rw [AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.norm_ofCompletion]
  change ‖((WithAbs.toAbs w x : WithAbs w) : UniformSpace.Completion (WithAbs w))‖ = w x
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]

open NumberField.InfinitePlace in

theorem NumberField.exists_realRingHom_completion_of_liesOver
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : NumberField.InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ ι : ℝ →+* w.Completion, ∀ r : ℝ, ‖ι r‖ = ‖r‖ := by
  let g : (v.1).Completion →+* w.Completion :=
    AbsoluteValue.Completion.map v.1 w
  have hg : ∀ y : (v.1).Completion, ‖g y‖ = ‖y‖ :=
    (AddMonoidHomClass.isometry_iff_norm g).mp
      (AbsoluteValue.Completion.isometry_map v.1 w)
  have hq : ∀ y : NumberField.InfinitePlace.Completion v,
      ‖(NumberField.InfinitePlace.Completion.equiv v) y‖ = ‖y‖ := fun y =>
    NumberField.InfinitePlace.Completion.norm_toCompletion v y
  rcases v.isReal_or_isComplex with hv | hv
  · refine ⟨g.comp ((NumberField.InfinitePlace.Completion.equiv v).toRingHom.comp
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom),
      fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r),
        ← NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal_apply hv,
        RingEquiv.apply_symm_apply]
    change ‖g ((NumberField.InfinitePlace.Completion.equiv v)
      ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r))‖ = ‖r‖
    rw [hg, hq, hr]
  · refine ⟨g.comp ((NumberField.InfinitePlace.Completion.equiv v).toRingHom.comp
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toRingHom.comp
        Complex.ofRealHom)), fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbedding v y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (r : ℂ)‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
          (r : ℂ)),
        ← NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hv,
        RingEquiv.apply_symm_apply, Complex.norm_real]
    change ‖g ((NumberField.InfinitePlace.Completion.equiv v)
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (Complex.ofRealHom r)))‖ = ‖r‖
    rw [hg, hq]
    exact hr

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem isInfinitePlace_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : IsInfinitePlace w :=
  let ⟨ι, hι⟩ := exists_realRingHom_completion_of_liesOver v w
  AbsoluteValue.isInfinitePlace_of_realRingHom ι hι

theorem exists_infinitePlace_eq_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : ∃ w' : InfinitePlace F, w'.1 = w :=
  (isInfinitePlace_iff w).mp (isInfinitePlace_of_liesOver v w)

theorem exists_liesOver_infinitePlace [Algebra.IsAlgebraic K F] (v : InfinitePlace K) :
    ∃ w : InfinitePlace F, (w.1).LiesOver v.1 := by
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  let ψ : F →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨InfinitePlace.mk ψ.toRingHom, ⟨AbsoluteValue.ext fun u => ?_⟩⟩
  change ‖ψ (algebraMap K F u)‖ = v.1 u
  rw [ψ.commutes u, RingHom.algebraMap_toAlgebra]
  conv_rhs => rw [← v.mk_embedding]
  rfl

end NumberField

section Examples

example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : NumberField.IsInfinitePlace w :=
  NumberField.isInfinitePlace_of_liesOver v w

example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ w' : NumberField.InfinitePlace F, ∀ y : F, w y = w' y := by
  obtain ⟨w', hw'⟩ := NumberField.exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', fun y => by rw [← hw']; rfl⟩

example (f : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ) : ‖f z‖ = ‖z‖ := by
  refine AbsoluteValue.eq_norm_of_apply_ofReal (N :=
    { toFun := fun u => ‖f u‖,
      map_mul' := fun x y => by rw [map_mul, norm_mul],
      nonneg' := fun _ => norm_nonneg _,
      eq_zero' := fun u => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff],
      add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }) ?_ z
  intro r
  change ‖f ((r : ℝ) : ℂ)‖ = |r|
  rw [show ((r : ℝ) : ℂ) = algebraMap ℝ ℂ r from rfl, f.commutes r]
  simp

end Examples

end

end SubspaceVendoredSource2

/- Upstream proof source: DiophantineApproximation.PlacesOver; private names suffixed STV3. -/
section SubspaceVendoredSource3
 

public section

open IsDedekindDomain NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem finite_setOf_liesOver_infinitePlace (v : InfinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  refine Set.Finite.subset (Set.finite_range (fun w' : InfinitePlace F => w'.1)) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨w', hw'⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', hw'⟩

theorem finite_setOf_liesOver_finitePlace (v : FinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  have hexp : ∀ P : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ := by
    intro P
    refine inv_pos.mpr ?_
    exact_mod_cast Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K))
      (P.asIdeal.inertiaDeg_pos (𝓞 K))
  set Φ : HeightOneSpectrum (𝓞 F) → AbsoluteValue F ℝ := fun P =>
    AbsoluteValue.nonarchRpow (FinitePlace.isNonarchimedean_mk P) (hexp P) with hΦ
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {P | P.asIdeal.LiesOver v.maximalIdeal.asIdeal} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.subset
      ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
        (Function.Injective.injOn HeightOneSpectrum.asIdeal_injective)) ?_
    exact fun P hP => ⟨P.isPrime, hP⟩
  refine Set.Finite.subset (hSfin.image Φ) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨P, hover, hPt⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver (K := K) v w
  exact ⟨P, hover, (AbsoluteValue.ext fun y => (hPt y).symm)⟩

theorem finite_nonempty_setOf_liesOver (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) :
    {w : AbsoluteValue F ℝ | w.LiesOver v}.Finite ∧
      {w : AbsoluteValue F ℝ | w.LiesOver v}.Nonempty := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    refine ⟨finite_setOf_liesOver_infinitePlace v', ?_⟩
    obtain ⟨w, hw⟩ := exists_liesOver_infinitePlace (F := F) v'
    exact ⟨w.1, hw⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact ⟨finite_setOf_liesOver_finitePlace v', exists_liesOver_finitePlace (F := F) v'⟩

theorem InfinitePlace.val_ne_finitePlace_val (v : InfinitePlace K) (u : FinitePlace K) :
    v.1 ≠ u.1 := by
  intro hcon
  have h1 : v.1 (((2 : ℕ) : K)) = 2 := by
    rw [← NumberField.InfinitePlace.coe_apply, NumberField.InfinitePlace.map_natCast]
    norm_num
  have h2 : u.1 (((2 : ℕ) : K)) ≤ 1 := by
    rw [← NumberField.FinitePlace.coe_apply,
      show (((2 : ℕ) : K)) = (((2 : ℤ) : K)) by push_cast; ring]
    exact NumberField.FinitePlace.apply_intCast_le_one u 2
  rw [hcon] at h1
  linarith

theorem isNonarchimedean_iff_isFinitePlace (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    IsNonarchimedean (w : F → ℝ) ↔ IsFinitePlace v := by
  refine ⟨fun hna => ?_, fun h => ?_⟩
  · rcases hv with h | h
    · exfalso
      obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
      obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v' w
      have h2 : w ((1 : F) + 1) = 2 := by
        rw [← hφ, place_apply]
        rw [show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
        norm_num
      have h1 : w (1 : F) = 1 := w.map_one
      have := hna (1 : F) 1
      rw [h2, h1] at this
      norm_num at this
    · exact h
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact isNonarchimedean_of_liesOver_finitePlace v' w

theorem exists_liesOver_of_liesOver {F' : Type*} [Field F'] [NumberField F'] [Algebra F F']
    (v : AbsoluteValue K ℝ) (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ)
    [w.LiesOver v] : ∃ w' : AbsoluteValue F' ℝ, w'.LiesOver w := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    obtain ⟨w'', hw''⟩ := exists_infinitePlace_eq_of_liesOver v' w
    obtain ⟨u, hu⟩ := exists_liesOver_infinitePlace (F := F') w''
    exact ⟨u.1, hw'' ▸ hu⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    obtain ⟨P, t, ht, -, hPt⟩ := exists_finitePlace_rpow_eq_of_liesOver (K := K) v' w
    obtain ⟨w', hw'⟩ := exists_apply_algebraMap_eq_mk_rpow (F := F') P ht
    refine ⟨w', ⟨AbsoluteValue.ext fun u => ?_⟩⟩
    rw [show (w'.under F) u = w' (algebraMap F F' u) from rfl, hw' u, ← hPt u]

end NumberField

section Examples

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

example (v w : AbsoluteValue K ℝ) [w.LiesOver v] : w = v := by
  have h := AbsoluteValue.LiesOver.under_eq w v
  refine AbsoluteValue.ext fun x => ?_
  rw [← h]
  rfl

example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) ≠ 1) :
    ¬ (FinitePlace.mk P).1.LiesOver v.1 := by
  intro hlo
  obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
  have hb0 : 0 < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
  have hb1 : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) < 1 :=
    (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
  have hef : 0 < P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have key : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      = FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := by
    have hloapp : ((FinitePlace.mk P).1) (algebraMap K F ((z : 𝓞 K) : K))
        = v.1 ((z : 𝓞 K) : K) := AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) _ _
    rw [← FinitePlace.mk_algebraMap v.maximalIdeal P ((z : 𝓞 K) : K),
      FinitePlace.mk_maximalIdeal]
    exact hloapp
  have hlt : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by omega)
  rw [key, pow_one] at hlt
  exact lt_irrefl _ hlt

example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) = 1) :
    (FinitePlace.mk P).1.LiesOver v.1 := by
  refine ⟨AbsoluteValue.ext fun u => ?_⟩
  rw [show ((FinitePlace.mk P).1.under K) u = FinitePlace.mk P (algebraMap K F u) from rfl,
    FinitePlace.mk_algebraMap v.maximalIdeal P u, h, pow_one, FinitePlace.mk_maximalIdeal]
  rfl

example (v : InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : w ((1 : F) + 1) = 2 := by
  obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v w
  rw [← hφ, place_apply, show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
  norm_num

end Examples

end

end SubspaceVendoredSource3

/- Upstream proof source: DiophantineApproximation.LogComparison; private names suffixed STV4. -/
section SubspaceVendoredSource4
 

@[expose] public section

theorem Real.exists_le_and_mul_log_add_lt {B E c D₁ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D : ℝ, D₁ ≤ D ∧ 0 < D ∧ B * Real.log (D + 2) + E < c * D := by
  set t : ℝ := 4 * B / c + 1 with htdef
  have ht0 : (0 : ℝ) < t := by positivity
  have hBt : B / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht0 (by norm_num), htdef]
    field_simp
    nlinarith
  set D : ℝ := max (max D₁ 1) ((c / 2 + B * Real.log t + E + 1) * 4 / (3 * c)) with hDdef
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD0 : (1 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDbig : (c / 2 + B * Real.log t + E + 1) * 4 / (3 * c) ≤ D := le_max_right _ _
  refine ⟨D, hD1, by linarith, ?_⟩
  have hlog : Real.log (D + 2) ≤ (D + 2) / t + Real.log t - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (D + 2) / t) (by positivity)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    linarith
  have hstep : B * Real.log (D + 2) ≤ (c / 4) * (D + 2) + B * Real.log t := by
    calc B * Real.log (D + 2) ≤ B * ((D + 2) / t + Real.log t - 1) := by
          exact mul_le_mul_of_nonneg_left hlog hB
      _ = (B / t) * (D + 2) + B * Real.log t - B := by field_simp
      _ ≤ (c / 4) * (D + 2) + B * Real.log t - B := by
          have : (B / t) * (D + 2) ≤ (c / 4) * (D + 2) :=
            mul_le_mul_of_nonneg_right hBt (by linarith)
          linarith
      _ ≤ (c / 4) * (D + 2) + B * Real.log t := by linarith
  have hfin : (c / 2 + B * Real.log t + E + 1) ≤ (3 * c / 4) * D := by
    rw [div_le_iff₀ (by positivity)] at hDbig
    nlinarith
  nlinarith

end

end SubspaceVendoredSource4

/- Upstream proof source: ArithmeticHeights.Arakelov; private names suffixed STV5. -/
section SubspaceVendoredSource5
 

public section

namespace NumberField

open Finset Function Height Real

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

@[expose] noncomputable def arakelovMulHeight (x : ι → K) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 1 else
    (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)

lemma arakelovMulHeight_eq {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight x =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  simp [arakelovMulHeight, hx]

@[simp]
lemma arakelovMulHeight_zero : arakelovMulHeight (0 : ι → K) = 1 := by
  simp [arakelovMulHeight]

@[expose] noncomputable def arakelovLogHeight (x : ι → K) : ℝ := log (arakelovMulHeight x)

lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : ι → K) :
    arakelovLogHeight x = log (arakelovMulHeight x) :=
  rfl

@[simp]
lemma arakelovLogHeight_zero : arakelovLogHeight (0 : ι → K) = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

private lemma sq_rpow_div_two_STV5 {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ 2) ^ ((n : ℝ) / 2) = a ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

section Smul

variable {κ : Type*}

omit [NumberField K] in
private lemma iSup_smul_eq_STV5 {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    [NonnegHomClass F K ℝ] (v : F) (c : K) (x : κ → K) :
    ⨆ i, v ((c • x) i) = v c * ⨆ i, v (x i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (apply_nonneg v c)]

private lemma prod_infinitePlace_mul_finprod_iSup_smul_STV5 [Finite κ] {x : κ → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (∏ v : InfinitePlace K, v c ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v ((c • x) i) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have hA : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact prod_pos fun v _ ↦ pow_pos
      ((v.pos_iff.mpr hi).trans_le (Finite.le_ciSup_of_le i le_rfl)) _
  have h := Height.mulHeight_smul_eq_mulHeight x hc
  rw [NumberField.mulHeight_eq hcx, NumberField.mulHeight_eq hx] at h
  simp only [iSup_smul_eq_STV5, mul_pow, prod_mul_distrib] at h ⊢
  exact mul_left_cancel₀ hA.ne' (by linear_combination h)

lemma arakelovMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovMulHeight (c • x) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have harch (v : InfinitePlace K) :
      (∑ i, v ((c • x) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = v c ^ v.mult * (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
    have hsum : ∑ i, v ((c • x) i) ^ 2 = v c ^ 2 * ∑ i, v (x i) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [mul_pow]
    rw [hsum, Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_div_two_STV5 (apply_nonneg v c) v.mult]
  rw [arakelovMulHeight_eq hcx, arakelovMulHeight_eq hx]
  simp only [harch, prod_mul_distrib]
  rw [mul_right_comm, prod_infinitePlace_mul_finprod_iSup_smul_STV5 hx hc, mul_comm]

lemma arakelovLogHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovLogHeight (c • x) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_smul_eq x hc]

lemma arakelovMulHeight_neg (x : ι → K) : arakelovMulHeight (-x) = arakelovMulHeight x := by
  rw [← neg_one_smul K x, arakelovMulHeight_smul_eq x (neg_ne_zero.mpr one_ne_zero)]

lemma arakelovLogHeight_neg (x : ι → K) : arakelovLogHeight (-x) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_neg]

end Smul

lemma one_le_arakelovMulHeight (x : ι → K) : 1 ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have hx' : (x i)⁻¹ • x ≠ 0 := by simp [hi, hx]
  have hi' : ((x i)⁻¹ • x) i = 1 := by simp [hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), arakelovMulHeight_eq hx']
  refine one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun v _ ↦ ?_)
    (one_le_finprod fun v ↦ Finite.le_ciSup_of_le i (by simp [hi']))
  have h1 : (1 : ℝ) ≤ ∑ j, v (((x i)⁻¹ • x) j) ^ 2 :=
    le_trans (le_of_eq (by simp [hi']))
      (single_le_sum (f := fun j ↦ v (((x i)⁻¹ • x) j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i))
  exact Real.one_le_rpow h1 (by positivity)

lemma arakelovMulHeight_pos (x : ι → K) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_ne_zero (x : ι → K) : arakelovMulHeight x ≠ 0 :=
  (arakelovMulHeight_pos x).ne'

lemma arakelovLogHeight_nonneg (x : ι → K) : 0 ≤ arakelovLogHeight x :=
  log_nonneg <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovMulHeight (x ∘ e) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : x ∘ e ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact ne_iff.mpr ⟨e.symm i, by simpa using hi⟩
  have hsum (v : InfinitePlace K) : ∑ i, v (x (e i)) ^ 2 = ∑ i, v (x i) ^ 2 :=
    e.sum_comp fun i ↦ v (x i) ^ 2
  have hsup (v : FinitePlace K) : ⨆ i, v (x (e i)) = ⨆ i, v (x i) :=
    e.iSup_congr (congrFun rfl)
  rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hx']
  simp only [comp_apply, hsum, hsup]

lemma arakelovLogHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovLogHeight (x ∘ e) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_comp_equiv]

lemma arakelovMulHeight_swap (x y : K) :
    arakelovMulHeight ![x, y] = arakelovMulHeight ![y, x] := by
  rw [show ![x, y] = ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 from List.ofFn_inj.mp rfl]
  exact arakelovMulHeight_comp_equiv (Equiv.swap 0 1) ![y, x]

lemma arakelovLogHeight_swap (x y : K) :
    arakelovLogHeight ![x, y] = arakelovLogHeight ![y, x] := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_swap]

lemma arakelovMulHeight_one [Nonempty ι] :
    arakelovMulHeight (1 : ι → K) = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) := by
  have hne : (1 : ι → K) ≠ 0 := ne_iff.mpr ⟨Classical.arbitrary ι, by simp⟩
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v ((1 : ι → K) i) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by simp
  have harch (v : InfinitePlace K) :
      (∑ i, v ((1 : ι → K) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult := by
    have h2 : ∑ i, v ((1 : ι → K) i) ^ 2 = (Fintype.card ι : ℝ) := by simp
    rw [h2, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [arakelovMulHeight_eq hne, hfin, mul_one, Finset.prod_congr rfl fun v _ ↦ harch v,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
    ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
  congr 1
  ring

@[simp]
lemma arakelovMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovMulHeight x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hcard : Fintype.card ι = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr ‹_›) Fintype.card_pos
  have h1 : (x i)⁻¹ • x = 1 := _root_.funext fun j ↦ by
    rw [Subsingleton.elim j i]
    simp [inv_mul_cancel₀ hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), h1, arakelovMulHeight_one, hcard,
    Nat.cast_one, Real.one_rpow]

@[simp]
lemma arakelovLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovLogHeight x = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

section Comparison

omit [NumberField K] in

private lemma iSup_pow_two_le_sum_pow_two_STV5 [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ 2 ≤ ∑ i, v (x i) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v (x i) = ⨆ j, v (x j) := exists_eq_ciSup_of_finite
  rw [← hi]
  exact single_le_sum (f := fun j ↦ v (x j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i)

omit [NumberField K] in

private lemma sum_pow_two_le_card_mul_STV5 (v : InfinitePlace K) (x : ι → K) :
    ∑ i, v (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  rw [← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
  gcongr
  exact Finite.le_ciSup_of_le i le_rfl

omit [NumberField K] in
private lemma iSup_pow_mult_le_sum_rpow_STV5 [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ v.mult ≤ (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  rw [← sq_rpow_div_two_STV5 h0 v.mult]
  exact Real.rpow_le_rpow (by positivity) (iSup_pow_two_le_sum_pow_two_STV5 v x) (by positivity)

omit [NumberField K] in
private lemma sum_rpow_le_card_rpow_mul_STV5 (v : InfinitePlace K) (x : ι → K) :
    (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  have hc : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult
      = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) := by
    rw [← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ((Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_pow_two_le_card_mul_STV5 v x)
          (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) * ((⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
        rw [hc, sq_rpow_div_two_STV5 h0 v.mult]

private lemma prod_iSup_pow_mult_le_STV5 [Nonempty ι] (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult ≤
      ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) :=
  Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
    fun v _ ↦ iSup_pow_mult_le_sum_rpow_STV5 v x

private lemma prod_sum_rpow_le_STV5 (x : ι → K) :
    ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
        ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
  calc ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ∏ v : InfinitePlace K,
          ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult :=
        Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ sum_rpow_le_card_rpow_mul_STV5 v x
    _ = (∏ v : InfinitePlace K, ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := prod_mul_distrib
    _ = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
        congr 1
        rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
          ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
        congr 1
        ring

omit [Fintype ι] in
private lemma finprod_finitePlace_nonneg_STV5 (x : ι → K) :
    (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
  finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)

lemma mulHeight_le_arakelovMulHeight (x : ι → K) : Height.mulHeight x ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : Nonempty ι := (ne_iff.mp hx).nonempty
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx]
  exact mul_le_mul_of_nonneg_right (prod_iSup_pow_mult_le_STV5 x) (finprod_finitePlace_nonneg_STV5 x)

lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : ι → K) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [arakelovMulHeight_zero, Height.mulHeight_zero, mul_one]
    exact Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) (by positivity)
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prod_sum_rpow_le_STV5 x) (finprod_finitePlace_nonneg_STV5 x)

lemma arakelovMulHeight_eq_mulHeight_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovMulHeight x = Height.mulHeight x := by
  rw [arakelovMulHeight_eq_one_of_subsingleton, Height.mulHeight_eq_one_of_subsingleton]

lemma logHeight_le_arakelovLogHeight (x : ι → K) :
    Height.logHeight x ≤ arakelovLogHeight x := by
  rw [Height.logHeight_eq_log_mulHeight, arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Real.log_le_log (Height.mulHeight_pos x) (mulHeight_le_arakelovMulHeight x)

lemma arakelovLogHeight_le_logHeight [Nonempty ι] (x : ι → K) :
    arakelovLogHeight x ≤
      (totalWeight K : ℝ) / 2 * log (Fintype.card ι) + Height.logHeight x := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, Height.logHeight_eq_log_mulHeight,
    ← Real.log_rpow hcard, ← Real.log_mul (by positivity) (Height.mulHeight_pos x).ne']
  exact Real.log_le_log (arakelovMulHeight_pos x) (arakelovMulHeight_le_mulHeight x)

lemma arakelovLogHeight_eq_logHeight_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovLogHeight x = Height.logHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, Height.logHeight_eq_log_mulHeight,
    arakelovMulHeight_eq_mulHeight_of_subsingleton]

end Comparison

@[expose] noncomputable def arakelovMulHeight₁ (x : K) : ℝ := arakelovMulHeight ![x, 1]

@[expose] noncomputable def arakelovLogHeight₁ (x : K) : ℝ := log (arakelovMulHeight₁ x)

lemma arakelovMulHeight₁_eq_arakelovMulHeight (x : K) :
    arakelovMulHeight₁ x = arakelovMulHeight ![x, 1] :=
  rfl

lemma arakelovLogHeight₁_eq_log_arakelovMulHeight₁ (x : K) :
    arakelovLogHeight₁ x = log (arakelovMulHeight₁ x) :=
  rfl

lemma arakelovLogHeight₁_eq_arakelovLogHeight (x : K) :
    arakelovLogHeight₁ x = arakelovLogHeight ![x, 1] :=
  rfl

omit [NumberField K] in
private lemma iSup_cons_one_STV5 {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    (v : F) (x : K) : ⨆ i, v (![x, 1] i) = max (v x) 1 := by
  have h (i : Fin 2) : v (![x, 1] i) = ![v x, 1] i := by fin_cases i <;> simp
  simp only [h]
  exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
    (max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp)))

lemma arakelovMulHeight₁_eq (x : K) :
    arakelovMulHeight₁ x =
      (∏ v : InfinitePlace K, (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  have hx : ![x, 1] ≠ 0 := by simp
  rw [arakelovMulHeight₁_eq_arakelovMulHeight, arakelovMulHeight_eq hx]
  simp only [iSup_cons_one_STV5, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, one_pow]

@[simp]
lemma arakelovMulHeight₁_zero : arakelovMulHeight₁ (0 : K) = 1 := by
  simp [arakelovMulHeight₁_eq]

@[simp]
lemma arakelovLogHeight₁_zero : arakelovLogHeight₁ (0 : K) = 0 := by
  simp [arakelovLogHeight₁_eq_log_arakelovMulHeight₁]

lemma one_le_arakelovMulHeight₁ (x : K) : 1 ≤ arakelovMulHeight₁ x :=
  one_le_arakelovMulHeight _

lemma arakelovMulHeight₁_pos (x : K) : 0 < arakelovMulHeight₁ x :=
  arakelovMulHeight_pos _

lemma arakelovMulHeight₁_ne_zero (x : K) : arakelovMulHeight₁ x ≠ 0 :=
  arakelovMulHeight_ne_zero _

lemma arakelovLogHeight₁_nonneg (x : K) : 0 ≤ arakelovLogHeight₁ x :=
  arakelovLogHeight_nonneg _

lemma arakelovLogHeight₁_eq (x : K) :
    arakelovLogHeight₁ x =
      (∑ v : InfinitePlace K, (v.mult / 2 : ℝ) * log (v x ^ 2 + 1)) +
        ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
  have harch (v : InfinitePlace K) : (0 : ℝ) < (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ) := by positivity
  have hfin (v : FinitePlace K) : (0 : ℝ) < max (v x) 1 := lt_max_of_lt_right zero_lt_one
  have harchprod : (0 : ℝ) < ∏ v : InfinitePlace K, (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ) :=
    Finset.prod_pos fun v _ ↦ harch v
  have hfinprod : (0 : ℝ) < ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    zero_lt_one.trans_le <| one_le_finprod fun v ↦ le_max_right _ _
  have hlog (v : InfinitePlace K) :
      log ((v x ^ 2 + 1) ^ (v.mult / 2 : ℝ)) = (v.mult / 2 : ℝ) * log (v x ^ 2 + 1) :=
    log_rpow (by positivity) _
  have hposlog : log (∏ᶠ v : FinitePlace K, max (v x) 1) = ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
    rw [Real.log_finprod hfin]
    exact finsum_congr fun v ↦ by simp [max_comm, posLog_eq_log_max_one]
  rw [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_eq,
    log_mul harchprod.ne' hfinprod.ne', Real.log_prod fun v _ ↦ (harch v).ne', hposlog]
  simp_rw [hlog]

lemma arakelovMulHeight₁_one :
    arakelovMulHeight₁ (1 : K) = 2 ^ ((totalWeight K : ℝ) / 2) := by
  rw [arakelovMulHeight₁_eq_arakelovMulHeight,
    show ![(1 : K), 1] = 1 from by ext i; fin_cases i <;> rfl, arakelovMulHeight_one]
  simp

lemma arakelovMulHeight₁_neg (x : K) : arakelovMulHeight₁ (-x) = arakelovMulHeight₁ x := by
  have h1 (v : InfinitePlace K) : v (-x) = v x := AbsoluteValue.map_neg v.1 x
  have h2 (v : FinitePlace K) : v (-x) = v x := AbsoluteValue.map_neg v.1 x
  simp only [arakelovMulHeight₁_eq, h1, h2]

lemma arakelovLogHeight₁_neg (x : K) : arakelovLogHeight₁ (-x) = arakelovLogHeight₁ x := by
  simp only [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_neg]

lemma arakelovMulHeight₁_inv (x : K) : arakelovMulHeight₁ x⁻¹ = arakelovMulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero]
  have h : ![x⁻¹, 1] = x⁻¹ • ![1, x] := by
    ext i
    fin_cases i <;> simp [inv_mul_cancel₀ hx]
  rw [arakelovMulHeight₁_eq_arakelovMulHeight, arakelovMulHeight₁_eq_arakelovMulHeight, h,
    arakelovMulHeight_smul_eq _ (inv_ne_zero hx), arakelovMulHeight_swap]

lemma arakelovLogHeight₁_inv (x : K) : arakelovLogHeight₁ x⁻¹ = arakelovLogHeight₁ x := by
  simp only [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_inv]

lemma mulHeight₁_le_arakelovMulHeight₁ (x : K) : Height.mulHeight₁ x ≤ arakelovMulHeight₁ x := by
  rw [Height.mulHeight₁_eq_mulHeight, arakelovMulHeight₁_eq_arakelovMulHeight]
  exact mulHeight_le_arakelovMulHeight _

lemma arakelovMulHeight₁_le_mulHeight₁ (x : K) :
    arakelovMulHeight₁ x ≤ 2 ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight₁ x := by
  rw [Height.mulHeight₁_eq_mulHeight, arakelovMulHeight₁_eq_arakelovMulHeight]
  simpa using arakelovMulHeight_le_mulHeight ![x, 1]

lemma logHeight₁_le_arakelovLogHeight₁ (x : K) :
    Height.logHeight₁ x ≤ arakelovLogHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight, arakelovLogHeight₁_eq_arakelovLogHeight]
  exact logHeight_le_arakelovLogHeight _

lemma arakelovLogHeight₁_le_logHeight₁ (x : K) :
    arakelovLogHeight₁ x ≤ (totalWeight K : ℝ) / 2 * log 2 + Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight, arakelovLogHeight₁_eq_arakelovLogHeight]
  simpa using arakelovLogHeight_le_logHeight ![x, 1]

end NumberField

namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private lemma arakelovMulHeight_aux_STV5 (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovMulHeight a.val = NumberField.arakelovMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ arakelovMulHeight_smul_eq _ ht

private lemma arakelovLogHeight_aux_STV5 (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovLogHeight a.val = NumberField.arakelovLogHeight b.val := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_aux_STV5 a b t h]

noncomputable def arakelovMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovMulHeight r.val) arakelovMulHeight_aux_STV5

noncomputable def arakelovLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovLogHeight r.val) arakelovLogHeight_aux_STV5

lemma arakelovMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight (mk K x hx) = NumberField.arakelovMulHeight x := by
  rfl

lemma arakelovLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovLogHeight (mk K x hx) = NumberField.arakelovLogHeight x := by
  rfl

lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : Projectivization K (ι → K)) :
    arakelovLogHeight x = log (arakelovMulHeight x) := by
  rw [← x.mk_rep, arakelovMulHeight_mk, arakelovLogHeight_mk,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

lemma one_le_arakelovMulHeight (x : Projectivization K (ι → K)) : 1 ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.one_le_arakelovMulHeight _

lemma arakelovMulHeight_pos (x : Projectivization K (ι → K)) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_ne_zero (x : Projectivization K (ι → K)) : arakelovMulHeight x ≠ 0 :=
  (arakelovMulHeight_pos x).ne'

lemma arakelovLogHeight_nonneg (x : Projectivization K (ι → K)) : 0 ≤ arakelovLogHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight]
  exact log_nonneg x.one_le_arakelovMulHeight

@[simp]
lemma arakelovMulHeight_eq_one_of_subsingleton [Subsingleton ι]
    (x : Projectivization K (ι → K)) : arakelovMulHeight x = 1 := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
lemma arakelovLogHeight_eq_zero_of_subsingleton [Subsingleton ι]
    (x : Projectivization K (ι → K)) : arakelovLogHeight x = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

lemma mulHeight_le_arakelovMulHeight (x : Projectivization K (ι → K)) :
    mulHeight x ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.mulHeight_le_arakelovMulHeight _

lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : Projectivization K (ι → K)) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * mulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.arakelovMulHeight_le_mulHeight _

lemma logHeight_le_arakelovLogHeight (x : Projectivization K (ι → K)) :
    logHeight x ≤ arakelovLogHeight x := by
  rw [← x.mk_rep, logHeight_mk, arakelovLogHeight_mk]
  exact NumberField.logHeight_le_arakelovLogHeight _

lemma arakelovLogHeight_le_logHeight [Nonempty ι] (x : Projectivization K (ι → K)) :
    arakelovLogHeight x ≤ (Height.totalWeight K : ℝ) / 2 * log (Fintype.card ι) + logHeight x := by
  rw [← x.mk_rep, logHeight_mk, arakelovLogHeight_mk]
  exact NumberField.arakelovLogHeight_le_logHeight _

end Projectivization



section Examples

open Height NumberField

example : arakelovMulHeight ![(1 : ℚ), 1] = Real.sqrt 2 := by
  have hx : ![(1 : ℚ), 1] ≠ 0 := by simp
  have h1 (i : Fin 2) : ![(1 : ℚ), 1] i = 1 := by fin_cases i <;> rfl
  have hfin : ∏ᶠ v : FinitePlace ℚ, ⨆ i, v (![(1 : ℚ), 1] i) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by simp [h1]
  have harch (v : InfinitePlace ℚ) :
      (∑ i, v (![(1 : ℚ), 1] i) ^ 2) ^ (v.mult / 2 : ℝ) = Real.sqrt 2 ^ v.mult := by
    have h2 : ∑ i, v (![(1 : ℚ), 1] i) ^ 2 = (2 : ℝ) := by simp [h1]
    rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [arakelovMulHeight_eq hx, hfin, mul_one, Finset.prod_congr rfl fun v _ ↦ harch v,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  simp

example : Height.mulHeight ![(1 : ℚ), 1] = 1 := by
  rw [show ![(1 : ℚ), 1] = 1 from by ext i; fin_cases i <;> rfl]
  exact Height.mulHeight_one

example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [Nonempty ι] :
    arakelovMulHeight (1 : ι → K) =
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight (1 : ι → K) := by
  rw [arakelovMulHeight_one, Height.mulHeight_one, mul_one]

private lemma arakelovMulHeight_one_fin_two_rat_STV5 :
    arakelovMulHeight (1 : Fin 2 → ℚ) = Real.sqrt 2 := by
  rw [arakelovMulHeight_one, Fintype.card_fin, totalWeight_eq_finrank, Module.finrank_self,
    Nat.cast_one, Real.sqrt_eq_rpow]
  norm_num

example :
    arakelovMulHeight ((1 : Fin 2 → ℚ) ^ 2) ≠ arakelovMulHeight (1 : Fin 2 → ℚ) ^ 2 := by
  rw [one_pow, arakelovMulHeight_one_fin_two_rat_STV5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  intro h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2, h]

example : ¬ arakelovMulHeight ((![1] : Fin 1 → ℚ) ∘ (fun _ : Fin 2 ↦ 0)) ≤
    arakelovMulHeight (![1] : Fin 1 → ℚ) := by
  have h : (![1] : Fin 1 → ℚ) ∘ (fun _ : Fin 2 ↦ 0) = 1 := by ext i; simp
  rw [h, arakelovMulHeight_one_fin_two_rat_STV5, arakelovMulHeight_eq_one_of_subsingleton]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end Examples

end

end SubspaceVendoredSource5
