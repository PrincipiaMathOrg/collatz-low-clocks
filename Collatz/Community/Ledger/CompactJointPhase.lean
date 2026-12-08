import Mathlib

namespace CollatzConjecture.CompactJointPhase

open Set
open scoped Topology

instance fact_log_three_pos : Fact (0 < Real.log (3 : ℝ)) :=
  ⟨Real.log_pos (by norm_num)⟩

instance fact_log_six_pos : Fact (0 < Real.log (6 : ℝ)) :=
  ⟨Real.log_pos (by norm_num)⟩

abbrev PhasePair := AddCircle (Real.log (3 : ℝ)) × AddCircle (Real.log (6 : ℝ))

noncomputable def jointPhase (x : ℝ) : PhasePair :=
  ((x : AddCircle (Real.log (3 : ℝ))), (x : AddCircle (Real.log (6 : ℝ))))

theorem period_independent (m n : ℤ)
    (h : (m : ℝ)*Real.log 3 = (n : ℝ)*Real.log 6) : m=0 ∧ n=0 := by
  have h3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have h6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  wlog hn : 0 ≤ n generalizing m n
  · have he : ((-m : ℤ) : ℝ)*Real.log 3 = ((-n : ℤ) : ℝ)*Real.log 6 := by
      simp only [Int.cast_neg]
      linarith
    obtain ⟨hm, hn'⟩ := this (-m) (-n) he (by omega)
    constructor <;> omega
  have hm : 0 ≤ m := by
    have hp : 0 ≤ (m : ℝ)*Real.log 3 := by
      rw [h]
      exact mul_nonneg (by exact_mod_cast hn) h6.le
    have : (0 : ℝ) ≤ m := nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hp) h3
    exact_mod_cast this
  lift m to ℕ using hm
  lift n to ℕ using hn
  simp only [Int.cast_natCast] at h
  have hp : (3 : ℝ)^m = (6 : ℝ)^n := by
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ)<3),
      Real.exp_log (by norm_num : (0 : ℝ)<6)] using congrArg Real.exp h
  have hp' : (3 : ℕ)^m = (6 : ℕ)^n := by exact_mod_cast hp
  have hn0 : n=0 := by
    by_contra hn0
    have hmod := congrArg (fun k : ℕ => k%2) hp'
    norm_num [Nat.pow_mod, hn0] at hmod
  subst n
  simp only [Nat.cast_zero, zero_mul] at h
  have hm0 : (m : ℝ)=0 := (mul_eq_zero.mp h).resolve_right h3.ne'
  constructor
  · exact_mod_cast hm0
  · rfl

theorem jointPhase_continuous : Continuous jointPhase :=
  (AddCircle.continuous_mk' (Real.log (3 : ℝ))).prodMk
    (AddCircle.continuous_mk' (Real.log (6 : ℝ)))

theorem jointPhase_injective : Function.Injective jointPhase := by
  intro x y h
  have he3 := congrArg Prod.fst h
  have he6 := congrArg Prod.snd h
  change (x : AddCircle (Real.log (3 : ℝ))) = (y : AddCircle (Real.log (3 : ℝ))) at he3
  change (x : AddCircle (Real.log (6 : ℝ))) = (y : AddCircle (Real.log (6 : ℝ))) at he6
  have h3 : ((x-y : ℝ) : AddCircle (Real.log (3 : ℝ)))=0 := by
    rw [AddCircle.coe_sub, he3, sub_self]
  have h6 : ((x-y : ℝ) : AddCircle (Real.log (6 : ℝ)))=0 := by
    rw [AddCircle.coe_sub, he6, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (Real.log (3 : ℝ))).mp h3
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (Real.log (6 : ℝ))).mp h6
  simp only [zsmul_eq_mul] at hm hn
  obtain ⟨hm0, _⟩ := period_independent m n (hm.trans hn.symm)
  have hz : x-y=0 := by simpa [hm0] using hm.symm
  exact sub_eq_zero.mp hz

theorem compact_interval_gap {E : Type*} [MetricSpace E]
    (j : ℝ → E) (hc : Continuous j) (hinj : Function.Injective j)
    {a b h : ℝ} (h0 : 0 ≤ h) (hab : a ≤ b) (hb : b < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc a b,
      δ ≤ Metric.infDist (j z) (j '' Icc 0 h) := by
  let S := j '' Icc 0 h
  have hS : IsCompact S := isCompact_Icc.image hc
  have hne : S.Nonempty := ⟨j 0, ⟨0, ⟨le_rfl,h0⟩,rfl⟩⟩
  have hcont : Continuous (fun z => Metric.infDist (j z) S) :=
    (Metric.continuous_infDist_pt S).comp hc
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a b).Nonempty from ⟨a,le_rfl,hab⟩) hcont.continuousOn
  have hnot : j z ∉ S := by
    rintro ⟨t,ht,heq⟩
    have he : t=z := hinj heq
    have hnonneg : 0 ≤ z := he ▸ ht.1
    linarith [hz.2]
  have hpos : 0 < Metric.infDist (j z) S :=
    (hS.isClosed.notMem_iff_infDist_pos hne).mp hnot
  exact ⟨Metric.infDist (j z) S,hpos,fun y hy => hmin hy⟩

theorem finite_minimum_gap {h : ℝ} (h0 : 0 ≤ h) (hh : h < Real.log 2)
    {a : ℕ} (ha : 2 ≤ a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc (-Real.log (a : ℝ)) (h-Real.log 2),
      δ ≤ Metric.infDist (jointPhase z) (jointPhase '' Icc 0 h) := by
  have hlog : Real.log (2 : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  exact compact_interval_gap jointPhase jointPhase_continuous jointPhase_injective
    h0 (by linarith) (by linarith)

theorem corrected_distance_zero_iff {h c : ℝ} {m : ℕ}
    (h0 : 0 ≤ h) (hh : h < Real.log 2) (hm : 0 < m)
    (hc0 : 0 ≤ c) (hch : c ≤ h) :
    Metric.infDist (jointPhase (c-Real.log (m : ℝ)))
      (jointPhase '' Icc 0 h)=0 ↔ m=1 := by
  constructor
  · intro hz
    by_contra hm1
    have hm2 : 2 ≤ m := by omega
    have hlog : Real.log (2 : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have hmem : jointPhase (c-Real.log (m : ℝ)) ∈ jointPhase '' Icc 0 h := by
      apply ((isCompact_Icc.image jointPhase_continuous).isClosed.mem_iff_infDist_zero
        (show (jointPhase '' Icc 0 h).Nonempty from ⟨jointPhase 0,0,⟨le_rfl,h0⟩,rfl⟩)).mpr
      exact hz
    obtain ⟨y,hy,he⟩ := hmem
    have he' := jointPhase_injective he
    linarith [hy.1]
  · rintro rfl
    apply Metric.infDist_zero_of_mem
    refine ⟨c,⟨hc0,hch⟩,?_⟩
    simp

#print axioms period_independent
#print axioms jointPhase_injective
#print axioms finite_minimum_gap
#print axioms corrected_distance_zero_iff

end CollatzConjecture.CompactJointPhase
