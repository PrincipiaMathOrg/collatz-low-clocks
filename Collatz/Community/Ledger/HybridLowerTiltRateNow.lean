import Collatz.Community.Ledger.PreparedGaussianHitNow
import Collatz.Community.Ledger.SymbolicPreparedFailureMassNow

namespace CollatzConjecture.HybridLowerTiltRateNow
open SymbolicPreparedFailureMassNow Classical
noncomputable section
set_option maxHeartbeats 5000000

def biasFor (J H : ℕ) : ℝ := 16*((J:ℝ)+Real.sqrt (H:ℝ))/(H:ℝ)

theorem bias_conditions (J H : ℕ) (hH : 0<H) :
    let z := biasFor J H
    0<z ∧ 16*(J:ℝ)≤z*(H:ℝ) ∧ 256≤z^2*(H:ℝ) ∧
      z^2*(H:ℝ)≤512*((J:ℝ)^2/(H:ℝ)+1) := by
  let h : ℝ := H
  let u : ℝ := Real.sqrt h
  have hp : 0<h := by dsimp [h];exact_mod_cast hH
  have hu : 0<u := Real.sqrt_pos.2 hp
  have hus : u^2=h := Real.sq_sqrt hp.le
  have hj : 0≤(J:ℝ) := Nat.cast_nonneg J
  have hz : biasFor J H=16*((J:ℝ)+u)/h := rfl
  change 0<biasFor J H ∧ 16*(J:ℝ)≤biasFor J H*h ∧
    256≤(biasFor J H)^2*h ∧
    (biasFor J H)^2*h≤512*((J:ℝ)^2/h+1)
  rw [hz]
  have hmul : (16*((J:ℝ)+u)/h)*h=16*((J:ℝ)+u) := by
    field_simp [hp.ne']
  have hre : (16*((J:ℝ)+u)/h)^2*h=256*((J:ℝ)+u)^2/h := by
    field_simp [hp.ne'] <;> ring
  refine ⟨div_pos (by linarith) hp,by rw [hmul];linarith,?_⟩
  rw [hre]
  constructor
  · apply (le_div_iff₀ hp).2
    nlinarith only [hus,mul_nonneg hj hu.le,sq_nonneg (J:ℝ)]
  · apply (div_le_iff₀ hp).2
    have hh : (512*((J:ℝ)^2/h+1))*h=512*((J:ℝ)^2+h) := by
      field_simp [hp.ne'] <;> ring
    rw [hh]
    nlinarith only [hus,sq_nonneg ((J:ℝ)-u)]

theorem bias_small (J H : ℕ) (hH : 0<H)
    (hc : 16*((J:ℝ)+Real.sqrt (H:ℝ))≤(H:ℝ)/512) :
    biasFor J H≤1/512 := by
  unfold biasFor
  apply (div_le_iff₀ (show 0<(H:ℝ) by exact_mod_cast hH)).2
  linarith

/-- From the rational finite lower bound to a quadratic exponential
loss, with a constant independent of the main clock and the gap. -/
theorem rate_bound (J H B : ℕ) (hH : 0<H) :
    (3/(64*(2:ℝ)^B))*Real.exp (-512*((J:ℝ)^2/(H:ℝ)+1))≤
      3/(64*(2:ℝ)^B*(1+(biasFor J H)^2)^H) := by
  let z := biasFor J H
  have h := (bias_conditions J H hH).2.2.2
  change z^2*(H:ℝ)≤512*((J:ℝ)^2/(H:ℝ)+1) at h
  have hpow : (1+z^2:ℝ)^H≤Real.exp (512*((J:ℝ)^2/(H:ℝ)+1)) := by
    calc
      _ ≤ (Real.exp (z^2))^H :=
        pow_le_pow_left₀ (by positivity) (by
          simpa [add_comm] using Real.add_one_le_exp (z^2)) _
      _ = Real.exp ((H:ℝ)*z^2) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  let E : ℝ := 512*((J:ℝ)^2/(H:ℝ)+1)
  let D : ℝ := 64*(2:ℝ)^B
  have hd : 0<D := by dsimp [D]; positivity
  have hp0 : 0<(1+z^2:ℝ)^H := by positivity
  have hp1 : 0<Real.exp E := Real.exp_pos _
  rw [neg_mul]
  change (3/D)*Real.exp (-E)≤3/(D*(1+z^2)^H)
  rw [Real.exp_neg]
  have he : (3/D)*(Real.exp E)⁻¹=3/(D*Real.exp E) := by
    field_simp [hd.ne',hp1.ne'] <;> ring
  rw [he]
  exact div_le_div_of_nonneg_left (by norm_num)
    (mul_pos hd hp0) (mul_le_mul_of_nonneg_left hpow hd.le)

/-- Exact whole-cylinder coverage yields a lower count in every finite
segment. It uses only complete periods, preserving even exponentially
small positive named fractions without an additive sampling error. -/
theorem complete_period_count (R : Finset ℕ) (M X : ℕ)
    (hM : 0<M) (hX : 0<X) (hR : ∀ r∈R, r<M) (c : ℝ)
    (hc : 0≤c) (hmass : c≤1-(R.card:ℝ)/(M:ℝ)) :
    ∃ S : Finset ℕ, (∀ i∈S, i<X ∧ i%M∉R) ∧
      c*(1-(M:ℝ)/(X:ℝ))≤(S.card:ℝ)/(X:ℝ) := by
  let G := Finset.range M \ R
  let S := syms G M X
  have hr : R⊆Finset.range M := fun j hj => Finset.mem_range.mpr (hR j hj)
  have hG : G.card=M-R.card := by
    dsimp [G]
    rw [Finset.card_sdiff_of_subset hr,Finset.card_range]
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have hg : c*(M:ℝ)≤(G.card:ℝ) := by
    have hrC : R.card≤M := by
      simpa using Finset.card_le_card hr
    rw [hG,Nat.cast_sub hrC]
    have h := mul_le_mul_of_nonneg_right hmass hm.le
    have he : (1-(R.card:ℝ)/(M:ℝ))*(M:ℝ)=(M:ℝ)-(R.card:ℝ) := by
      field_simp [hm.ne'] <;> ring
    rwa [he] at h
  have hGlt : ∀ r∈G, r<M := fun j hj => Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
  have hS := (syms_bounds G M X hM hGlt).1
  have hs : (G.card:ℝ)*((X/M:ℕ):ℝ)≤(S.card:ℝ) := by
    dsimp [S]
    exact_mod_cast hS
  have hprod := mul_le_mul_of_nonneg_right hg
    (show 0≤((X/M:ℕ):ℝ) by positivity)
  have hrm : ((X%M:ℕ):ℝ)+(M:ℝ)*((X/M:ℕ):ℝ)=(X:ℝ) := by
    exact_mod_cast Nat.mod_add_div X M
  have hrlt : ((X%M:ℕ):ℝ)<(M:ℝ) := by exact_mod_cast Nat.mod_lt X hM
  have hlow : (X:ℝ)-(M:ℝ)≤(M:ℝ)*((X/M:ℕ):ℝ) := by linarith
  have hcmp := mul_le_mul_of_nonneg_left hlow hc
  refine ⟨S,?_,?_⟩
  · intro i hi
    obtain ⟨hir,hig⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp hir,(Finset.mem_sdiff.mp hig).2⟩
  · apply (le_div_iff₀ hx).2
    have he : c*(1-(M:ℝ)/(X:ℝ))*(X:ℝ)=c*((X:ℝ)-(M:ℝ)) := by
      field_simp [hx.ne'] <;> ring
    rw [he]
    nlinarith only [hcmp,hprod,hs]

#print axioms bias_conditions
#print axioms rate_bound
#print axioms complete_period_count
end
end CollatzConjecture.HybridLowerTiltRateNow
