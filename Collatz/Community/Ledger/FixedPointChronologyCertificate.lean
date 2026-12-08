import Collatz.Community.Ledger.ChronologicalCertificateSoundness

/-! Directed fixed-point interpretation of chronological certificates.
The scalar rules are the original 181 verifier's integer inequalities.
This module proves their meaning for arbitrary positive scales and horizons;
literal certificate acceptance and physical estimates are separate inputs.
C7's chronological replay and the original profile/certificate authors retain
credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.ChronologicalCertificate.FixedPoint
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

structure Frame (ι τ : Type*) where
  U : ℕ
  U_pos : 0 < U
  S : ℕ
  S_pos : 0 < S
  theta : ℕ
  theta_ge : U ≤ theta
  Y : ℕ → ℕ
  F : ℕ → ι → ℕ
  E : ℕ → ℕ
  state : ℕ → ι
  H : τ → ℕ
  W : τ → ι → ι → ℕ
  C : ℝ
  mu : ℝ
  HP : ℕ
  root : ℕ

def Frame.real {ι τ : Type*} (d : Frame ι τ) : Data ι τ where
  Y j := (d.Y j:ℝ)/d.U
  F j i := (d.F j i:ℝ)/d.U
  E j := (d.E j:ℝ)/d.U
  state := d.state
  D := (d.theta:ℝ)/d.U
  H t := d.H t
  W t i k := (d.W t i k:ℝ)/d.S
  C := d.C
  mu := d.mu
  HP := d.HP
  root := d.root

structure Row where
  length : ℕ
  length_pos : 0 < length
  ceiling : ℕ
  rises : ℕ
  errorUnits : ℕ

def Row.real (q : Row) (U : ℕ) : Window where
  length := q.length
  length_pos := q.length_pos
  ceiling := q.ceiling
  rises := q.rises
  error := (q.errorUnits:ℝ)/U

private theorem positive_cast {n : ℕ} (h : 0 < n) : (0:ℝ) < n := by
  exact_mod_cast h

private theorem scaled_le {U a b : ℕ} (h : a ≤ b) :
    (a:ℝ)/U ≤ (b:ℝ)/U :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg U)

private theorem mul_scaled {U S a b c : ℕ} (hU : 0 < U) (hS : 0 < S)
    (h : a*b ≤ S*c) :
    (a:ℝ)/S*((b:ℝ)/U) ≤ (c:ℝ)/U := by
  have hUr := positive_cast hU
  have hSr := positive_cast hS
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hSr hUr) hUr).2
  have hh : (a:ℝ)*(b:ℝ) ≤ (S:ℝ)*(c:ℝ) := by exact_mod_cast h
  have ht := mul_le_mul_of_nonneg_right hh hUr.le
  nlinarith only [ht]

private theorem root_scaled {U r y : ℕ} (hU : 0 < U) (h : r*U ≤ y) :
    (r:ℝ) ≤ (y:ℝ)/U := by
  apply (le_div_iff₀ (positive_cast hU)).2
  exact_mod_cast h

private theorem matrix_reset_scaled {U a b c : ℕ} (h : a*b ≤ c) :
    (a:ℝ)/U*(b:ℝ) ≤ (c:ℝ)/U := by
  have hh := scaled_le (U:=U) h
  push_cast at hh
  convert hh using 1; ring

private theorem window_scaled {U theta y z : ℕ} (hU : 0 < U)
    (htheta : U ≤ theta) (q : Row)
    (h : y+q.length*U ≥ z+(theta-U)*q.rises+q.errorUnits) :
    (z:ℝ)/U+((theta:ℝ)/U-1)*(q.rises:ℝ)-(q.length:ℝ)+
      (q.errorUnits:ℝ)/U ≤ (y:ℝ)/U := by
  have hUr := positive_cast hU
  have hh := scaled_le (U:=U) h
  push_cast [Nat.cast_sub htheta] at hh
  have he₁ : ((z:ℝ)+((theta:ℝ)-(U:ℝ))*(q.rises:ℝ)+(q.errorUnits:ℝ))/U =
      (z:ℝ)/U+((theta:ℝ)/U-1)*(q.rises:ℝ)+(q.errorUnits:ℝ)/U := by
    field_simp
  have he₂ : ((y:ℝ)+(q.length:ℝ)*(U:ℝ))/U = (y:ℝ)/U+(q.length:ℝ) := by
    field_simp
  rw [he₁,he₂] at hh
  linarith only [hh]

structure Raw {ι τ : Type*} (M : ℕ) (d : Frame ι τ) (rows : List Row) : Prop where
  root : d.root*d.U ≤ d.Y 0
  step : ∀ j,0 < j → j ≤ M →
    (d.theta*d.Y (j-1) ≤ d.U*d.Y j) ∨
    (∃ q∈rows,q.length ≤ j ∧ d.Y (j-q.length) ≤ q.ceiling*d.U ∧
      d.Y j+q.length*d.U ≥ d.Y (j-q.length)+(d.theta-d.U)*q.rises+q.errorUnits)

/-- No rounding assumption is supplied: cross-multiplied natural-number
comparisons imply the real raw-window certificate. -/
theorem raw_sound {ι τ : Type*} (M : ℕ) (d : Frame ι τ) (rows : List Row)
    (h : Raw M d rows) : RawCertificate M d.real (rows.map (fun q => q.real d.U)) := by
  constructor
  · exact root_scaled d.U_pos h.root
  · intro j hj hM
    rcases h.step j hj hM with he | ⟨q,hq,hqj,hceiling,hwindow⟩
    · exact Or.inl (mul_scaled d.U_pos d.U_pos he)
    · apply Or.inr
      refine ⟨q.real d.U,List.mem_map.mpr ⟨q,hq,rfl⟩,hqj,?_,?_⟩
      · change (d.Y (j-q.length):ℝ)/d.U ≤ (q.ceiling:ℝ)
        apply (div_le_iff₀ (positive_cast d.U_pos)).2
        exact_mod_cast hceiling
      · change (d.Y (j-q.length):ℝ)/d.U+
          (((d.theta:ℝ)/d.U-1)*(q.rises:ℝ)-(q.length:ℝ)+(q.errorUnits:ℝ)/d.U) ≤
          (d.Y j:ℝ)/d.U
        have hh := window_scaled d.U_pos d.theta_ge q hwindow
        linarith only [hh]

private theorem restart_scaled {ι τ : Type*} (d : Frame ι τ) (P : ℕ → ℕ)
    (t j z : ℕ) (hP : d.C*d.mu^(j-t) ≤ (P (j-t):ℝ)/d.U)
    (h : P (j-t)*max (d.E t) (d.theta*d.HP) ≤ d.U*z) :
    restart d.real t j ≤ (z:ℝ)/d.U := by
  change d.C*d.mu^(j-t)*max ((d.E t:ℝ)/d.U)
    ((d.theta:ℝ)/d.U*(d.HP:ℝ)) ≤ (z:ℝ)/d.U
  let b := max (d.E t) (d.theta*d.HP)
  have hleft : (d.E t:ℝ)/d.U ≤ (b:ℝ)/d.U := scaled_le (Nat.le_max_left _ _)
  have hright : (d.theta:ℝ)/d.U*(d.HP:ℝ) ≤ (b:ℝ)/d.U :=
    matrix_reset_scaled (Nat.le_max_right _ _)
  have hmax := max_le hleft hright
  have hz : (0:ℝ) ≤ max ((d.E t:ℝ)/d.U) ((d.theta:ℝ)/d.U*(d.HP:ℝ)) := by positivity
  have hpz : (0:ℝ) ≤ (P (j-t):ℝ)/d.U := by positivity
  exact (mul_le_mul hP hmax hz hpz).trans
    (mul_scaled d.U_pos d.U_pos h)

structure Clock {ι τ : Type*} (M : ℕ) (d : Frame ι τ) (P : ℕ → ℕ) : Prop where
  rootF : d.root*d.U ≤ d.F 0 (d.state 0)
  rootE : d.root*d.U ≤ d.E 0
  first : ∀ j,0 < j → j ≤ M → ∀ k,min (d.Y j) (d.root*d.U) ≤ d.F j k
  clock : ∀ j,0 < j → j ≤ M → ∀ k,
    (d.Y j ≤ d.F j k) ∨
    (∀ b,b < j → ∀ i,d.theta*d.F b i ≤ d.U*d.F j k) ∨
    (∃ t,d.theta*d.H t ≤ d.F j k ∧
      ∀ b,b < j → ∀ i,d.W t i k*d.F b i ≤ d.S*d.F j k) ∨
    (∃ t,t < j ∧ P (j-t)*max (d.E t) (d.theta*d.HP) ≤ d.U*d.F j k)
  carry : ∀ j,0 < j → j ≤ M →
    (∃ t,t < j ∧ P (j-t)*max (d.E t) (d.theta*d.HP) ≤ d.U*d.E j) ∨
    (d.E (j-1) ≤ d.E j ∧ ∀ i,d.F j i ≤ d.E j)

/-- The numeric first-trough, memory, threshold-reset and strictly-earlier
restart alternatives imply the real chronological certificate. -/
theorem clock_sound {ι τ : Type*} (M : ℕ) (d : Frame ι τ) (P : ℕ → ℕ)
    (hP : ∀ n,n ≤ M → d.C*d.mu^n ≤ (P n:ℝ)/d.U) (h : Clock M d P) :
    Certificate M d.real := by
  constructor
  · exact root_scaled d.U_pos h.rootF
  · exact root_scaled d.U_pos h.rootE
  · intro j hj hM k
    rcases le_total (d.Y j) (d.root*d.U) with ha | hb
    · have hh : d.Y j ≤ d.F j k := by simpa only [min_eq_left ha] using h.first j hj hM k
      exact (min_le_left _ _).trans (scaled_le hh)
    · have hh : d.root*d.U ≤ d.F j k := by simpa only [min_eq_right hb] using h.first j hj hM k
      exact (min_le_right _ _).trans (root_scaled d.U_pos hh)
  · intro j hj hM k
    rcases h.clock j hj hM k with hr | he | hm | hs
    · exact Or.inl (scaled_le hr)
    · exact Or.inr (Or.inl (fun b hb i => mul_scaled d.U_pos d.U_pos (he b hb i)))
    · apply Or.inr;apply Or.inr;apply Or.inl
      obtain ⟨t,hreset,hmat⟩ := hm
      exact ⟨t,matrix_reset_scaled hreset,fun b hb i => mul_scaled d.U_pos d.S_pos (hmat b hb i)⟩
    · apply Or.inr;apply Or.inr;apply Or.inr
      obtain ⟨t,htj,hcap⟩ := hs
      exact ⟨t,htj,restart_scaled d P t j _ (hP (j-t) (by omega)) hcap⟩
  · intro j hj hM
    rcases h.carry j hj hM with ⟨t,htj,hcap⟩ | ⟨hprev,hstates⟩
    · exact Or.inl ⟨t,htj,restart_scaled d P t j _ (hP (j-t) (by omega)) hcap⟩
    · exact Or.inr ⟨scaled_le hprev,fun i => scaled_le (hstates i)⟩

structure Alpha (ι : Type*) where
  num : ι → ℕ
  den : ι → ℕ
  den_pos : ∀ i,0 < den i
  num_le : ∀ i,num i ≤ den i

def Alpha.real {ι : Type*} (a : Alpha ι) (i : ι) : ℝ := (a.num i:ℝ)/a.den i

theorem alpha_le_one {ι : Type*} (a : Alpha ι) (i : ι) : a.real i ≤ 1 := by
  apply (div_le_iff₀ (positive_cast (a.den_pos i))).2
  simpa only [one_mul] using (show (a.num i:ℝ) ≤ (a.den i:ℝ) by exact_mod_cast a.num_le i)

structure Charge {ι τ : Type*} (M : ℕ) (d : Frame ι τ)
    (a : Alpha ι) (R : ℕ → ℕ) : Prop where
  one : ∀ j,j ≤ M → d.U ≤ R j
  bound : ∀ j,j ≤ M → (d.E j ≤ R j) ∨
    (∀ i,(a.den i-a.num i)*d.F j i ≤ a.den i*R j)

/-- Rational state-bin rewards and the carried-clock alternative imply
the actual real-valued charge certificate, with no rounding premise. -/
theorem charge_sound {ι τ : Type*} (M : ℕ) (d : Frame ι τ)
    (a : Alpha ι) (R : ℕ → ℕ) (h : Charge M d a R) :
    (∀ j,j ≤ M → 1 ≤ (R j:ℝ)/d.U) ∧
    (∀ j,j ≤ M → (d.real.E j ≤ (R j:ℝ)/d.U) ∨
      (∀ i,(1-a.real i)*d.real.F j i ≤ (R j:ℝ)/d.U)) := by
  constructor
  · intro j hj
    have hh : 1*d.U ≤ R j := by simpa only [one_mul] using h.one j hj
    exact root_scaled d.U_pos hh
  · intro j hj
    rcases h.bound j hj with he | hs
    · exact Or.inl (scaled_le he)
    · apply Or.inr
      intro i
      have he : 1-(a.num i:ℝ)/a.den i = ((a.den i-a.num i:ℕ):ℝ)/a.den i := by
        rw [Nat.cast_sub (a.num_le i)]
        have hp := positive_cast (a.den_pos i)
        field_simp
      change (1-(a.num i:ℝ)/a.den i)*((d.F j i:ℝ)/d.U) ≤ (R j:ℝ)/d.U
      rw [he]
      exact mul_scaled d.U_pos (a.den_pos i) (hs i)

/-- The verifier's upward rounding is exactly the cross-product test.
This applies to every natural numerator and every positive integer scale. -/
theorem rounded_le_iff {U n z : ℕ} (hU : 0 < U) :
    ⌈(n:ℝ)/U⌉₊ ≤ z ↔ n ≤ U*z := by
  have hUr := positive_cast hU
  constructor
  · intro h
    have hz : (n:ℝ)/U ≤ (z:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have hh := (div_le_iff₀ hUr).mp hz
    have ht : (n:ℝ) ≤ (U:ℝ)*(z:ℝ) := by nlinarith only [hh]
    exact_mod_cast ht
  · intro h
    have hh : (n:ℝ) ≤ (U:ℝ)*(z:ℝ) := by exact_mod_cast h
    have hz : (n:ℝ)/U ≤ (z:ℝ) := (div_le_iff₀ hUr).mpr (by nlinarith only [hh])
    have ht := Nat.ceil_mono hz
    simpa using ht

#print axioms raw_sound
#print axioms clock_sound
#print axioms alpha_le_one
#print axioms charge_sound
#print axioms rounded_le_iff
end
end CollatzConjecture.ChronologicalCertificate.FixedPoint
