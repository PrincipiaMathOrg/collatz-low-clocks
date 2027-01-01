import Collatz.Community.Ledger.PreparedUpperExactContactCylinderNow
import Collatz.Community.Ledger.PreparedGaussianHitNow

namespace CollatzConjecture.PreparedUpperExactGapPhasesNow
open Function
open PreparedActualTailNow SymbolicAffineFairBits SymbolicFiniteFailureNow
open PreparedUpperExactContactCylinderNow PreparedGaussianHitNow
open PreparedPureUpperSharpNow (U)
open PureUpperMersenneEntry (b)
open private periodic_power from Collatz.Community.Ledger.PreparedDyadicPhases
open private capped_iff from Collatz.Community.Ledger.PreparedUpperExactContactCylinderNow
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

/-- Preserve the exact leading exponent, rather than only the
interval of possible exponents after the prepared prefix. -/
private theorem prefix_exact (A z c D m : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hD : D≤3^c) :
    ∃ C : ℤ, ∀ v : ℕ,
      (2:ℤ)^(m+3)*(shortcutStep^[m+3] (3^c*A^(2^m*v)-D):ℤ)
        =3^(c+shortcutOddCount (m+3) (3^c-D))*(A:ℤ)^(2^m*v)+C := by
  let L := m+3
  let x := (3:ℕ)^c-D
  let o := shortcutOddCount L x
  let C := (2:ℤ)^L*(shortcutStep^[L] x:ℤ)-3^(c+o)
  refine ⟨C,?_⟩
  intro v
  obtain ⟨u,_,hu⟩ := PreparedDyadicPhases.dyadic_power A z hA hz m
  obtain ⟨w,hw⟩ := periodic_power A (2^m) (2^L) u hu v
  have hstart : (3:ℕ)^c*A^(2^m*v)-D=x+2^L*(3^c*w) := by
    rw [hw,Nat.mul_add,Nat.mul_one,show 3^c*(2^L*w)=2^L*(3^c*w) by ring]
    dsimp [x]
    omega
  change (2:ℤ)^L*(shortcutStep^[L] (3^c*A^(2^m*v)-D):ℤ)
    =3^(c+o)*(A:ℤ)^(2^m*v)+C
  rw [hstart,shortcutIterate_add_two_pow_mul]
  have hw' : (A:ℤ)^(2^m*v)=1+2^L*(w:ℤ) := by exact_mod_cast hw
  push_cast
  change (2:ℤ)^L*((shortcutStep^[L] x:ℤ)+3^o*(3^c*(w:ℤ)))=_
  rw [hw',pow_add (3:ℤ) c o]
  dsimp only [C]
  rw [pow_add (3:ℤ) c o]
  ring

/-- Exact Gaussian mass, provided physical contact propagates by a
full residual dyadic period. There is no finite sample error. -/
private theorem oriented_period (A z m N p q H : ℕ)
    (hA : A=1+8*z) (hz : z%2=1) (hN : N%2=1) (hpq : p≤q) (hH : 0<H)
    (f g : ℕ → ℕ) (C E : ℤ)
    (hf : ∀ v : ℕ, (2:ℤ)^(m+3)*(f v:ℤ)=3^p*(A:ℤ)^(2^m*v)+C)
    (hg : ∀ v : ℕ, (2:ℤ)^(m+3)*(g v:ℤ)=3^q*(A:ℤ)^(2^m*v)+E)
    (hprop : ∀ i : ℕ, shortcutStep^[H] (f (N*i))=shortcutStep^[H] (g (N*i)) →
      shortcutStep^[H] (f (N*(i+2^H)))=shortcutStep^[H] (g (N*(i+2^H)))) :
    1-((physicalFailures (fun i => f (N*i)) (fun i => g (N*i)) H (2^H)).card:ℝ)/
        (2:ℝ)^H ≤ Real.exp (-((q-p:ℕ):ℝ)^2/(2*(H:ℝ))) := by
  let k := q-p
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p*3^k := by rw [←pow_add,show p+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=E-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    dsimp only [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ v : ℕ, (g v:ℤ)=3^k*(f v:ℤ)+e := by
    intro v
    have h0 := hf v
    have h1 := hg v
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g v:ℤ)=(2:ℤ)^(m+3)*(3^k*(f v:ℤ)+e) := by
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  let s : State := (k,e)
  let Q : ℕ → ℤ := fun i => f (N*i)
  have ho : (3:ℕ)^p%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=((3:ℕ)^p:ℤ)*(A:ℤ)^(2^m*i)+C := by
    intro i
    push_cast
    exact hf i
  have hδ : Delta Q := by
    simpa only [zero_add] using odd_stride (fun i => (f i:ℤ)) (PreparedQuotientPhase.quotient_delta A z (3^p) m C
      (fun i => (f i:ℤ)) hA hz ho hcast) 0 N hN
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  have hr (i : ℕ) : other s (Q i)=(g (N*i):ℤ) := by
    change 3^k*(f (N*i):ℤ)+e=(g (N*i):ℤ)
    exact (hrel _).symm
  have hprop' : ∀ i : ℕ, SymbolicAffineMerger.step^[H] (Q i)=SymbolicAffineMerger.step^[H] (other s (Q i)) →
      SymbolicAffineMerger.step^[H] (Q (i+2^H))=SymbolicAffineMerger.step^[H] (other s (Q (i+2^H))) := by
    intro i hi
    rw [hr] at hi ⊢
    dsimp only [Q] at hi ⊢
    rw [natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] at hi ⊢
    exact_mod_cast hprop i (by exact_mod_cast hi)
  have hset : physicalFailures (fun i => f (N*i)) (fun i => g (N*i)) H (2^H)=
      SymbolicPreparedFailureMassNow.failures Q s H (2^H) := by
    ext i
    simp only [physicalFailures,SymbolicPreparedFailureMassNow.failures,Finset.mem_filter]
    rw [hr]
    dsimp only [Q]
    rw [natCast_shortcutIterate hstep,natCast_shortcutIterate hstep]
    simp
  rw [hset,exact_period_mass Q hδ s H hprop']
  exact gaussian_hit_gap s k H le_rfl hH

/-- Whole-period prepared upper failure mass, with the exact gap
after the prefix and either orientation of the leading exponents. -/
theorem upper_exact_gap_gaussian (m H r N c : ℕ)
    (hr : m+3+H≤r) (hc : 1≤c) (hN : N%2=1) (hH : 0<H) :
    let L := m+3
    let p := b r+shortcutOddCount L (U r)
    let q := c+shortcutOddCount L (3^c-1)
    let F := physicalFailures (fun i => U (r+2^m*N*i))
      (fun i => 3^(c+42*(2^m*N*i))-1) (L+H) (2^H)
    1-(F.card:ℝ)/(2:ℝ)^H ≤ Real.exp (-((max p q-min p q:ℕ):ℝ)^2/(2*(H:ℝ))) := by
  let A : ℕ := 3^42
  let z : ℕ := (A-1)/8
  let L := m+3
  let p := b r+shortcutOddCount L (U r)
  let q := c+shortcutOddCount L (3^c-1)
  let f := fun v : ℕ => shortcutStep^[L] (U (r+2^m*v))
  let g := fun v : ℕ => shortcutStep^[L] (3^(c+42*(2^m*v))-1)
  have hA : A=1+8*z := by decide +kernel
  have hz : z%2=1 := by decide +kernel
  have h17 : 17≤(3:ℕ)^(b r) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b r by unfold b;omega)
    omega
  have h1 : 1≤(3:ℕ)^c := by
    have hp : 0<(3:ℕ)^c := by positivity
    omega
  have hx (v : ℕ) : U (r+2^m*v)=3^(b r)*A^(2^m*v)-17 := by
    unfold U b
    rw [show 517+42*(r+2^m*v)=517+42*r+42*(2^m*v) by ring,pow_add,pow_mul]
  have hy (v : ℕ) : (3:ℕ)^(c+42*(2^m*v))-1=3^c*A^(2^m*v)-1 := by
    rw [pow_add,pow_mul]
  obtain ⟨C,hC⟩ := prefix_exact A z (b r) 17 m hA hz h17
  obtain ⟨E,hE⟩ := prefix_exact A z c 1 m hA hz h1
  have hf : ∀ v : ℕ, (2:ℤ)^(m+3)*(f v:ℤ)=3^p*(A:ℤ)^(2^m*v)+C := by
    intro v
    dsimp only [f,p,L,U]
    have hh := hC v
    rw [←hx] at hh
    exact hh
  have hg : ∀ v : ℕ, (2:ℤ)^(m+3)*(g v:ℤ)=3^q*(A:ℤ)^(2^m*v)+E := by
    intro v
    dsimp only [g,q,L]
    rw [hy]
    exact hE v
  have hprop : ∀ i : ℕ, shortcutStep^[H] (f (N*i))=shortcutStep^[H] (g (N*i)) →
      shortcutStep^[H] (f (N*(i+2^H)))=shortcutStep^[H] (g (N*(i+2^H))) := by
    intro i hi
    have hphase : i%2^H=(i+2^H)%2^H := by rw [Nat.add_mod];simp
    have h := capped_phase_iff m H r N c i (i+2^H) hr hc hphase
    rw [capped_iff _ _ _ (by omega),capped_iff _ _ _ (by omega)] at h
    rw [show m+3+H=H+L by dsimp [L];omega] at h
    simp only [iterate_add_apply] at h
    dsimp only [f,g,L] at hi ⊢
    simpa only [Nat.mul_assoc] using h.mp (by simpa only [Nat.mul_assoc] using hi)
  have hset : physicalFailures (fun i => U (r+2^m*N*i))
      (fun i => 3^(c+42*(2^m*N*i))-1) (L+H) (2^H)=
      physicalFailures (fun i => f (N*i)) (fun i => g (N*i)) H (2^H) := by
    ext i
    simp only [physicalFailures,Finset.mem_filter]
    rw [show L+H=H+L by omega]
    simp only [iterate_add_apply,f,g,Nat.mul_assoc]
  change 1-((physicalFailures _ _ _ _).card:ℝ)/(2:ℝ)^H ≤ _
  rw [hset]
  change _ ≤ Real.exp (-((max p q-min p q:ℕ):ℝ)^2/(2*(H:ℝ)))
  rcases le_total p q with hpq|hqp
  · rw [max_eq_right hpq,min_eq_left hpq]
    exact oriented_period A z m N p q H hA hz hN hpq hH f g C E hf hg hprop
  · rw [max_eq_left hqp,min_eq_right hqp,physicalFailures_comm]
    exact oriented_period A z m N q p H hA hz hN hqp hH g f E C hg hf
      (fun i hi => (hprop i hi.symm).symm)

#print axioms upper_exact_gap_gaussian
end
end CollatzConjecture.PreparedUpperExactGapPhasesNow
