import Collatz.Community.Ledger.PreparedActualWarmCylinderNow
import Collatz.Community.Ledger.HybridLowerTiltWarmNow

namespace CollatzConjecture.PreparedActualTiltCylinderNow
open Function SymbolicAffineFairBits SymbolicAffinePotential
open SymbolicSurvivalDirectNow SymbolicFiniteFailureNow SymbolicFiniteWordMassNow
open SymbolicPreparedFailureMassNow
open SymbolicCompactTrialNow PreparedActualTailNow PreparedActualWarmTailNow
open HybridLowerTiltWarmNow
open private prefix_bounded from Collatz.Community.Ledger.PreparedAffineLinear
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

private theorem oriented (A z m p₀ q J v N H B : ℕ) (bias : ℝ) (hA : A=1+8*z) (hz : z%2=1)
    (hN : N%2=1) (hpq : p₀ ≤ q) (hgap : q-p₀ ≤ m+3+J)
    (f g : ℕ → ℕ) (C D : ℤ)
    (hClo : -17*(3:ℤ)^(m+3) ≤ C) (hChi : C ≤ 3^(m+3))
    (hDlo : -17*(3:ℤ)^(m+3) ≤ D) (hDhi : D ≤ 3^(m+3))
    (hf : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=3^p₀*(A:ℤ)^(2^m*i)+C)
    (hg : ∀ i : ℕ, (2:ℤ)^(m+3)*(g i:ℤ)=3^q*(A:ℤ)^(2^m*i)+D)
    (hH : 0 < H) (hB : 157≤B) (hb : 0<bias) (hb' : bias≤1/512)
    (hclock : 16*((9*(m+3)+J:ℕ):ℝ)≤bias*(H:ℝ))
    (hsize : 256≤bias^2*(H:ℝ)) :
    ∃ R : Finset ℕ, (∀ j ∈ R, j < 2^(8*(m+3)+(H+B))) ∧
      3/(64*(2:ℝ)^B*(1+bias^2)^H)≤1-(R.card:ℝ)/(2:ℝ)^(8*(m+3)+(H+B)) ∧
      ∀ i : ℕ, i%2^(8*(m+3)+(H+B)) ∉ R →
        shortcutStep^[8*(m+3)+(H+B)] (f (v+N*i)) = shortcutStep^[8*(m+3)+(H+B)] (g (v+N*i)) := by
  let k := q-p₀
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p₀*3^k := by
    rw [←pow_add,show p₀+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=D-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    dsimp [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ i : ℕ, (g i:ℤ)=3^k*(f i:ℤ)+e := by
    intro i
    have h0 := hf i
    have h1 := hg i
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g i:ℤ)=(2:ℤ)^(m+3)*(3^k*(f i:ℤ)+e) := by
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  let L := m+3
  let Q : ℝ := (3:ℝ)^k
  let S : ℝ := (3:ℝ)^L
  let P : ℝ := (2:ℝ)^L
  have qp : 0 < Q := by dsimp [Q]; positivity
  have sp : 0 < S := by dsimp [S]; positivity
  have pp : 0 < P := by dsimp [P]; positivity
  have q1 : 1 ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
  have qs : S ≤ Q*S := by
    have h := mul_le_mul_of_nonneg_right q1 sp.le
    simpa only [one_mul] using h
  have cLower : -17*S ≤ (C:ℝ) := by dsimp [S,L];exact_mod_cast hClo
  have cUpper : (C:ℝ) ≤ S := by dsimp [S,L];exact_mod_cast hChi
  have dLower : -17*S ≤ (D:ℝ) := by dsimp [S,L];exact_mod_cast hDlo
  have dUpper : (D:ℝ) ≤ S := by dsimp [S,L];exact_mod_cast hDhi
  have prod1 := mul_le_mul_of_nonneg_left cUpper qp.le
  have prod2 := mul_le_mul_of_nonneg_left cLower qp.le
  have prod2' : -17*(Q*S) ≤ Q*(C:ℝ) := by
    calc
      _ = Q*(-17*S) := by ring
      _ ≤ _ := prod2
  have dlo : -18*(Q*S) ≤ (D:ℝ)-Q*(C:ℝ) := by linarith
  have dhi : (D:ℝ)-Q*(C:ℝ) ≤ 18*(Q*S) := by linarith
  have hconst : P*(e:ℝ)=(D:ℝ)-Q*(C:ℝ) := by
    dsimp [P,Q,L]
    exact_mod_cast hconstant
  have ha : |P*(e:ℝ)| ≤ 18*(Q*S) := abs_le.mpr ⟨by rw [hconst];linarith [dlo],by rw [hconst];exact dhi⟩
  rw [abs_mul,abs_of_pos pp] at ha
  have hscaled : |(e:ℝ)| ≤ (18*(Q*S))/P := by
    apply (le_div_iff₀ pp).2
    linarith
  let s : State := (k,e)
  have hV : V s ≤ Real.sqrt (18*(3/2:ℝ)^L) := by
    unfold V carry
    change Real.sqrt |(e:ℝ)/Q| ≤ Real.sqrt _
    apply Real.sqrt_le_sqrt
    rw [abs_div,abs_of_pos qp]
    calc
      _ ≤ ((18*(Q*S))/P)/Q := div_le_div_of_nonneg_right hscaled qp.le
      _ = 18*(S/P) := by field_simp [pp.ne',qp.ne'] <;> ring
      _ = _ := by dsimp [S,P]; rw [div_pow]
  have ho : (3:ℕ)^p₀%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=((3:ℕ)^p₀:ℤ)*(A:ℤ)^(2^m*i)+C := by
    intro i
    push_cast
    exact hf i
  let F : ℕ → ℤ := fun i => f (v+N*i)
  have delta : Delta F :=
    odd_stride (fun i => (f i:ℤ)) (PreparedQuotientPhase.quotient_delta A z (3^p₀) m C
      (fun i => (f i:ℤ)) hA hz ho hcast) v N hN
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  let M := 8*(m+3)+(H+B)
  let R := badPhases F delta s M
  refine ⟨R,badPhases_lt F delta s M,?_,?_⟩
  · change 3/(64*(2:ℝ)^B*(1+bias^2)^H)≤1-(R.card:ℝ)/(2:ℝ)^M
    dsimp only [R]
    rw [badPhases_card,bad_mass]
    exact warm_absorption (m+3) J H B s bias hgap (by simpa [L] using hV)
      hb hb' hH hB hclock hsize
  · intro i hi
    have hh : SymbolicAffineMerger.step^[M] (F i) = SymbolicAffineMerger.step^[M] (other s (F i)) := by
      by_contra hn
      have hm : i ∈ failures F s M (i+1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
      have hb := failures_subset F delta s M (i+1) hm
      exact hi (Finset.mem_filter.mp hb).2
    have hr : other s (F i)=(g (v+N*i):ℤ) := by
      change 3^k*(f (v+N*i):ℤ)+e=(g (v+N*i):ℤ)
      exact (hrel _).symm
    rw [hr] at hh
    change SymbolicAffineMerger.step^[M] (f (v+N*i):ℤ) = _ at hh
    rw [natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] at hh
    exact_mod_cast hh

/-- The good fraction is an exact lower bound for whole residue classes,
with a fixed cleanup clock and the finite quadratic tilt penalty. -/
theorem prepared_tilt_cylinders (A z b c D E m J v N H B : ℕ) (bias : ℝ)
    (hA : A=1+8*z) (hz : z%2=1) (hD : D ≤ 3^b) (hE : E ≤ 3^c)
    (hd : D ≤ 17) (he : E ≤ 17) (hbc : b ≤ c+J) (hcb : c ≤ b+J)
    (hN : N%2=1) (hH : 0 < H) (hB : 157≤B) (hb : 0<bias) (hb' : bias≤1/512)
    (hclock : 16*((9*(m+3)+J:ℕ):ℝ)≤bias*(H:ℝ))
    (hsize : 256≤bias^2*(H:ℝ)) :
    ∃ R : Finset ℕ, (∀ j ∈ R, j < 2^(8*(m+3)+(H+B))) ∧
      3/(64*(2:ℝ)^B*(1+bias^2)^H)≤1-(R.card:ℝ)/(2:ℝ)^(8*(m+3)+(H+B)) ∧
      ∀ i : ℕ, i%2^(8*(m+3)+(H+B)) ∉ R →
        shortcutStep^[m+3+(8*(m+3)+(H+B))] (3^b*A^(2^m*(v+N*i))-D) =
        shortcutStep^[m+3+(8*(m+3)+(H+B))] (3^c*A^(2^m*(v+N*i))-E) := by
  obtain ⟨p₀,C,hp1,hp2,hcl,hcu,hf⟩ := prefix_bounded A z b D m hA hz hD hd
  obtain ⟨q,F,hq1,hq2,hfl,hfu,hg⟩ := prefix_bounded A z c E m hA hz hE he
  let f := fun i : ℕ => shortcutStep^[m+3] (3^b*A^(2^m*i)-D)
  let g := fun i : ℕ => shortcutStep^[m+3] (3^c*A^(2^m*i)-E)
  have eqL (i : ℕ) : shortcutStep^[m+3+(8*(m+3)+(H+B))] (3^b*A^(2^m*(v+N*i))-D) =
      shortcutStep^[8*(m+3)+(H+B)] (f (v+N*i)) := by
    rw [show m+3+(8*(m+3)+(H+B))=(8*(m+3)+(H+B))+(m+3) by omega]
    rw [Function.iterate_add_apply] <;> rfl
  have eqR (i : ℕ) : shortcutStep^[m+3+(8*(m+3)+(H+B))] (3^c*A^(2^m*(v+N*i))-E) =
      shortcutStep^[8*(m+3)+(H+B)] (g (v+N*i)) := by
    rw [show m+3+(8*(m+3)+(H+B))=(8*(m+3)+(H+B))+(m+3) by omega]
    rw [Function.iterate_add_apply] <;> rfl
  rcases le_total p₀ q with h|h
  · obtain ⟨R,hR,hB,hgood⟩ := oriented A z m p₀ q J v N H B bias hA hz hN h (by omega)
      f g C F hcl hcu hfl hfu hf hg hH hB hb hb' hclock hsize
    refine ⟨R,hR,hB,?_⟩
    intro i hi
    exact (eqL i).trans ((hgood i hi).trans (eqR i).symm)
  · obtain ⟨R,hR,hB,hgood⟩ := oriented A z m q p₀ J v N H B bias hA hz hN h (by omega)
      g f F C hfl hfu hcl hcu hg hf hH hB hb hb' hclock hsize
    refine ⟨R,hR,hB,?_⟩
    intro i hi
    exact (eqL i).trans ((hgood i hi).symm.trans (eqR i).symm)

#print axioms prepared_tilt_cylinders
end
end CollatzConjecture.PreparedActualTiltCylinderNow
