import Collatz.Community.Ledger.Minima181RawHeightPart0
import Collatz.Community.Ledger.Minima181RawHeightPart1
import Collatz.Community.Ledger.Minima181CostData
/-! Complete literal raw-height recurrence certificates for every frozen181 root.
Original181 data/window authors and C9 FixedPoint/raw_sound retain credit.
Actual window validity, other profiles and physical/growth estimates remain separate. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181RawHeights
open ChronologicalCertificate Minima181Costs Minima181RawCore
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false
def heights : Profile → Array ℕ
  | .r72 => Minima181RawHeightPart0.Y72
  | .r73 => Minima181RawHeightPart0.Y73
  | .r74 => Minima181RawHeightPart0.Y74
  | .r75 => Minima181RawHeightPart0.Y75
  | .r76 => Minima181RawHeightPart0.Y76
  | .r77 => Minima181RawHeightPart0.Y77
  | .r78 => Minima181RawHeightPart0.Y78
  | .r79 => Minima181RawHeightPart1.Y79
  | .r80 => Minima181RawHeightPart1.Y80
  | .r81 => Minima181RawHeightPart1.Y81
  | .r82 => Minima181RawHeightPart1.Y82
  | .r87 => Minima181RawHeightPart1.Y87
  | .r89 => Minima181RawHeightPart1.Y89
  | .r345 => Minima181RawHeightPart1.Y345
def choices : Profile → Array ℕ
  | .r72 => Minima181RawHeightPart0.choice72
  | .r73 => Minima181RawHeightPart0.choice73
  | .r74 => Minima181RawHeightPart0.choice74
  | .r75 => Minima181RawHeightPart0.choice75
  | .r76 => Minima181RawHeightPart0.choice76
  | .r77 => Minima181RawHeightPart0.choice77
  | .r78 => Minima181RawHeightPart0.choice78
  | .r79 => Minima181RawHeightPart1.choice79
  | .r80 => Minima181RawHeightPart1.choice80
  | .r81 => Minima181RawHeightPart1.choice81
  | .r82 => Minima181RawHeightPart1.choice82
  | .r87 => Minima181RawHeightPart1.choice87
  | .r89 => Minima181RawHeightPart1.choice89
  | .r345 => Minima181RawHeightPart1.choice345
theorem checked (p : Profile) : valid (root p) (heights p) (choices p)=true := by
  cases p with
  | r72 => exact Minima181RawHeightPart0.checked72
  | r73 => exact Minima181RawHeightPart0.checked73
  | r74 => exact Minima181RawHeightPart0.checked74
  | r75 => exact Minima181RawHeightPart0.checked75
  | r76 => exact Minima181RawHeightPart0.checked76
  | r77 => exact Minima181RawHeightPart0.checked77
  | r78 => exact Minima181RawHeightPart0.checked78
  | r79 => exact Minima181RawHeightPart1.checked79
  | r80 => exact Minima181RawHeightPart1.checked80
  | r81 => exact Minima181RawHeightPart1.checked81
  | r82 => exact Minima181RawHeightPart1.checked82
  | r87 => exact Minima181RawHeightPart1.checked87
  | r89 => exact Minima181RawHeightPart1.checked89
  | r345 => exact Minima181RawHeightPart1.checked345

/-- The recorded directed-rounding scalar is a proved upper bound on log(3)/log(2). -/
theorem theta_bound : Real.log 3 / Real.log 2 ≤
    (Minima181RawCore.theta:ℝ)/Minima181RawCore.scale := by
  have hc : Cap169Lattice.log3hi*(Minima181RawCore.scale:ℚ) ≤
      (Minima181RawCore.theta:ℚ)*Cap169Lattice.log2lo := by decide +kernel
  have hcR : (Cap169Lattice.log3hi:ℝ)*(Minima181RawCore.scale:ℝ) ≤
      (Minima181RawCore.theta:ℝ)*(Cap169Lattice.log2lo:ℝ) := by exact_mod_cast hc
  apply (div_le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))
    (show (0:ℝ)<Minima181RawCore.scale from
      Nat.cast_pos.mpr (show 0<Minima181RawCore.scale by decide +kernel))).2
  exact (mul_le_mul_of_nonneg_right Cap169Lattice.log3_bounds.2 (Nat.cast_nonneg _)).trans
    (hcR.trans (mul_le_mul_of_nonneg_left Cap169Lattice.log2_bounds.1 (Nat.cast_nonneg _)))

/-- Every literal raw recurrence is already proved; no inequality or checker hypothesis is supplied. -/
theorem raw (p : Profile) {ι τ : Type*} (d : FixedPoint.Frame ι τ)
    (hU : d.U=Minima181RawCore.scale) (hTheta : d.theta=theta) (hRoot : d.root=root p)
    (hY : ∀ j,j≤180 → d.Y j=value (heights p) j) :
    FixedPoint.Raw 180 d rows :=
  raw_of_checked (root p) (heights p) (choices p) (checked p) d hU hTheta hRoot hY

theorem real_raw (p : Profile) {ι τ : Type*} (d : FixedPoint.Frame ι τ)
    (hU : d.U=Minima181RawCore.scale) (hTheta : d.theta=theta) (hRoot : d.root=root p)
    (hY : ∀ j,j≤180 → d.Y j=value (heights p) j) :
    RawCertificate 180 d.real (rows.map (fun q=>q.real d.U)) :=
  real_raw_of_checked (root p) (heights p) (choices p) (checked p) d hU hTheta hRoot hY

#print axioms checked
#print axioms theta_bound
#print axioms raw
#print axioms real_raw
end CollatzConjecture.Minima181RawHeights
