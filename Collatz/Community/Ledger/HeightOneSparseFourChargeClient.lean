import Collatz.Community.Ledger.HeightOneSparseFourCharge

namespace CollatzConjecture.HeightOneSparseFourChargeClient
open HeightOneSparseFourCharge
open HeightOneSparseJacobiOriginal (OnShell)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

def charge : Port → Fin 8 → ℤ
  | .m41 => ![33,33,0,0,25938682677,25938682677,20454405560,20454405560]
  | .m44 => ![3,3,0,0,118618709545,118618709545,95776700076,95776700076]
  | .s201 => ![489,489,0,0,75264826547124139062701541442247237577454123953288,75264826547124139062701541442247237577454123953288,3651101546588455544328850869880407188889418364603,3651101546588455544328850869880407188889418364603]
  | .c254 => ![399,399,0,0,38199939042591163099652652142259557682377933379972994157022683,38199939042591163099652652142259557682377933379972994157022683,22779817705177990895559131309491607117244456999803821001217372,22779817705177990895559131309491607117244456999803821001217372]

theorem physical_shell (p : Port) : OnShell (charge p) (start p) := by
  cases p <;> simp [charge,OnShell,Fin.sum_univ_succ,start] <;> decide +kernel

theorem sparse_step : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Hits b) := remaining

#print axioms physical_shell
#print axioms sparse_step
end CollatzConjecture.HeightOneSparseFourChargeClient
