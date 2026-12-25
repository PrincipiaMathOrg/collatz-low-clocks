import Collatz.Ledger.PowerSignedDepth

/-!
# Check the two signed returns on the existing 72 strata

Each entry stores the common additional time h and two periods with
their odd counts. All period claims are recomputed by the Lean kernel
from the signed raw starts. There are no assumed facts about cycles.
Generate the entries with collatz/code/h1_two_returns.py --lean-data.
-/
namespace CollatzConjecture.PowerSignedWindows
open PowerSignedDepth
set_option maxHeartbeats 64000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

def rule : ℕ → Rule
  | 0 => ⟨51,1,1,3,2⟩
  | 1 => ⟨78,1,1,3,2⟩
  | 2 => ⟨55,11,7,11,7⟩
  | 3 => ⟨57,11,7,1,1⟩
  | 4 => ⟨40,11,7,11,7⟩
  | 5 => ⟨40,11,7,11,7⟩
  | 6 => ⟨59,3,2,3,2⟩
  | 7 => ⟨124,3,2,11,7⟩
  | 8 => ⟨95,1,1,3,2⟩
  | 9 => ⟨124,11,7,1,1⟩
  | 10 => ⟨124,11,7,1,1⟩
  | 11 => ⟨122,11,7,1,1⟩
  | 12 => ⟨143,1,1,3,2⟩
  | 13 => ⟨76,1,1,1,1⟩
  | 14 => ⟨124,11,7,11,7⟩
  | 15 => ⟨124,11,7,11,7⟩
  | 16 => ⟨143,3,2,11,7⟩
  | 17 => ⟨143,1,1,3,2⟩
  | 18 => ⟨206,11,7,1,1⟩
  | 19 => ⟨208,3,2,11,7⟩
  | 20 => ⟨143,3,2,3,2⟩
  | 21 => ⟨152,3,2,3,2⟩
  | 22 => ⟨124,11,7,11,7⟩
  | 23 => ⟨208,11,7,11,7⟩
  | 24 => ⟨208,11,7,3,2⟩
  | 25 => ⟨208,11,7,11,7⟩
  | 26 => ⟨208,3,2,11,7⟩
  | 27 => ⟨208,11,7,11,7⟩
  | 28 => ⟨208,3,2,11,7⟩
  | 29 => ⟨208,11,7,11,7⟩
  | 30 => ⟨208,3,2,11,7⟩
  | 31 => ⟨208,3,2,11,7⟩
  | 32 => ⟨208,11,7,11,7⟩
  | 33 => ⟨120,11,7,11,7⟩
  | 34 => ⟨120,11,7,11,7⟩
  | 35 => ⟨162,3,2,11,7⟩
  | 36 => ⟨200,3,2,3,2⟩
  | 37 => ⟨162,3,2,11,7⟩
  | 38 => ⟨271,1,1,3,2⟩
  | 39 => ⟨306,11,7,3,2⟩
  | 40 => ⟨292,11,7,3,2⟩
  | 41 => ⟨271,1,1,3,2⟩
  | 42 => ⟨200,3,2,3,2⟩
  | 43 => ⟨288,11,7,3,2⟩
  | 44 => ⟨271,1,1,3,2⟩
  | 45 => ⟨387,3,2,3,2⟩
  | 46 => ⟨322,3,2,3,2⟩
  | 47 => ⟨271,1,1,3,2⟩
  | 48 => ⟨387,3,2,11,7⟩
  | 49 => ⟨288,11,7,11,7⟩
  | 50 => ⟨387,3,2,11,7⟩
  | 51 => ⟨288,11,7,11,7⟩
  | 52 => ⟨387,3,2,11,7⟩
  | 53 => ⟨387,11,7,3,2⟩
  | 54 => ⟨288,11,7,11,7⟩
  | 55 => ⟨387,11,7,3,2⟩
  | 56 => ⟨387,3,2,3,2⟩
  | 57 => ⟨387,3,2,3,2⟩
  | 58 => ⟨288,11,7,1,1⟩
  | 59 => ⟨387,11,7,3,2⟩
  | 60 => ⟨288,11,7,1,1⟩
  | 61 => ⟨288,11,7,1,1⟩
  | 62 => ⟨387,11,7,3,2⟩
  | 63 => ⟨288,11,7,1,1⟩
  | 64 => ⟨288,11,7,11,7⟩
  | 65 => ⟨322,3,2,11,7⟩
  | 66 => ⟨322,3,2,11,7⟩
  | 67 => ⟨288,11,7,11,7⟩
  | 68 => ⟨322,3,2,11,7⟩
  | 69 => ⟨288,11,7,11,7⟩
  | 70 => ⟨288,11,7,11,7⟩
  | 71 => ⟨288,11,7,11,7⟩
  | _ => ⟨0,0,0,0,0⟩

theorem checked (j : ℕ) (lt : j<72) :
    (rule j).Good j ∧ (rule j).limit ≤ 401 ∧
    2^(rule j).p < 3^(rule j).i ∧ 2^(rule j).r < 3^(rule j).s := by
  interval_cases j <;> decide +kernel

theorem first : rule 0 = ⟨51,1,1,3,2⟩ := by rfl
theorem longest : (rule 62).limit = 401 := by decide +kernel

#print axioms checked
end CollatzConjecture.PowerSignedWindows
