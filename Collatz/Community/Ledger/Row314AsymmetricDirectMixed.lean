import Collatz.Community.Ledger.Row314AsymmetricDirect

namespace CollatzConjecture.Row314AsymmetricDirectMixed

open Row314AsymmetricDirect (Cell purchase_promoted purchase_batch)
open Row314RepriceLower (DirectImages)
open Row314BatchPointed (Discounted weight)
open Original54CrossedRank (Swapped)

set_option maxRecDepth 20000

def ratio1024 : Cell := ⟨⟨1885254458961682,4377498837804122112⟩,⟨1342139160725650,3116402981210161152⟩,33,23,12,2⟩

theorem ratio1024_valid : ratio1024.Valid := by decide +kernel

theorem ratio1024_helper (v : ℕ) : DirectImages (ratio1024.helper.value v) := by
  convert DirectImages.ray15 (4339+10077696*v) using 1 <;>
    simp only [ratio1024,TriplingLowerAffineForm.value] <;> omega

def ratio4096low : Cell := ⟨⟨13473910015237522,4377498837804122112⟩,⟨7194199512530386,2337302235907620864⟩,51,39,12,0⟩

theorem ratio4096low_valid : ratio4096low.Valid := by decide +kernel

theorem ratio4096low_helper (v : ℕ) : DirectImages (ratio4096low.helper.value v) := by
  convert DirectImages.ray8 (93056+30233088*v) using 1 <;>
    simp only [ratio4096low,TriplingLowerAffineForm.value] <;> omega

def ratio4096high : Cell := ⟨⟨2139262753375986130,17509995351216488448⟩,⟨126914269792569490,1038800993736720384⟩,12,0,56,44⟩

theorem ratio4096high_valid : ratio4096high.Valid := by decide +kernel

theorem ratio4096high_helper (v : ℕ) : DirectImages (ratio4096high.helper.value v) := by
  convert DirectImages.ray15 (410409+3359232*v) using 1 <;>
    simp only [ratio4096high,TriplingLowerAffineForm.value] <;> omega

def ratio2048low : Cell := ⟨⟨170465581464684562,8754997675608244224⟩,⟨6742046923163794,346266997912240128⟩,11,0,55,44⟩

theorem ratio2048low_valid : ratio2048low.Valid := by decide +kernel

theorem ratio2048low_helper (v : ℕ) : DirectImages (ratio2048low.helper.value v) := by
  convert DirectImages.ray15 (21801+1119744*v) using 1 <;>
    simp only [ratio2048low,TriplingLowerAffineForm.value] <;> omega

def ratio2048high : Cell := ⟨⟨5680036237241746,8754997675608244224⟩,⟨74883290237074,115422332637413376⟩,11,0,50,39⟩

theorem ratio2048high_valid : ratio2048high.Valid := by decide +kernel

theorem ratio2048high_helper (v : ℕ) : DirectImages (ratio2048high.helper.value v) := by
  convert DirectImages.ray15 (241+373248*v) using 1 <;>
    simp only [ratio2048high,TriplingLowerAffineForm.value] <;> omega

inductive Named : Cell → Prop where
  | ratio1024Case : Named ratio1024
  | ratio4096lowCase : Named ratio4096low
  | ratio4096highCase : Named ratio4096high
  | ratio2048lowCase : Named ratio2048low
  | ratio2048highCase : Named ratio2048high

theorem valid {f : Cell} : Named f → f.Valid
  | .ratio1024Case => ratio1024_valid
  | .ratio4096lowCase => ratio4096low_valid
  | .ratio4096highCase => ratio4096high_valid
  | .ratio2048lowCase => ratio2048low_valid
  | .ratio2048highCase => ratio2048high_valid

theorem helper {f : Cell} (hit : Named f) (v : ℕ) : DirectImages (f.helper.value v) := by
  cases hit
  · exact ratio1024_helper v
  · exact ratio4096low_helper v
  · exact ratio4096high_helper v
  · exact ratio2048low_helper v
  · exact ratio2048high_helper v

theorem promoted {f : Cell} (hit : Named f) (v : ℕ) (E : ℕ → Prop) (L : ℕ) :
    Swapped (Row314MiddleRaise.weight E L) (f.buyer.value v) :=
  purchase_promoted (valid hit) v (helper hit v) E L

theorem batch {f : Cell} (hit : Named f) (v : ℕ) (unmarked : ¬Discounted (f.buyer.value v)) :
    Swapped weight (f.buyer.value v) :=
  purchase_batch (valid hit) v (helper hit v) unmarked

#print axioms promoted
#print axioms batch
end CollatzConjecture.Row314AsymmetricDirectMixed
