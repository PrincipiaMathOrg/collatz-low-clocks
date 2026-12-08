import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

set_option maxRecDepth 8000

private def wholeClockChart (path : List EarlySignedStep)
    (finish : ℕ × ℕ) : TriplingAffineCofactorChart :=
  ⟨0, 0, path, finish⟩

private theorem wholeClockAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} {family : TriplingAffineCofactorFamily}
    {path : List EarlySignedStep} {finish : ℕ × ℕ}
    (hchecked : (wholeClockChart path finish).checked family = true)
    (hres : w % family.modulus = family.residue) (hprice : family.price * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (family.leftMultiplier * w + family.leftOffset) ↔
      P (family.rightMultiplier * w + family.rightOffset) :=
  triplingAgreement_of_affineCofactorChart hp hW hchecked hres
    (Nat.mod_one _).symm hprice hbelow

private def clock74UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 837, 2 ^ 31, 2, 2, 13122, 7175⟩

private def clock74UniformPath : List EarlySignedStep := [
  ⟨36592965, 17, 0, 4, false, 1, 17, true⟩,
  ⟨428824, 9, 1, 0, false, 11, 3, true⟩,
  ⟨1628191, 3, 6, 0, false, 6, 0, true⟩]

private theorem clock74Uniform_checked :
    (wholeClockChart clock74UniformPath (2, 0)).checked clock74UniformFamily = true := by
  decide

/-- Three affine comparisons cover the entire forced ternary residue at clock 74. -/
theorem triplingLateClock74_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 837) (hprice : 2 ^ 31 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 2) ↔ P (13122 * w + 7175) :=
  wholeClockAgreement hp hW clock74Uniform_checked hres hprice hbelow

private def clock73UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 1651, 2 ^ 38, 2, 2, 39366, 34033⟩

private def clock73UniformPath : List EarlySignedStep := [
  ⟨36085527, 16, 0, 3, false, 1, 16, true⟩,
  ⟨1154736975, 21, 0, 1, false, 4, 9, true⟩]

private theorem clock73Uniform_checked :
    (wholeClockChart clock73UniformPath (20, 0)).checked clock73UniformFamily = true := by
  decide

/-- Two affine comparisons cover the entire forced ternary residue at clock 73. -/
theorem triplingLateClock73_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 1651) (hprice : 2 ^ 38 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 2) ↔ P (39366 * w + 34033) :=
  wholeClockAgreement hp hW clock73Uniform_checked hres hprice hbelow

private def clock72UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 23, 2 ^ 38, 2, 1, 39366, 9017⟩

private def clock72UniformPath : List EarlySignedStep := [
  ⟨253719, 15, 0, 3, false, 0, 14, true⟩,
  ⟨380584, 14, 1, 0, false, 4, 3, true⟩,
  ⟨4567006, 16, 2, 0, false, 0, 2, true⟩]

private theorem clock72Uniform_checked :
    (wholeClockChart clock72UniformPath (15, 0)).checked clock72UniformFamily = true := by
  decide

/-- Three affine comparisons cover the entire forced ternary residue at clock 72. -/
theorem triplingLateClock72_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 23) (hprice : 2 ^ 38 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 1) ↔ P (39366 * w + 9017) :=
  wholeClockAgreement hp hW clock72Uniform_checked hres hprice hbelow

private def clock71UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 1837, 2 ^ 43, 2, 2, 118098, 116449⟩

private def clock71UniformPath : List EarlySignedStep := [
  ⟨2509464, 12, 0, 1, false, 1, 12, true⟩,
  ⟨60227128, 15, 1, 0, false, 0, 3, true⟩,
  ⟨722725534, 17, 2, 0, false, 0, 2, true⟩,
  ⟨50816638, 10, 4, 0, false, 10, 3, true⟩,
  ⟨1829398969, 12, 6, 0, true, 5, 7, true⟩,
  ⟨1372049227, 10, 7, 0, false, 2, 0, true⟩,
  ⟨4630666141, 7, 10, 0, false, 3, 0, true⟩,
  ⟨9261332281, 8, 10, 0, false, 2, 3, true⟩]

private theorem clock71Uniform_checked :
    (wholeClockChart clock71UniformPath (8, 1)).checked clock71UniformFamily = true := by
  decide

theorem triplingLateClock71_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 1837) (hprice : 2 ^ 43 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 2) ↔ P (118098 * w + 116449) :=
  wholeClockAgreement hp hW clock71Uniform_checked hres hprice hbelow

private def clock70UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 395, 2 ^ 43, 2, 1, 118098, 55751⟩

private def clock70UniformPath : List EarlySignedStep := [
  ⟨269976, 11, 0, 1, false, 0, 10, true⟩,
  ⟨6479416, 14, 1, 0, false, 0, 3, true⟩,
  ⟨77752990, 16, 2, 0, false, 0, 2, true⟩,
  ⟨829365049, 21, 1, 0, true, 10, 15, true⟩,
  ⟨622023787, 19, 2, 0, false, 2, 0, true⟩,
  ⟨2099330281, 16, 5, 0, false, 3, 0, true⟩]

private theorem clock70Uniform_checked :
    (wholeClockChart clock70UniformPath (15, 0)).checked clock70UniformFamily = true := by
  decide

theorem triplingLateClock70_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 395) (hprice : 2 ^ 43 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 1) ↔ P (118098 * w + 55751) :=
  wholeClockAgreement hp hW clock70Uniform_checked hres hprice hbelow

private def clock69UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 1884, 2 ^ 42, 2, 1, 118098, 52453⟩

private def clock69UniformPath : List EarlySignedStep := [
  ⟨643224, 10, 0, 1, false, 0, 9, true⟩,
  ⟨15437368, 13, 1, 0, false, 0, 3, true⟩,
  ⟨185248414, 15, 2, 0, false, 0, 2, true⟩,
  ⟨1975982905, 20, 1, 0, true, 10, 15, true⟩,
  ⟨1481987179, 18, 2, 0, false, 2, 0, true⟩,
  ⟨5001706729, 15, 5, 0, false, 3, 0, true⟩]

private theorem clock69Uniform_checked :
    (wholeClockChart clock69UniformPath (14, 0)).checked clock69UniformFamily = true := by
  decide

theorem triplingLateClock69_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 1884) (hprice : 2 ^ 42 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 1) ↔ P (118098 * w + 52453) :=
  wholeClockAgreement hp hW clock69Uniform_checked hres hprice hbelow

private def clock68UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 488, 2 ^ 41, 2, 1, 118098, 45857⟩

private def clock68UniformPath : List EarlySignedStep := [
  ⟨83352, 9, 0, 1, false, 0, 8, true⟩,
  ⟨2000440, 12, 1, 0, false, 0, 3, true⟩,
  ⟨24005278, 14, 2, 0, false, 0, 2, true⟩,
  ⟨256056121, 19, 1, 0, true, 10, 15, true⟩,
  ⟨192042091, 17, 2, 0, false, 2, 0, true⟩,
  ⟨648142057, 14, 5, 0, false, 3, 0, true⟩]

private theorem clock68Uniform_checked :
    (wholeClockChart clock68UniformPath (13, 0)).checked clock68UniformFamily = true := by
  decide

theorem triplingLateClock68_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 488) (hprice : 2 ^ 41 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 1) ↔ P (118098 * w + 45857) :=
  wholeClockAgreement hp hW clock68Uniform_checked hres hprice hbelow

private def clock67UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 2070, 2 ^ 37, 2, 1, 118098, 32665⟩

private def clock67UniformPath : List EarlySignedStep := [
  ⟨176664, 8, 0, 1, false, 0, 7, true⟩,
  ⟨11306475, 14, 0, 2, true, 0, 6, true⟩,
  ⟨22612941, 15, 0, 2, false, 4, 5, true⟩,
  ⟨90451765, 17, 0, 0, false, 3, 5, true⟩,
  ⟨135677647, 16, 1, 0, false, 2, 1, true⟩,
  ⟨171717022, 10, 5, 0, false, 7, 1, true⟩,
  ⟨108664678, 3, 9, 0, false, 8, 1, true⟩]

private theorem clock67Uniform_checked :
    (wholeClockChart clock67UniformPath (3, 1)).checked clock67UniformFamily = true := by
  decide

theorem triplingLateClock67_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 2070) (hprice : 2 ^ 37 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 1) ↔ P (118098 * w + 32665) :=
  wholeClockAgreement hp hW clock67Uniform_checked hres hprice hbelow

private def clock66UniformFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 860, 2 ^ 39, 2, 1, 118098, 6281⟩

private def clock66UniformPath : List EarlySignedStep := [
  ⟨36696, 7, 0, 1, false, 0, 6, true⟩,
  ⟨880696, 10, 1, 0, false, 0, 3, true⟩,
  ⟨10568350, 12, 2, 0, false, 0, 2, true⟩,
  ⟨112728889, 17, 1, 0, true, 10, 15, true⟩,
  ⟨84546667, 15, 2, 0, false, 2, 0, true⟩,
  ⟨285345001, 12, 5, 0, false, 3, 0, true⟩]

private theorem clock66Uniform_checked :
    (wholeClockChart clock66UniformPath (11, 0)).checked clock66UniformFamily = true := by
  decide

theorem triplingLateClock66_uniform {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 860) (hprice : 2 ^ 39 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 1) ↔ P (118098 * w + 6281) :=
  wholeClockAgreement hp hW clock66Uniform_checked hres hprice hbelow

#print axioms triplingLateClock74_uniform
#print axioms triplingLateClock73_uniform
#print axioms triplingLateClock72_uniform
#print axioms triplingLateClock71_uniform
#print axioms triplingLateClock70_uniform
#print axioms triplingLateClock69_uniform
#print axioms triplingLateClock68_uniform
#print axioms triplingLateClock67_uniform
#print axioms triplingLateClock66_uniform

end CollatzConjecture
