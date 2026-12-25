import Collatz.Community.Ledger.CGSevenRowAssembly
/-! Row uniqueness for the seven rows A-G of the 71 pure
binary-slope helper forms (notes n-2d3dd0019b, n-43c0fecfba).
Each row's `w` progression is injective and constant modulo 6561,
with seven pairwise distinct residues, so no `(c, w)` matches two
different rows, and a `SevenRow` match together with its residue
determines the row parameter `t` uniquely. This pins down the row
identification used by the necessity projection; that projection
(Discounted on a 71-form implies an unpaid C-G witness) and the
full two iff statements remain open. No claim that an unpaid-row
witness is satisfiable. -/
namespace CollatzConjecture.CGSevenRowUnique

theorem wA_inj : Function.Injective CGSixRowPriceIff.wA := by
  intro x y h
  have h' : 1224206 + 14348907 * x = 1224206 + 14348907 * y := h
  omega

theorem wB_inj : Function.Injective CGSixRowPriceIff.wB := by
  intro x y h
  have h' : 17760 + 59049 * x = 17760 + 59049 * y := h
  omega

theorem wC_inj : Function.Injective CGRowArithmetic.wC := by
  intro x y h
  have h' : 30905814 + 43046721 * x = 30905814 + 43046721 * y := h
  omega

theorem wD_inj : Function.Injective CGRowArithmetic.wD := by
  intro x y h
  have h' : 937356697 + 1162261467 * x = 937356697 + 1162261467 * y := h
  omega

theorem wE_inj : Function.Injective CGRowArithmetic.wE := by
  intro x y h
  have h' : 6395 + 6561 * x = 6395 + 6561 * y := h
  omega

theorem wF_inj : Function.Injective CGRowArithmetic.wF := by
  intro x y h
  have h' : 2021 + 6561 * x = 2021 + 6561 * y := h
  omega

theorem wG_inj : Function.Injective CGRowArithmetic.wG := by
  intro x y h
  have h' : 7954894438 + 10460353203 * x = 7954894438 + 10460353203 * y := h
  omega

theorem not_A_and_B {c w : ℕ}
    (hA : ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t)
    (hB : ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t) : False := by
  rcases hA with ⟨x, -, rfl⟩
  rcases hB with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wA_mod, CGSevenRowWitness.wB_mod] at h
  omega

theorem not_A_and_C {c w : ℕ}
    (hA : ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t)
    (hC : ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t) : False := by
  rcases hA with ⟨x, -, rfl⟩
  rcases hC with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wA_mod, CGSevenRowWitness.wC_mod] at h
  omega

theorem not_A_and_D {c w : ℕ}
    (hA : ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t)
    (hD : ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t) : False := by
  rcases hA with ⟨x, -, rfl⟩
  rcases hD with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wA_mod, CGSevenRowWitness.wD_mod] at h
  omega

theorem not_A_and_E {c w : ℕ}
    (hA : ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t)
    (hE : ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t) : False := by
  rcases hA with ⟨x, -, rfl⟩
  rcases hE with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wA_mod, CGSevenRowWitness.wE_mod] at h
  omega

theorem not_A_and_F {c w : ℕ}
    (hA : ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t)
    (hF : ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t) : False := by
  rcases hA with ⟨x, -, rfl⟩
  rcases hF with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wA_mod, CGSevenRowWitness.wF_mod] at h
  omega

theorem not_A_and_G {c w : ℕ}
    (hA : ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t)
    (hG : ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t) : False := by
  rcases hA with ⟨x, -, rfl⟩
  rcases hG with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wA_mod, CGSevenRowWitness.wG_mod] at h
  omega

theorem not_B_and_C {c w : ℕ}
    (hB : ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t)
    (hC : ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t) : False := by
  rcases hB with ⟨x, -, rfl⟩
  rcases hC with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wB_mod, CGSevenRowWitness.wC_mod] at h
  omega

theorem not_B_and_D {c w : ℕ}
    (hB : ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t)
    (hD : ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t) : False := by
  rcases hB with ⟨x, -, rfl⟩
  rcases hD with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wB_mod, CGSevenRowWitness.wD_mod] at h
  omega

theorem not_B_and_E {c w : ℕ}
    (hB : ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t)
    (hE : ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t) : False := by
  rcases hB with ⟨x, -, rfl⟩
  rcases hE with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wB_mod, CGSevenRowWitness.wE_mod] at h
  omega

theorem not_B_and_F {c w : ℕ}
    (hB : ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t)
    (hF : ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t) : False := by
  rcases hB with ⟨x, -, rfl⟩
  rcases hF with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wB_mod, CGSevenRowWitness.wF_mod] at h
  omega

theorem not_B_and_G {c w : ℕ}
    (hB : ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t)
    (hG : ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t) : False := by
  rcases hB with ⟨x, -, rfl⟩
  rcases hG with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wB_mod, CGSevenRowWitness.wG_mod] at h
  omega

theorem not_C_and_D {c w : ℕ}
    (hC : ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t)
    (hD : ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t) : False := by
  rcases hC with ⟨x, -, rfl⟩
  rcases hD with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wC_mod, CGSevenRowWitness.wD_mod] at h
  omega

theorem not_C_and_E {c w : ℕ}
    (hC : ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t)
    (hE : ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t) : False := by
  rcases hC with ⟨x, -, rfl⟩
  rcases hE with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wC_mod, CGSevenRowWitness.wE_mod] at h
  omega

theorem not_C_and_F {c w : ℕ}
    (hC : ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t)
    (hF : ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t) : False := by
  rcases hC with ⟨x, -, rfl⟩
  rcases hF with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wC_mod, CGSevenRowWitness.wF_mod] at h
  omega

theorem not_C_and_G {c w : ℕ}
    (hC : ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t)
    (hG : ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t) : False := by
  rcases hC with ⟨x, -, rfl⟩
  rcases hG with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wC_mod, CGSevenRowWitness.wG_mod] at h
  omega

theorem not_D_and_E {c w : ℕ}
    (hD : ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t)
    (hE : ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t) : False := by
  rcases hD with ⟨x, -, rfl⟩
  rcases hE with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wD_mod, CGSevenRowWitness.wE_mod] at h
  omega

theorem not_D_and_F {c w : ℕ}
    (hD : ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t)
    (hF : ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t) : False := by
  rcases hD with ⟨x, -, rfl⟩
  rcases hF with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wD_mod, CGSevenRowWitness.wF_mod] at h
  omega

theorem not_D_and_G {c w : ℕ}
    (hD : ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t)
    (hG : ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t) : False := by
  rcases hD with ⟨x, -, rfl⟩
  rcases hG with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wD_mod, CGSevenRowWitness.wG_mod] at h
  omega

theorem not_E_and_F {c w : ℕ}
    (hE : ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t)
    (hF : ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t) : False := by
  rcases hE with ⟨x, -, rfl⟩
  rcases hF with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wE_mod, CGSevenRowWitness.wF_mod] at h
  omega

theorem not_E_and_G {c w : ℕ}
    (hE : ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t)
    (hG : ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t) : False := by
  rcases hE with ⟨x, -, rfl⟩
  rcases hG with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wE_mod, CGSevenRowWitness.wG_mod] at h
  omega

theorem not_F_and_G {c w : ℕ}
    (hF : ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t)
    (hG : ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t) : False := by
  rcases hF with ⟨x, -, rfl⟩
  rcases hG with ⟨y, -, hy⟩
  have h := congrArg (fun n : ℕ => n % 6561) hy
  rw [CGSevenRowWitness.wF_mod, CGSevenRowWitness.wG_mod] at h
  omega

theorem sevenRow_existsUnique_A {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 3860) :
    ∃! t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t := by
  rcases CGSevenRowWitness.sevenRow_eq_A_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wA_inj (hw'.symm.trans hw)

theorem sevenRow_existsUnique_B {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 4638) :
    ∃! t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t := by
  rcases CGSevenRowWitness.sevenRow_eq_B_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wB_inj (hw'.symm.trans hw)

theorem sevenRow_existsUnique_C {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 3504) :
    ∃! t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t := by
  rcases CGSevenRowAssembly.sevenRow_eq_C_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wC_inj (hw'.symm.trans hw)

theorem sevenRow_existsUnique_D {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 6310) :
    ∃! t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t := by
  rcases CGSevenRowAssembly.sevenRow_eq_D_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wD_inj (hw'.symm.trans hw)

theorem sevenRow_existsUnique_E {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 6395) :
    ∃! t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t := by
  rcases CGSevenRowAssembly.sevenRow_eq_E_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wE_inj (hw'.symm.trans hw)

theorem sevenRow_existsUnique_F {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 2021) :
    ∃! t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t := by
  rcases CGSevenRowAssembly.sevenRow_eq_F_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wF_inj (hw'.symm.trans hw)

theorem sevenRow_existsUnique_G {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 3427) :
    ∃! t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t := by
  rcases CGSevenRowAssembly.sevenRow_eq_G_of_w_mod hit res with ⟨t, hc, hw⟩
  refine ⟨t, ⟨hc, hw⟩, ?_⟩
  rintro s ⟨-, hw'⟩
  exact wG_inj (hw'.symm.trans hw)

#print axioms wA_inj
#print axioms not_A_and_G
#print axioms sevenRow_existsUnique_C
#print axioms sevenRow_existsUnique_G

end CollatzConjecture.CGSevenRowUnique
