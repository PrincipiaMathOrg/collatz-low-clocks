import Collatz.Community.Ledger.Row314Receiver6857CrestClear
import Collatz.Community.Ledger.Row314DirectSupport

namespace CollatzConjecture.Row314Receiver6857CrestClear
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000

private theorem direct {b : ℕ} (hit : Row314DirectSupport.Donors b) :
    ∀ t, Whole t → value parentForm t≠b := by
  cases hit with
  | gate0 j => intro _ h; exact no_value (g:=⟨31129325362,19327352832⟩) (by decide +kernel) h j
  | gate1 j => intro _ h; exact no_value (g:=⟨102956847922,57982058496⟩) (by decide +kernel) h j
  | gate2 j => intro _ h; exact no_value (g:=⟨64302142258,57982058496⟩) (by decide +kernel) h j
  | gate3 j => intro _ h; exact no_value (g:=⟨132185465650,77309411328⟩) (by decide +kernel) h j
  | gate4 j => intro _ h; exact no_value (g:=⟨810292663090,463856467968⟩) (by decide +kernel) h j
  | gate5 j => intro _ h; exact no_value (g:=⟨14296163122,9663676416⟩) (by decide +kernel) h j
  | gate6 j => intro _ h; exact no_value (g:=⟨655673840434,463856467968⟩) (by decide +kernel) h j
  | gate7 j => intro _ h; exact no_value (g:=⟨83629495090,57982058496⟩) (by decide +kernel) h j
  | gate8 j => intro _ h; exact no_value (g:=⟨501055017778,463856467968⟩) (by decide +kernel) h j
  | gate9 j => intro _ h; exact no_value (g:=⟨678889313074,463856467968⟩) (by decide +kernel) h j
  | gate10 j => intro _ h; exact no_value (g:=⟨833508135730,463856467968⟩) (by decide +kernel) h j
  | gate11 j => intro _ h; exact no_value (g:=⟨524270490418,463856467968⟩) (by decide +kernel) h j
  | gate12 j => intro _ h; exact no_value (g:=⟨136054711090,77309411328⟩) (by decide +kernel) h j

theorem nodirect {t : ℕ} (h : Whole t) : ¬Row314DirectSupport.Donors (value parentForm t) :=
  fun hit => direct hit t h rfl

#print axioms nodirect
end CollatzConjecture.Row314Receiver6857CrestClear
