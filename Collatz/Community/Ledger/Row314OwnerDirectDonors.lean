import Collatz.Community.Ledger.Row314ShieldTrees
import Collatz.Community.Ledger.Row314DirectSupport

namespace CollatzConjecture.Row314OwnerDirectDonors
open Row314ShieldTrees
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def rays : Row314ShieldTrees.Tree Form := (.pair (.pair (.pair (.leaf ⟨31129325362,19327352832⟩) (.pair (.leaf ⟨102956847922,57982058496⟩) (.leaf ⟨64302142258,57982058496⟩))) (.pair (.leaf ⟨132185465650,77309411328⟩) (.pair (.leaf ⟨810292663090,463856467968⟩) (.leaf ⟨14296163122,9663676416⟩)))) (.pair (.pair (.leaf ⟨655673840434,463856467968⟩) (.pair (.leaf ⟨83629495090,57982058496⟩) (.leaf ⟨501055017778,463856467968⟩))) (.pair (.pair (.leaf ⟨678889313074,463856467968⟩) (.leaf ⟨833508135730,463856467968⟩)) (.pair (.leaf ⟨524270490418,463856467968⟩) (.leaf ⟨136054711090,77309411328⟩)))))

private theorem valid : all (fun f => ∀ t,Row314DirectSupport.Donors (value f t)) rays :=
  ⟨⟨⟨Row314DirectSupport.Donors.gate0,⟨Row314DirectSupport.Donors.gate1,Row314DirectSupport.Donors.gate2⟩⟩,⟨Row314DirectSupport.Donors.gate3,⟨Row314DirectSupport.Donors.gate4,Row314DirectSupport.Donors.gate5⟩⟩⟩,⟨⟨Row314DirectSupport.Donors.gate6,⟨Row314DirectSupport.Donors.gate7,Row314DirectSupport.Donors.gate8⟩⟩,⟨⟨Row314DirectSupport.Donors.gate9,Row314DirectSupport.Donors.gate10⟩,⟨Row314DirectSupport.Donors.gate11,Row314DirectSupport.Donors.gate12⟩⟩⟩⟩

def test (b : ℕ) := any (onRay b) rays

theorem original (b : ℕ) : test b=true ↔ Row314DirectSupport.Donors b := by
  rw [test,select]
  constructor
  · rintro ⟨f,mem,hit⟩
    obtain ⟨t,rfl⟩ := (onRay_iff _ _).mp hit
    exact read valid mem t
  · intro hit
    cases hit with
    | gate0 t => exact ⟨⟨31129325362,19327352832⟩,Or.inl (Or.inl (Or.inl (rfl))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate1 t => exact ⟨⟨102956847922,57982058496⟩,Or.inl (Or.inl (Or.inr (Or.inl (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate2 t => exact ⟨⟨64302142258,57982058496⟩,Or.inl (Or.inl (Or.inr (Or.inr (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate3 t => exact ⟨⟨132185465650,77309411328⟩,Or.inl (Or.inr (Or.inl (rfl))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate4 t => exact ⟨⟨810292663090,463856467968⟩,Or.inl (Or.inr (Or.inr (Or.inl (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate5 t => exact ⟨⟨14296163122,9663676416⟩,Or.inl (Or.inr (Or.inr (Or.inr (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate6 t => exact ⟨⟨655673840434,463856467968⟩,Or.inr (Or.inl (Or.inl (rfl))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate7 t => exact ⟨⟨83629495090,57982058496⟩,Or.inr (Or.inl (Or.inr (Or.inl (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate8 t => exact ⟨⟨501055017778,463856467968⟩,Or.inr (Or.inl (Or.inr (Or.inr (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate9 t => exact ⟨⟨678889313074,463856467968⟩,Or.inr (Or.inr (Or.inl (Or.inl (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate10 t => exact ⟨⟨833508135730,463856467968⟩,Or.inr (Or.inr (Or.inl (Or.inr (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate11 t => exact ⟨⟨524270490418,463856467968⟩,Or.inr (Or.inr (Or.inr (Or.inl (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩
    | gate12 t => exact ⟨⟨136054711090,77309411328⟩,Or.inr (Or.inr (Or.inr (Or.inr (rfl)))),(onRay_iff ..).mpr ⟨t,rfl⟩⟩

#print axioms original
end CollatzConjecture.Row314OwnerDirectDonors
