import Collatz.Community.Ledger.WalletClockFailureTimes
namespace CollatzConjecture.WalletClockAlternatives
open WalletClockFailureTimes (Failure L separation)
open WalletChartNaturalPrice (Match W)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (axis)
open WalletPumpedContacts (clock)
open WalletLadderWords (C)

theorem invoice (f:Failure):
    (f.z=.r40 ∧ f.g<6 ∧ (f.j:ℤ)=L f+40-f.g) ∨
    (f.z=.k24 ∧ f.g<7 ∧ (f.j:ℤ)=L f+52-f.g):=by
  obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le f.debt
  have mem:=WalletChartAllMembers.fault f.matched f.funded eq
  have gs:=WalletChartFaultTables.digits mem
  cases hz:f.z with
  | r29=>exact (WalletChartFaultTables.no29 _ _ (hz ▸ mem)).elim
  | r40=>exact Or.inl ⟨rfl,gs.2 hz,by unfold L;rw [hz];change (f.j:ℤ)=f.j+f.g-30-10+40-f.g;omega⟩
  | k24=>exact Or.inr ⟨rfl,gs.1,by unfold L;rw [hz];change (f.j:ℤ)=f.j+f.g-42-10+52-f.g;omega⟩

theorem same (a b:Failure) (time:a.j=b.j):a.z=b.z ∧ a.g=b.g:=by
  have ax:=invoice a
  have bx:=invoice b
  have eq:L a=L b:=by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have :=separation a b h;rcases ax with ⟨_,_,_⟩|⟨_,_,_⟩ <;> rcases bx with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
    · have :=separation b a h;rcases ax with ⟨_,_,_⟩|⟨_,_,_⟩ <;> rcases bx with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  rcases ax with ⟨az,ag,atime⟩|⟨az,ag,atime⟩ <;> rcases bx with ⟨bz,bg,btime⟩|⟨bz,bg,btime⟩
  all_goals first | exact ⟨az.trans bz.symm,by omega⟩ | omega

theorem two {z R g b₁ j₁ h₁ k₁ u₁ b₂ j₂ h₂ k₂ u₂}
    (p₁:Match z b₁ R j₁ h₁ k₁ (u₁:ℕ)) (f₁:Funded z b₁ j₁ h₁ k₁ g)
    (p₂:Match z b₂ R j₂ h₂ k₂ (u₂:ℕ)) (f₂:Funded z b₂ j₂ h₂ k₂ g)
    (lt:j₁<j₂) (gap:j₂-j₁<630138897):
    2^g*C u₁<W*axis z R ∨ 2^g*C u₂<W*axis z R:=by
  by_contra! no
  let a:Failure:=⟨z,b₁,R,j₁,h₁,k₁,u₁,g,p₁,f₁,no.1⟩
  let b:Failure:=⟨z,b₂,R,j₂,h₂,k₂,u₂,g,p₂,f₂,no.2⟩
  have step:L a<L b:=by dsimp [L,a,b];omega
  have far:=separation a b step
  dsimp [L,a,b] at far
  omega

#print axioms same
#print axioms two
end CollatzConjecture.WalletClockAlternatives
