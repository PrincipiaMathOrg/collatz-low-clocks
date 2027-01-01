import Collatz.Community.Ledger.WalletConvergentOwners
import Collatz.Community.Ledger.WalletOwnerSearchWindow
namespace CollatzConjecture.WalletMarkPortfolio
open Row314CommonRank (Paid parent)
open Row314TariffBottom (Protected)
open Row314CostedPointed (Discounted oldWeight)
open WalletConvergentOwners (Basin Valid)
open WalletOwnerSearchWindow (Eligible)
open OriginalPaidRayResidual (Merged)
abbrev test (s : ℕ) (f : ℕ → ℕ) := Discounted s f (fun _=>True) (fun _=>True) (fun _=>False)
def BasinMark (s : ℕ) (f : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ h,Eligible c h ∧ Basin (parent h) ∧ ¬Paid (oldWeight s f) h ∧ oldWeight s f (parent h) ≤ oldWeight s f c

theorem actual {s c : ℕ} {f : ℕ → ℕ} (hit : BasinMark s f c) : test s f c :=by
  obtain ⟨h,⟨one,g,branch,skip,six,site⟩,_,unpaid,cost⟩:=hit
  exact ⟨one,h,g,⟨Or.inr ⟨branch,True.intro⟩,skip,six,unpaid,by simp⟩,branch,site,cost⟩

theorem iff_actual {s c : ℕ} {f : ℕ → ℕ}
    (known : ∀ h,Eligible c h → ¬Merged (parent h) → Basin (parent h)) :
    BasinMark s f c ↔ test s f c :=by
  refine ⟨actual,?_⟩
  rintro ⟨one,h,g,res,branch,site,cost⟩
  have u:=res.2.2.2.1
  have eligible : Eligible c h :=⟨one,g,branch,res.2.1,res.2.2.1,site⟩
  exact ⟨h,eligible,known h eligible (fun m=>u (Or.inl m)),u,cost⟩

theorem attainable {s : ℕ} {C : ℕ → Prop} (ne : ∃ c,C c) :
    (∃ f,Protected s f ∧ (∀ b,0<f b) ∧ ∀ c,C c → BasinMark s f c) ↔
    ∃ M,0<M ∧ M≤82*s ∧ ∀ c,C c → ∃ h,Eligible c h ∧ Valid h ∧ parent h∣M :=by
  classical
  constructor
  · rintro ⟨f,tariff,fp,hits⟩
    let D := fun h=>∃ c,C c ∧ Eligible c h ∧ Basin (parent h) ∧ ¬Paid (oldWeight s f) h
    have nd : ∃ h,D h :=by
      obtain ⟨c,hc⟩:=ne
      obtain ⟨h,e,o,u,_⟩:=hits c hc
      exact ⟨h,c,hc,e,o,u⟩
    have valid (h) (d : D h) : Valid h :=by
      obtain ⟨c,_,e,o,u⟩:=d
      exact ⟨e.2.1,e.2.2.1,e.2.2.2.1,fun m=>u (Or.inl m),o⟩
    have adm : WalletConvergentOwners.Admits ThreeRow224Closed.scale s D :=by
      refine ⟨f,tariff,fp,?_⟩
      rintro h ⟨_,_,_,_,u⟩;exact u
    obtain ⟨M,mp,room,div⟩:=(WalletConvergentOwners.attainable (by decide) nd valid).mp adm
    refine ⟨M,mp,room,?_⟩
    intro c hc
    obtain ⟨h,e,o,u,_⟩:=hits c hc
    have d : D h:=⟨c,hc,e,o,u⟩
    exact ⟨h,e,valid h d,div h d⟩
  · rintro ⟨M,mp,room,choice⟩
    refine ⟨WalletLeastCommonTariff.fee s M,WalletLeastCommonTariff.tariff mp room,
      WalletLeastCommonTariff.positive mp room,?_⟩
    intro c hc
    obtain ⟨h,e,v,div⟩:=choice c hc
    obtain ⟨g,branch,ex,miss,o⟩:=v
    have lp : 0<ThreeRow224Closed.scale :=by decide
    refine ⟨h,e,o,fun paid=>miss ((WalletLeastCommonTariff.paid_iff room lp g branch ex div).mp paid),?_⟩
    change Row314TariffBottom.weight _ _ _ (parent h) ≤ _
    rw [WalletLeastCommonTariff.at_owner _ g branch ex div]
    exact WalletLeastCommonTariff.minimum room lp (by have :=e.1.1;omega)

theorem literal {s : ℕ} {C : ℕ → Prop} (ne : ∃ c,C c)
    (known : ∀ c,C c → ∀ h,Eligible c h → ¬Merged (parent h) → Basin (parent h)) :
    (∃ f,Protected s f ∧ (∀ b,0<f b) ∧ ∀ c,C c → test s f c) ↔
    ∃ M,0<M ∧ M≤82*s ∧ ∀ c,C c → ∃ h,Eligible c h ∧ Valid h ∧ parent h∣M :=by
  rw [←attainable ne]
  constructor
  · rintro ⟨f,p,pos,marks⟩
    exact ⟨f,p,pos,fun c hc=>(iff_actual (known c hc)).mpr (marks c hc)⟩
  · rintro ⟨f,p,pos,marks⟩
    exact ⟨f,p,pos,fun c hc=>actual (marks c hc)⟩

#print axioms literal
#print axioms attainable
end CollatzConjecture.WalletMarkPortfolio
