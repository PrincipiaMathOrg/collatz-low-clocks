import Collatz.Community.Ledger.Book112Clocks
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314GradedCriterion
import Collatz.Community.Ledger.RebookedCrossedCuts

namespace CollatzConjecture.Book112Fees
open Book112Clocks
open Row314FootRank (Foot b243_112 in_foot)
open Row314CarrySix (Edge)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeHeightSixGateCertificates (value)
open ThreeRow224Price (Live)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

theorem tickets (j : ℕ) : Foot (C j) ∧ Foot (A j) ∧ Edge (B j) (C j) ∧ Edge (B j) (A j) := by
  let g:=b243_112[22]'(by decide +kernel)
  let f:=b243_112[0]'(by decide +kernel)
  have gc : g∈b243_112 := List.getElem_mem _
  have fa : f∈b243_112 := List.getElem_mem _
  have ec : C j=value g.form j := by
    rw [show g.form=⟨248306482,169869312⟩ by decide +kernel];rfl
  have ea : A j=value f.form j := by
    rw [show f.form=⟨165537586,113246208⟩ by decide +kernel];rfl
  exact ⟨ec.symm ▸ in_foot .of243_112 gc j,ea.symm ▸ in_foot .of243_112 fa j,
    ⟨_,_,.b243_112,g,gc,j,rfl,ec⟩,⟨_,_,.b243_112,f,fa,j,rfl,ea⟩⟩

theorem live (j : ℕ) : Live (C j) ∧ Live (A j) := by
  constructor
  · apply ThreeRow224Price.live_of_cheap _ (.inr (by unfold C; omega))
    refine .inr (.inr ⟨?_,?_,?_,?_⟩) <;> unfold C <;> omega
  · apply ThreeRow224Price.live_of_cheap _ (.inr (by unfold A; omega))
    refine .inr (.inr ⟨?_,?_,?_,?_⟩) <;> unfold A <;> omega

abbrev outside (a m : ℕ) := RebookedCrossedCuts.separated 248306482 169869312 a m

private theorem misses {a m} (sep : outside a m) (t u : ℕ) : C t≠a+m*u := by
  intro eq
  have h : (C t)%m≠a%m := RebookedCrossedCuts.excludes sep t
  apply h
  rw [eq]
  simp [Nat.add_mod]

theorem floor_off (t : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (C t) := by
  rintro (cheap|⟨u,eq,_⟩|⟨u,eq,_⟩)
  · rcases cheap with called|inside|direct|virt
    · obtain ⟨f,gs,paired,g,mem,u,_,eq⟩:=called
      have ok : gs.all (fun x => decide (outside x.form.constant x.form.slope))=true := by
        cases paired <;> decide +kernel
      exact misses (of_decide_eq_true (List.all_eq_true.mp ok g mem)) t u eq
    · obtain ⟨rs,tag,r,mem,eq⟩:=inside
      have ok : rs.all (fun x => decide (outside x.gate.form.constant x.gate.form.slope))=true := by
        cases tag <;> decide +kernel
      exact RebookedCrossedCuts.excludes (of_decide_eq_true (List.all_eq_true.mp ok r mem)) t eq
    · have none : ∀ n, Row314DirectSupport.Donors n → ∀ u, C u≠n := by
        intro n hit
        cases hit <;> intro u <;> unfold C <;> omega
      exact none _ direct t rfl
    · obtain ⟨gs,a,d,tag,g,mem,u,eq⟩:=virt
      have ok : gs.all (fun x => decide (outside (x.form.constant+x.form.slope*a) (x.form.slope*d)))=true := by
        cases tag <;> decide +kernel
      apply misses (of_decide_eq_true (List.all_eq_true.mp ok g mem)) t u
      rw [eq]
      change g.form.constant+g.form.slope*(a+d*u)=_
      ring
  · change C t=82+288*(127+288*u) at eq
    unfold C at eq
    omega
  · change C t=82+288*(1007+1728*u) at eq
    unfold C at eq
    omega

theorem named_off {v : ℕ} (phase : v%4096=1275) :
    (7+8*v)%32768≠20871 ∧ ¬Row314CompSixCuts.Six (7+8*v) ∧
      ¬Row314GradedCriterion.Checked (fun _ => False) (7+8*v) := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> omega
  intro hit
  rcases hit with cheap|splice|inside|⟨w,h,o⟩
  · have c := cheap_even cheap
    omega
  · have c := splice_even splice
    omega
  · have c := interior_even inside
    omega
  have id : w=v := by omega
  subst w
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

theorem fees (R S X : ℕ → Prop) (j : ℕ) :
    Row314TwoFamilyPrice.price R S LowDonors X grade (C j)=2^65 ∧
    Row314TwoFamilyPrice.price R S LowDonors X grade (A j)≤2^65 := by
  have h : C j%2304=2098 := by unfold C;omega
  have g : ¬Row314OwnThreeFourFive.Raised (C j) := by unfold C Row314OwnThreeFourFive.Raised;omega
  have hh : A j%2304=2098 := by unfold A;omega
  have gg : ¬Row314OwnThreeFourFive.Raised (A j) := by unfold A Row314OwnThreeFourFive.Raised;omega
  obtain ⟨fc,fa,_⟩:=tickets j
  have keep : Row314StratifiedPrice.Keep LowDonors X (C j) := Row314JointPrice.keep_of_foot fc
  have middle : Row314StratifiedPrice.Middle (C j) := .inl fc
  constructor
  · rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    simp [Row314StratifiedPrice.price,h,g,keep,floor_off j,middle,Row314StratifiedPrice.middleCharge]
  · rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_foot grade hh gg fa

#print axioms tickets
#print axioms live
#print axioms floor_off
#print axioms named_off
#print axioms fees
end CollatzConjecture.Book112Fees
