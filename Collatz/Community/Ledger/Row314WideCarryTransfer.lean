import Collatz.Community.Ledger.Row314CrossedCarryCatalog

namespace CollatzConjecture.Row314WideCarryTransfer

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CrossedCarryCore (miss cover paired exceptional footTicket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open private mod_linear ticket_sound from Collatz.Community.Ledger.Row314CrossedCarryCore

abbrev buyer (u : ℕ) := 374097722770+695784701952*u
abbrev helper (u : ℕ) := 83132827282+154618822656*u

def Risk (u : ℕ) : Prop := ∃ z : ℕ, u=578+729*z ∧ CheapSix (85308850+107495424*z)

private def stillMisses (g : Gate) : Bool :=
  let m := Nat.gcd 695784701952 g.form.slope
  !miss g || decide (374097722770%m≠g.form.constant%m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inherited {f gs} (reg : Row314CarrySix.Book f gs) : gs.all stillMisses=true := by
  cases reg <;> decide +kernel

private theorem possible {f gs g t u} (reg : Row314CarrySix.Book f gs) (mem : g∈gs)
    (eq : buyer u=value g.form t) : miss g≠true := by
  intro no
  have tested := List.all_eq_true.mp (inherited reg) g mem
  have neq : 374097722770%Nat.gcd 695784701952 g.form.slope ≠ g.form.constant%Nat.gcd 695784701952 g.form.slope := by
    simpa [stillMisses,no] using tested
  let m := Nat.gcd 695784701952 g.form.slope
  have left := mod_linear 374097722770 695784701952 u m (Nat.gcd_dvd_left _ _)
  have right := mod_linear g.form.constant g.form.slope t m (Nat.gcd_dvd_right _ _)
  exact neq (left.symm.trans ((congrArg (·%m) eq).trans right))

private theorem exception {f : Form} {g : Gate} {t u} (ok : exceptional f g=true)
    (eq : buyer u=value g.form t) (cheap : CheapSix (value f t)) : Risk u := by
  obtain ⟨fc,fs,gc,gs⟩ := of_decide_eq_true ok
  change 374097722770+695784701952*u=g.form.constant+g.form.slope*t at eq
  rw [gc,gs] at eq
  refine ⟨u/729,by omega,?_⟩
  have addr : value f t=85308850+107495424*(u/729) := by
    simp only [value,fc,fs]; omega
  rwa [←addr]

private theorem peerValue {g h : Gate} {u t} (ok : paired g h=true)
    (eq : buyer u=value g.form t) : helper u=value h.form t := by
  obtain ⟨base,step⟩ := of_decide_eq_true ok
  have coeff := congrArg (·*t) step
  rw [Nat.mul_assoc,Nat.mul_assoc] at coeff
  change 374097722770+695784701952*u=g.form.constant+g.form.slope*t at eq
  unfold helper value; omega

private theorem peer {wide : Bool} {f gs g t u} (book : cover wide f gs=true)
    (mem : g∈gs) (keep : miss g≠true) (eq : buyer u=value g.form t)
    (cheap : CheapSix (value f t)) (safe : ¬Risk u) :
    ∃ h∈gs, helper u=value h.form t ∧ (wide=true → Row314FootRank.Foot (helper u)) := by
  have row := List.all_eq_true.mp book g mem
  rcases Bool.or_eq_true_iff.mp row with early|anyPeer
  · rcases Bool.or_eq_true_iff.mp early with no|ex
    · exact (keep no).elim
    · exact (safe (exception ex eq cheap)).elim
  obtain ⟨h,hm,both⟩ := List.any_eq_true.mp anyPeer
  obtain ⟨matchGate,foot⟩ := Bool.and_eq_true_iff.mp both
  have addr := peerValue matchGate eq
  refine ⟨h,hm,addr,?_⟩
  intro yes
  have tested : footTicket h=true := by simpa [yes] using foot
  rw [addr]; exact ticket_sound tested t

/-- The narrow-chart catalog's pairing and Foot witnesses suffice on a chart
eight times as large. The exceptional source and its parameter are rebased. -/
theorem carry {u b : ℕ} (cheap : CheapSix b) (edge : Row314CarrySix.Edge b (buyer u)) (safe : ¬Risk u) :
    Shield (helper u) := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,eq⟩ := edge
  have keep := possible reg mem eq
  have row : helper u%576=82 := by unfold helper; omega
  rcases Row314CrossedCarryCatalog.registered reg with no | ⟨known,diff,book⟩ | ⟨chosen,book⟩
  · exact (keep (List.all_eq_true.mp no g mem)).elim
  · obtain ⟨h,hm,heq,_⟩ := peer book mem keep eq cheap safe
    have legacy : Row314RebookCompSix.LegacyH1 (helper u) :=
      ⟨row,gs,known,diff,h,hm,by rw [heq]; exact mod_linear _ _ t _ (dvd_refl _)⟩
    exact .seed (.seed (Or.inl legacy)) (Or.inr ⟨value f t,cheap,f,gs,reg,h,hm,t,rfl,heq⟩)
  · obtain ⟨h,hm,heq,ft⟩ := peer book mem keep eq cheap safe
    have needed : Row314WideSix.Needed (helper u) := ⟨row,ft rfl,gs,chosen,h,hm,t,heq⟩
    exact .seed (.seed (Or.inr (Or.inl needed))) (Or.inr ⟨value f t,cheap,f,gs,reg,h,hm,t,rfl,heq⟩)

#print axioms carry
end CollatzConjecture.Row314WideCarryTransfer
