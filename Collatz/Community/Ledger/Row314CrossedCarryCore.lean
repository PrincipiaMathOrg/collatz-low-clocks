import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314CrossedCarryCore

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314RebookCompSix (seeds)

abbrev buyer (u : ℕ) := 1069882424722+5566277615616*u
abbrev helper (u : ℕ) := 237751649938+1236950581248*u

/-- The sole unpaired gate uses this particular cheap companion-six caller. -/
def Risk (u : ℕ) : Prop := ∃ z : ℕ, u=710+729*z ∧ CheapSix (837776818+859963392*z)

def miss (g : Gate) : Bool :=
  let m := Nat.gcd 5566277615616 g.form.slope
  decide (1069882424722 % m ≠ g.form.constant % m)

def exceptional (f : Form) (g : Gate) : Bool := decide
  (f.constant=4687282 ∧ f.slope=3359232 ∧ g.form.constant=22117369658770 ∧ g.form.slope=15850845241344)

def paired (g h : Gate) : Bool := decide
  (2*g.form.constant=9*h.form.constant+2 ∧ 2*g.form.slope=9*h.form.slope)

def footTicket (h : Gate) : Bool := decide
  (h.form.constant % 679477248 = 916080274 % 679477248 ∧ h.form.slope % 679477248=0)

def cover (wide : Bool) (f : Form) (gs : List Gate) : Bool :=
  gs.all fun g => (miss g || exceptional f g) || gs.any (fun h => paired g h && (!wide || footTicket h))

def Summary (f : Form) (gs : List Gate) : Prop := gs.all miss=true ∨
  (Row314FootRank.CompanionBook gs ∧ seeds gs≠seeds Row314FootRank.b81_28 ∧ cover false f gs=true) ∨
  (Row314WideSix.Chosen gs ∧ cover true f gs=true)

private theorem mod_linear (a d u m : ℕ) (div : m ∣ d) : (a+d*u)%m = a%m := by
  obtain ⟨k,hk⟩ := div
  rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem miss_sound {g : Gate} (no : miss g=true) {u t : ℕ} (eq : buyer u=value g.form t) : False := by
  let m := Nat.gcd 5566277615616 g.form.slope
  have neq : 1069882424722%m≠g.form.constant%m := of_decide_eq_true no
  have left := mod_linear 1069882424722 5566277615616 u m (Nat.gcd_dvd_left _ _)
  have right := mod_linear g.form.constant g.form.slope t m (Nat.gcd_dvd_right _ _)
  exact neq (left.symm.trans ((congrArg (·%m) eq).trans right))

private theorem exception_sound {f : Form} {g : Gate} (ex : exceptional f g=true) {u t : ℕ}
    (cheap : CheapSix (value f t)) (eq : buyer u=value g.form t) : Risk u := by
  obtain ⟨fc,fs,gc,gs⟩ := of_decide_eq_true ex
  change 1069882424722+5566277615616*u=g.form.constant+g.form.slope*t at eq
  rw [gc,gs] at eq
  refine ⟨u/729,by omega,?_⟩
  have addr : value f t = 837776818+859963392*(u/729) := by
    simp only [value,fc,fs]; omega
  rwa [←addr]

private theorem paired_value {g h : Gate} (ok : paired g h=true) {t u : ℕ} (eq : buyer u=value g.form t) :
    helper u=value h.form t := by
  obtain ⟨a,d⟩ := of_decide_eq_true ok
  have rate := congrArg (·*t) d
  rw [Nat.mul_assoc,Nat.mul_assoc] at rate
  change 1069882424722+5566277615616*u=g.form.constant+g.form.slope*t at eq
  unfold helper value; omega

private theorem ticket_sound {h : Gate} (ok : footTicket h=true) (t : ℕ) : Row314FootRank.Foot (value h.form t) := by
  obtain ⟨base,step⟩ := of_decide_eq_true ok
  let g : Gate := ⟨⟨916080274,679477248⟩,23,true⟩
  have mem : g ∈ Row314FootRank.b81_28 := by simp [g,Row314FootRank.b81_28]
  exact ⟨_,.of81_28,g,mem,(mod_linear h.form.constant h.form.slope t 679477248 (Nat.dvd_of_mod_eq_zero step)).trans base⟩

private theorem choose_peer {wide : Bool} {f : Form} {gs : List Gate} (book : cover wide f gs=true)
    {g : Gate} (mem : g∈gs) {t u : ℕ} (eq : buyer u=value g.form t)
    (cheap : CheapSix (value f t)) (safe : ¬Risk u) :
    ∃ h∈gs, helper u=value h.form t ∧ (wide=true → Row314FootRank.Foot (helper u)) := by
  have row := List.all_eq_true.mp book g mem
  rcases Bool.or_eq_true_iff.mp row with early|anyPeer
  · rcases Bool.or_eq_true_iff.mp early with no|ex
    · exact (miss_sound no eq).elim
    · exact (safe (exception_sound ex cheap eq)).elim
  obtain ⟨h,hm,hboth⟩ := List.any_eq_true.mp anyPeer
  obtain ⟨pair,foot⟩ := Bool.and_eq_true_iff.mp hboth
  have heq := paired_value pair eq
  refine ⟨h,hm,heq,?_⟩
  intro yes
  have tested : footTicket h=true := by simpa [yes] using foot
  rw [heq]; exact ticket_sound tested t

/-- A cheap source which issued the buyer gate can issue the helper gate at precisely
the same parameter. Wide books additionally exhibit an actual historical Foot ticket. -/
theorem carry (cert : ∀ {f gs}, Row314CarrySix.Book f gs → Summary f gs) {u b : ℕ}
    (cheap : CheapSix b) (edge : Row314CarrySix.Edge b (buyer u)) (safe : ¬Risk u) : Shield (helper u) := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,eq⟩ := edge
  have row : helper u%576=82 := by unfold helper; omega
  rcases cert reg with no | ⟨known,diff,book⟩ | ⟨chosen,book⟩
  · exact (miss_sound (List.all_eq_true.mp no g mem) eq).elim
  · obtain ⟨h,hm,heq,_⟩ := choose_peer book mem eq cheap safe
    have legacy : Row314RebookCompSix.LegacyH1 (helper u) :=
      ⟨row,gs,known,diff,h,hm,by rw [heq]; exact mod_linear _ _ t _ (dvd_refl _)⟩
    exact .seed (.seed (Or.inl legacy)) (Or.inr ⟨value f t,cheap,f,gs,reg,h,hm,t,rfl,heq⟩)
  · obtain ⟨h,hm,heq,ft⟩ := choose_peer book mem eq cheap safe
    have needed : Row314WideSix.Needed (helper u) := ⟨row,ft rfl,gs,chosen,h,hm,t,heq⟩
    exact .seed (.seed (Or.inr (Or.inl needed))) (Or.inr ⟨value f t,cheap,f,gs,reg,h,hm,t,rfl,heq⟩)

#print axioms carry
end CollatzConjecture.Row314CrossedCarryCore
