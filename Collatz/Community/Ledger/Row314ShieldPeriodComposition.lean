import Collatz.Community.Ledger.Row314ShieldPeriodBooks
namespace CollatzConjecture.Row314ShieldPeriodComposition
open ThreeHeightSixGateCertificates (Form value)
open Row314ShieldPeriodRules
open Row314ShieldPeriodData

theorem convert {A B : ℕ→Prop} {cut p : ℕ} (equiv : ∀n,A n ↔ B n)
    (law : PeriodicAbove B cut p) : PeriodicAbove A cut p :=
  fun n hn => (equiv n).trans ((law n hn).trans (equiv _).symm)

theorem either {A B : ℕ→Prop} {c p} (l : PeriodicAbove A c p) (r : PeriodicAbove B c p) :
    PeriodicAbove (fun n => A n ∨ B n) c p := fun n hn => or_congr (l n hn) (r n hn)

theorem both {A B : ℕ→Prop} {c p} (l : PeriodicAbove A c p) (r : PeriodicAbove B c p) :
    PeriodicAbove (fun n => A n ∧ B n) c p := fun n hn => and_congr (l n hn) (r n hn)

theorem some_at {ι : Type} {E : ι→Prop} {A : ι→ℕ→Prop} {c p}
    (law : ∀ i,E i → PeriodicAbove (A i) c p) : PeriodicAbove (fun n => ∃i,E i ∧ A i n) c p := by
  intro n hn
  constructor <;> rintro ⟨i,hi,v⟩
  · exact ⟨i,hi,(law i hi n hn).mp v⟩
  · exact ⟨i,hi,(law i hi n hn).mpr v⟩

theorem phase {c p base rem : ℕ} (z : p%base=0) :
    PeriodicAbove (fun n=>n%base=rem) c p := by
  intro n _
  simp [Nat.add_mod,z]

theorem reaches {cut period : ℕ} (g : Form) (fit : Fits cut period g) :
    PeriodicAbove (fun n => ∃t,n=value g t) cut period := by
  have tr : PeriodicAbove (fun _ => True) 0 1 := by intro _ _; rfl
  have valid : Valid 0 1 cut period ⟨0,0⟩ g := by
    exact ⟨fit.1,by decide,fit.2.1,fit.2.2,by simp, Nat.zero_le _⟩
  apply convert (B:=Image (fun _ => True) ⟨0,0⟩ g) _ (image_of_valid tr _ _ valid)
  intro n
  simp [Image]

theorem enlarge {A : ℕ→Prop} {c p d q} (law : PeriodicAbove A c p)
    (start : c≤d) (m : p*(q/p)=q) : PeriodicAbove A d q := by
  intro n hn
  simpa only [m] using iterate law n (q/p) (start.trans hn)

theorem used : PeriodicAbove (fun n => Row314ShieldOriginalLookup.used n=true) sixCut sixP := by
  apply convert Row314ShieldOriginalLookup.used_iff
  apply some_at
  intro rs reg
  apply some_at
  intro r hr
  exact reaches r.gate.form (of_decide_eq_true (List.all_eq_true.mp (used_census reg) r hr))

def Concat (R : ℕ→Prop) (c : ℕ) := ∃ b,R b ∧ Row314CarrySix.Edge b c

theorem concat_iff (R : ℕ→Prop) (c : ℕ) : Concat R c ↔
    ∃ f, ∃ gs,Row314CarrySix.Book f gs ∧
      ∃ g ∈ gs, Image R f g.form c := by
  constructor
  · rintro ⟨b,ok,f,gs,book,g,mem,t,rfl,rfl⟩
    exact ⟨f,gs,book,g,mem,t,rfl,ok⟩
  · rintro ⟨f,gs,book,g,mem,t,rfl,ok⟩
    exact ⟨_,ok,f,gs,book,g,mem,t,rfl,rfl⟩

theorem unrestricted {ι : Type} {A : ι→ℕ→Prop} {c p} (law : ∀i,PeriodicAbove (A i) c p) :
    PeriodicAbove (fun n => ∃i,A i n) c p := by
  intro n hn
  exact exists_congr (fun i => law i n hn)

theorem incoming (A : ℕ→Prop) (law : PeriodicAbove A sixCut sixP) :
    PeriodicAbove (Concat A) ownCut seedP := by
  apply convert (concat_iff A)
  apply unrestricted
  intro f
  apply some_at
  intro gs reg
  apply some_at
  intro g mem
  have pair := of_decide_eq_true (List.all_eq_true.mp (Row314ShieldPeriodBooks.carry_census reg) g mem)
  exact image_of_valid law f g.form pair.2

theorem bare : PeriodicAbove (fun n => ∃b, Row314CarrySix.Edge b n) sixCut sixP := by
  apply convert (B:=fun n=>∃ f,∃ gs,Row314CarrySix.Book f gs ∧ ∃ g∈gs,∃t,n=value g.form t)
  · intro n
    constructor
    · rintro ⟨b,f,gs,reg,g,mem,t,rfl,rfl⟩; exact ⟨f,gs,reg,g,mem,t,rfl⟩
    · rintro ⟨f,gs,reg,g,mem,t,rfl⟩; exact ⟨_,f,gs,reg,g,mem,t,rfl,rfl⟩
  · apply unrestricted
    intro f
    apply some_at
    intro gs reg
    apply some_at
    intro g mem
    have pair := of_decide_eq_true (List.all_eq_true.mp (Row314ShieldPeriodBooks.carry_census reg) g mem)
    exact reaches g.form pair.1

end CollatzConjecture.Row314ShieldPeriodComposition
