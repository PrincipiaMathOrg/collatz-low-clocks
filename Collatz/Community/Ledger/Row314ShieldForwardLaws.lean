import Collatz.Community.Ledger.Row314ShieldPeriodComposition
namespace CollatzConjecture.Row314ShieldForwardLaws
open ThreeHeightSixGateCertificates (Form value)
open Row314ShieldPeriodRules (Image Valid)
open Row314ShieldPeriodData
open Row314ShieldPeriodComposition (Concat concat_iff)
def Forward (A : ℕ→Prop) (p : ℕ) := ∀ n, A n → A (n+p)
theorem cycle {A : ℕ→Prop} {p} (one : Forward A p) (n k : ℕ) (hit : A n) : A (n+p*k) := by
  induction k with
  | zero => simpa using hit
  | succ k ih => simpa only [Nat.mul_succ,←Nat.add_assoc] using one _ ih
theorem convert {A B : ℕ→Prop} {p} (equiv : ∀n,A n ↔ B n) (law : Forward B p) : Forward A p :=
  fun n h => (equiv _).mpr (law n ((equiv n).mp h))
theorem either {A B : ℕ→Prop} {p} (l : Forward A p) (r : Forward B p) :
    Forward (fun n => A n ∨ B n) p := fun n h => h.elim (fun a => Or.inl (l n a)) (fun b => Or.inr (r n b))
theorem both {A B : ℕ→Prop} {p} (l : Forward A p) (r : Forward B p) :
    Forward (fun n => A n ∧ B n) p := fun n h => ⟨l n h.1,r n h.2⟩
theorem some_at {ι : Type} {E : ι→Prop} {A : ι→ℕ→Prop} {p} (law : ∀i,E i → Forward (A i) p) :
    Forward (fun n => ∃i,E i ∧ A i n) p := by
  rintro n ⟨i,h,a⟩; exact ⟨i,h,law i h n a⟩
theorem unrestricted {ι : Type} {A : ι→ℕ→Prop} {p} (law : ∀i,Forward (A i) p) :
    Forward (fun n => ∃i,A i n) p := by
  rintro n ⟨i,a⟩; exact ⟨i,law i n a⟩
theorem phase {p base rem : ℕ} (z : p%base=0) : Forward (fun n=>n%base=rem) p := by
  intro n h; simpa [Nat.add_mod,z] using h
theorem image_of_valid {A : ℕ→Prop} {a p b q} (law : Forward A p)
    (f g : Form) (v : Valid a p b q f g) : Forward (Image A f g) q := by
  obtain ⟨pos,pp,fb,mod1,mod2,rate⟩ := v
  rintro _ ⟨t,rfl,hit⟩
  have eq1 : g.slope*(q/g.slope)=q := by have := Nat.mod_add_div q g.slope; omega
  have eq2 : p*((f.slope*(q/g.slope))/p)=f.slope*(q/g.slope) := by
    have := Nat.mod_add_div (f.slope*(q/g.slope)) p; omega
  refine ⟨t+q/g.slope,by simp [value,Nat.mul_add,eq1,Nat.add_assoc],?_⟩
  have h := cycle law _ ((f.slope*(q/g.slope))/p) hit
  simpa [value,Nat.mul_add,eq2,Nat.add_assoc] using h
theorem reaches {cut p} (g : Form) (fit : Fits cut p g) : Forward (fun n=>∃t,n=value g t) p := by
  rintro n ⟨t,rfl⟩
  have eq : g.slope*(p/g.slope)=p := by have := Nat.mod_add_div p g.slope; have := fit.2.2; omega
  exact ⟨t+p/g.slope,by simp [value,Nat.mul_add,eq,Nat.add_assoc]⟩
theorem enlarge {A : ℕ→Prop} {p q} (law : Forward A p) (fit : p*(q/p)=q) : Forward A q := by
  intro n h; simpa only [fit] using cycle law n (q/p) h
theorem used : Forward (fun n => Row314ShieldOriginalLookup.used n=true) sixP := by
  apply convert Row314ShieldOriginalLookup.used_iff
  apply some_at
  intro rs reg
  apply some_at
  intro r hr
  exact reaches r.gate.form (of_decide_eq_true (List.all_eq_true.mp (used_census reg) r hr))

theorem incoming (A : ℕ→Prop) (law : Forward A sixP) :
    Forward (Concat A) seedP := by
  apply convert (concat_iff A)
  apply unrestricted
  intro f
  apply some_at
  intro gs reg
  apply some_at
  intro g mem
  have pair := of_decide_eq_true (List.all_eq_true.mp (Row314ShieldPeriodBooks.carry_census reg) g mem)
  exact image_of_valid law f g.form pair.2

theorem bare : Forward (fun n => ∃b, Row314CarrySix.Edge b n) sixP := by
  refine convert (A:=fun n=>∃b,Row314CarrySix.Edge b n) (p:=sixP) (B:=fun n=>∃ f,∃ gs,Row314CarrySix.Book f gs ∧ ∃ g∈gs,∃t,n=value g.form t) ?_ ?_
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


#print axioms incoming
end CollatzConjecture.Row314ShieldForwardLaws
