import Collatz.Community.Ledger.WalletGermContacts
namespace CollatzConjecture.WalletSlopeComponent
open AffineMergeChecker
open WalletGermContacts (Meet Route)
open private next_div ext_point from Collatz.Community.Ledger.WalletAffineUnitChain

variable {K : ℕ→Prop} (byTwo : ∀ s,K (2*s) ↔ K s) (byThree : ∀ s,K (3*s) ↔ K s)

include byTwo byThree

private theorem half (f : Aff) (ev : f.s%2=0) : K f.step.s ↔ K f.s :=by
  have eq:f.s=2*(f.s/2):=by omega
  have bridge:K (f.s/2) ↔ K f.s:=by
    simpa only [←eq] using (byTwo (f.s/2)).symm
  unfold Aff.step
  split
  · exact bridge
  · change K (3*f.s/2) ↔ _
    rw [show 3*f.s/2=3*(f.s/2) by omega];exact (byThree _).trans bridge

private theorem steps (f : Aff) (n : ℕ) (div : 2^n∣f.s) : K (Aff.step^[n] f).s ↔ K f.s :=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨even,more⟩:=next_div div
    rw [Function.iterate_succ_apply];exact (ih f.step more).trans (half byTwo byThree f even)

omit byThree in
private theorem powers (s d : ℕ) : K (s*2^d) ↔ K s :=by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [show s*2^(d+1)=2*(s*2^d) by ring];exact (byTwo _).trans ih

theorem contact {f g : Aff} {z : ℕ} (h : Meet f g z) : K f.s ↔ K g.s :=by
  obtain ⟨d,i,j,contacts⟩:=h
  let D:=max d (max i j)
  have deep : d≤D :=le_max_left ..
  let F:=f.at_ z (2^D)
  let G:=g.at_ z (2^D)
  have divisible (s k : ℕ) (fit : k≤D) : 2^k∣s*2^D :=by
    have v : 2^k∣2^D :=pow_dvd_pow _ fit
    exact dvd_mul_of_dvd_right v s
  have fd : 2^i∣F.s :=divisible f.s i ((le_max_left ..).trans (le_max_right ..))
  have gd : 2^j∣G.s :=divisible g.s j ((le_max_right ..).trans (le_max_right ..))
  have lifted : ∀ t,shortcutStep^[i] (f.eval (z+2^D*t))=shortcutStep^[j] (g.eval (z+2^D*t)) :=
    WalletGermContacts.deepen (P:=fun x=>shortcutStep^[i] (f.eval x)=shortcutStep^[j] (g.eval x)) deep contacts
  have eq : Aff.step^[i] F=Aff.step^[j] G :=by
    apply ext_point
    intro t
    rw [WalletAffineUnitChain.eval_steps _ _ fd,WalletAffineUnitChain.eval_steps _ _ gd]
    simpa only [F,G,Aff.eval_at] using lifted t
  calc K f.s ↔ K F.s :=(powers byTwo f.s D).symm
       _ ↔ K (Aff.step^[i] F).s :=(steps byTwo byThree F i fd).symm
       _ ↔ K (Aff.step^[j] G).s :=by rw [eq]
       _ ↔ K G.s :=steps byTwo byThree G j gd
       _ ↔ K g.s :=powers byTwo g.s D

theorem route {H : List Aff} {z : ℕ} {f g : Aff} (h : Route H z f g) : K f.s ↔ K g.s :=by
  induction h with
  | orbit m=>exact contact byTwo byThree m
  | @buy f _=>change K f.s ↔ K (9*f.s);rw [show 9*f.s=3*(3*f.s) by ring,byThree,byThree]
  | reverse _ ih=>exact ih.symm
  | trans _ _ ih ih'=>exact ih.trans ih'

/-- An orbit proof never needs a purchase outside the buyer's slope class. -/
theorem restrict [DecidablePred K] {H : List Aff} {z : ℕ} {f g : Aff}
    (h : Route H z f g) (yes : K f.s) : Route (H.filter (fun a=>decide (K a.s))) z f g :=by
  induction h with
  | orbit m=>exact .orbit m
  | buy mem=>exact .buy (List.mem_filter.mpr ⟨mem,decide_eq_true yes⟩)
  | reverse p ih=>exact .reverse (ih ((route byTwo byThree p).mpr yes))
  | trans p q ih jh=>exact .trans (ih yes) (jh ((route byTwo byThree p).mp yes))

omit byTwo byThree in
theorem prime {p : ℕ} (hp : p.Prime) (larger : 3<p) {f g : Aff} {z : ℕ}
    (h : Meet f g z) : p∣f.s ↔ p∣g.s :=by
  have two : ¬p∣2:=fun hit=>by have bad:=Nat.le_of_dvd (by decide : 0<2) hit;omega
  have three : ¬p∣3:=fun hit=>by have bad:=Nat.le_of_dvd (by decide : 0<3) hit;omega
  apply contact (K:=fun s=>p∣s) _ _ h
  · intro s;rw [hp.dvd_mul];simp [two]
  · intro s;rw [hp.dvd_mul];simp [three]
#print axioms contact
#print axioms route
#print axioms restrict
#print axioms prime
end CollatzConjecture.WalletSlopeComponent
