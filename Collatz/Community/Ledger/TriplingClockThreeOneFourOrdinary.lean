import Collatz.Community.Ledger.TriplingJoint224225Seven

/-! Ordinary profile (3,1,4) for the seven-profile reduction. At the positive
centre, one free comparison at the original parent closes the full high tower.
The other two mergers use only ordinary words on the common cofactor. -/
namespace CollatzConjecture.TriplingClockThreeOneFourOrdinary
open TriplingAffineRoute TriplingChargedClassRank
open TriplingTowerForkRoute (digits)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem coordinates {B u v : ℕ} (base : B=2*u) (adm : B%9=1)
    (odd : Odd v) (shape : 81*u=1+8*v) :
    ∃ k, B=82+288*k ∧ u=41+144*k ∧ v=415+1458*k := by
  obtain ⟨a,ha⟩:=odd
  have eq16 : u+16*(5*u)=9+16*a := by clear * - shape ha; omega
  have rem16 : u%16=9 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun n : ℕ => n%16) eq16
  let q:=u/16
  have rep : u=9+16*q := by
    dsimp [q]
    rw [←rem16]
    exact (Nat.mod_add_div u 16).symm
  have reprB : B=1+9*(B/9) := by rw [←adm]; exact (Nat.mod_add_div B 9).symm
  have eq9 : q+9*(7*q+4)=2+9*(2*(B/9)) := by clear * - base rep reprB; omega
  have rem9 : q%9=2 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun n : ℕ => n%9) eq9
  have repq : q=2+9*(q/9) := by rw [←rem9]; exact (Nat.mod_add_div q 9).symm
  refine ⟨q/9,?_,?_,?_⟩
  · clear * - base rep repq; omega
  · clear * - rep repq; omega
  · clear * - shape rep repq; omega

private theorem native {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (w : String) (x y : Form)
    (ok : follow (fun _ => false) x (digits w)=some y) : P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) _ _ _ ok

private theorem positive_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (41+144*k) ↔ P (415+1458*k)) ↔
    (P (1+(46+162*k)) ↔ P (1+9*(46+162*k))) := by
  have l:=native hp k "OHO" (41,144) (47,162) (by decide +kernel)
  change P (41+144*k) ↔ P (47+162*k) at l
  rw [show 1+(46+162*k)=47+162*k by omega, show 1+9*(46+162*k)=415+1458*k by omega]
  exact ⟨fun a => l.symm.trans a,fun a => l.trans a⟩

private theorem lap {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (x : ℕ) :
    P (1+4*x) ↔ P (1+3*x) := native hp x "OH" (1,4) (1,3) (by decide +kernel)

private theorem laps {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P (1+4^j*x) ↔ P (1+3^j*x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [show 4^(j+1)*x=4*(4^j*x) by ring,show 3^(j+1)*x=3^j*(3*x) by ring]
    have a:=lap hp (4^j*x)
    rw [show 3*(4^j*x)=4^j*(3*x) by ring] at a
    exact a.trans (ih _)

/-- Both physical arms undergo the same number of positive-centre laps. -/
private theorem reduced_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k j q : ℕ) (shape : 46+162*k=2*4^j*q) :
    (P (41+144*k) ↔ P (415+1458*k)) ↔
    (P (1+2*(3^j*q)) ↔ P (1+18*(3^j*q))) := by
  rw [positive_iff hp k,shape]
  have a:=laps hp j (2*q)
  have b:=laps hp j (18*q)
  rw [show 4^j*(2*q)=2*4^j*q by ring,show 3^j*(2*q)=2*(3^j*q) by ring] at a
  rw [show 4^j*(18*q)=9*(2*4^j*q) by ring,show 3^j*(18*q)=18*(3^j*q) by ring] at b
  exact ⟨fun h => a.symm.trans (h.trans b),fun h => a.trans (h.trans b.symm)⟩

private theorem odd_quart {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x : ℕ) (odd : x%2=1) : P (1+4*x) ↔ P x := by
  have h:=native hp (x/2) "OD" (1,2) (4,6) (by decide +kernel)
  change P (1+2*(x/2)) ↔ P (4+6*(x/2)) at h
  rw [show 1+2*(x/2)=x by omega,show 4+6*(x/2)=1+3*x by omega] at h
  exact (lap hp x).trans h.symm

private theorem four_adic (n : ℕ) (pos : 0<n) : ∃ j q, q%4≠0 ∧ n=4^j*q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%4=0
    · obtain ⟨j,q,hq,eqn⟩:=ih (n/4) (by omega) (by omega)
      exact ⟨j+1,q,hq,calc n = 4*(n/4) := by omega
                            _ = 4^(j+1)*q := by rw [eqn]; ring⟩
    · exact ⟨0,n,h,by simp⟩

private theorem free_parent (k : ℕ) : TriplingJoint224225Seven.Free (82+288*k) :=
  permit_free (x:=(82,288)) (by decide +kernel) k

private theorem free_gate (q : ℕ) : TriplingJoint224225Seven.Free (10+764411904*q) := by
  have f:=permit_free (bl:=TriplingJoint224225Seven.marks) (x:=(10,288)) (by decide +kernel) (2654208*q)
  change TriplingJoint224225Seven.Free (10+288*(2654208*q)) at f
  rwa [show 288*(2654208*q)=764411904*q by ring] at f

/-- The actual helper and original-parent prices under Seven.rank. -/
theorem prices (k q : ℕ) (shape : 46+162*k=536870912*q) :
    TriplingJoint224225Seven.rank (10+764411904*q)=10+764411904*q ∧
    TriplingJoint224225Seven.rank (82+288*k)=82+288*k ∧
    TriplingJoint224225Seven.rank (10+764411904*q)<TriplingJoint224225Seven.rank (82+288*k) := by
  have c : TriplingJoint224225Seven.rank (10+764411904*q)=10+764411904*q := rank_free (free_gate q)
  have b : TriplingJoint224225Seven.rank (82+288*k)=82+288*k := rank_free (free_parent k)
  exact ⟨c,b,by rw [c,b]; omega⟩

private theorem plus_on_ray {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (height : 536870912∣(415+1458*k)-1)
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (82+288*k)) :
    P (41+144*k) ↔ P (415+1458*k) := by
  rw [show (415+1458*k)-1=9*(46+162*k) by omega] at height
  have cop : Nat.Coprime 536870912 9 := by decide +kernel
  obtain ⟨q,hq⟩:=cop.dvd_of_dvd_mul_left height
  apply (positive_iff hp k).mpr
  rw [hq,show 9*(536870912*q)=4831838208*q by ring]
  have lo:=native hp q "OHOHOHOHOHOHODDID" (1,536870912) (10,764411904) (by decide +kernel)
  have hi:=native hp q "OHOHOHOHOHOHOHOHOHOHOHOHOHOHODDIDDIDIIDDIIDDDIIDI"
    (1,4831838208) (89,6879707136) (by decide +kernel)
  change P (1+536870912*q) ↔ P (10+764411904*q) at lo
  change P (1+4831838208*q) ↔ P (89+6879707136*q) at hi
  have gate:=below (10+764411904*q) (by omega) (by omega) (prices k q hq).2.2
  rw [show 9*(10+764411904*q)-1=89+6879707136*q by omega] at gate
  exact lo.trans (gate.trans hi.symm)

/-- Every cofactor of the positive tower in the literal ordinary callback,
using only strict Below at the original parent. -/
theorem positive {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B u v : ℕ}
    (base : B=2*u) (adm : B%9=1) (odd : Odd v) (shape : 81*u=1+8*v)
    (height : 2^29∣v-1) (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) :
    P u ↔ P v := by
  obtain ⟨k,rfl,rfl,rfl⟩:=coordinates base adm odd shape
  exact plus_on_ray hp k height below

/-- The shared positive-cofactor comparison below the fourteen-lap threshold. -/
def Bounded (P : ℕ→Prop) (k : ℕ) : Prop := ∀ j q : ℕ, j<14 → q%4≠0 →
    46+162*k=2*4^j*q → (P (1+2*(3^j*q)) ↔ P (1+18*(3^j*q)))

/-- The exact ordinary residual on the entire physical ray. The common
cofactor ranges over every admissible positive value at each remaining lap. -/
theorem bounded_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (82+288*k)) :
    (P (41+144*k) ↔ P (415+1458*k)) ↔ Bounded P k := by
  constructor
  · exact fun h j q _ _ eqn => (reduced_iff hp k j q eqn).mp h
  · intro h
    obtain ⟨j,q,hq,eqn⟩:=four_adic (23+81*k) (by omega)
    have repr : 46+162*k=2*4^j*q := by rw [show 2*4^j*q=2*(4^j*q) by ring,←eqn]; omega
    by_cases small : j<14
    · exact (reduced_iff hp k j q repr).mpr (h j q small hq repr)
    · have dvd : 4^14∣4^j := Nat.pow_dvd_pow 4 (by omega)
      obtain ⟨a,ha⟩:=dvd
      apply plus_on_ray hp k _ below
      refine ⟨9*a*q,?_⟩
      rw [show (415+1458*k)-1=9*(46+162*k) by omega,repr,ha]
      ring

/-- Two direct ordinary mergers for the common cofactor of the normalized
pair. Their words are independent of the positive lap count. -/
def NativeCore (j q : ℕ) : Prop := (3^j*q)%2048=105 ∨
  ∃ z, q=2*z ∧ z%2=1 ∧ (3^j*z)%512=237

private theorem odd_core {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (m : ℕ) (cl : m%2048=105) : P (1+2*m) ↔ P (1+18*m) := by
  have l:=native hp (m/2048) "OOHHOOOHHOHH" (211,4096) (38,729) (by decide +kernel)
  have r:=native hp (m/2048) "OOHHHHHOHHHO" (1891,36864) (38,729) (by decide +kernel)
  change P (211+4096*(m/2048)) ↔ P (38+729*(m/2048)) at l
  change P (1891+36864*(m/2048)) ↔ P (38+729*(m/2048)) at r
  rw [show 1+2*m=211+4096*(m/2048) by omega,show 1+18*m=1891+36864*(m/2048) by omega]
  exact l.trans r.symm

private theorem even_core {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x : ℕ) (cl : x%512=237) : P x ↔ P (9*x) := by
  have l:=native hp (x/512) "OHHOHOOHH" (237,512) (38,81) (by decide +kernel)
  have r:=native hp (x/512) "OHHHHHHHO" (2133,4608) (38,81) (by decide +kernel)
  change P (237+512*(x/512)) ↔ P (38+81*(x/512)) at l
  change P (2133+4608*(x/512)) ↔ P (38+81*(x/512)) at r
  rw [show 237+512*(x/512)=x by omega] at l
  rw [show 2133+4608*(x/512)=9*x by omega] at r
  exact l.trans r.symm

/-- Both normalized cofactor classes merge directly for every positive lap
count and every cofactor. This comparison uses no helper and no interval. -/
theorem native_merger {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k j q : ℕ) (eqn : 46+162*k=2*4^j*q) (cl : NativeCore j q) :
    P (41+144*k) ↔ P (415+1458*k) := by
  rcases cl with odd|⟨z,rfl,oz,even⟩
  · exact (reduced_iff hp k j q eqn).mpr (odd_core hp _ odd)
  · apply (reduced_iff hp k j (2*z) eqn).mpr
    have ox : (3^j*z)%2=1 := Nat.odd_iff.mp (((by decide : Odd 3).pow).mul (Nat.odd_iff.mpr oz))
    have lo:=odd_quart hp (3^j*z) ox
    have hi:=odd_quart hp (9*(3^j*z)) (by omega)
    rw [show 2*(3^j*(2*z))=4*(3^j*z) by ring,
        show 18*(3^j*(2*z))=4*(9*(3^j*z)) by ring]
    exact lo.trans ((even_core hp _ even).trans hi.symm)

/-- At the first lap the two simultaneous mergers include these full physical
negative-displacement towers. -/
theorem negative {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B u v : ℕ}
    (base : B=2*u) (adm : B%9=1) (odd : Odd v) (shape : 81*u=1+8*v)
    (height : 2048∣v+1707 ∨ 4096∣v+2205) : P u ↔ P v := by
  obtain ⟨k,rfl,rfl,rfl⟩:=coordinates base adm odd shape
  rcases height with h|h
  · obtain ⟨e,he⟩:=h
    have modEq : (46+162*k)+2048*(7*(46+162*k)+1329)=948+2048*(1593*e) := by
      calc _ = 948+1593*((415+1458*k)+1707) := by ring
           _ = _ := by rw [he]; ring
    have c:=congrArg (fun x : ℕ => x%2048) modEq
    simp only [Nat.add_mul_mod_self_left,Nat.reduceMod] at c
    let z:=237+512*((46+162*k)/2048)
    apply native_merger hp k 0 (2*z)
    · dsimp [z]; clear * - c; omega
    · right; exact ⟨z,rfl,by dsimp [z]; omega,by dsimp [z]; omega⟩
  · obtain ⟨e,he⟩:=h
    have modEq : (46+162*k)+4096*(8*(46+162*k)+1961)=210+4096*(3641*e) := by
      calc _ = 210+3641*((415+1458*k)+2205) := by ring
           _ = _ := by rw [he]; ring
    have c:=congrArg (fun x : ℕ => x%4096) modEq
    simp only [Nat.add_mul_mod_self_left,Nat.reduceMod] at c
    let q:=105+2048*((46+162*k)/4096)
    apply native_merger hp k 0 q
    · dsimp [q]; clear * - c; omega
    · left; dsimp [q]; omega

/-- The ordinary residual after the two native mergers at every remaining
lap. It contains a single shared cofactor for the lower and upper labels. -/
def Pruned (P : ℕ→Prop) (k : ℕ) : Prop := ∀ j q : ℕ, j<14 → q%4≠0 →
  46+162*k=2*4^j*q → ¬NativeCore j q → (P (1+2*(3^j*q)) ↔ P (1+18*(3^j*q)))

theorem pruned_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (82+288*k)) :
    (P (41+144*k) ↔ P (415+1458*k)) ↔ Pruned P k := by
  rw [bounded_iff hp k below]
  constructor
  · exact fun h j q small unit eqn _ => h j q small unit eqn
  · intro h j q small unit eqn
    by_cases cl : NativeCore j q
    · exact (reduced_iff hp k j q eqn).mp (native_merger hp k j q eqn cl)
    · exact h j q small unit eqn cl

/-- The six other callbacks in the literal seven-profile reduction. -/
def Other (P : ℕ→Prop) : Prop := ∀ d D g u v : ℕ,
  (g,d,D)∈TriplingJoint224225Seven.profiles → (g,d,D)≠(3,1,4) →
  TriplingJoint224225Seven.Free (2^d*u) → (2^d*u)%9=1 → Odd u → Odd v →
  3^D*u=1+2^g*v → TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (2^d*u) → (P u ↔ P v)

/-- Replace the (3,1,4) component of the ordinary seven-profile Remaining
callback by its pruned cofactor comparison at the same original parent. -/
theorem remaining_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    TriplingJoint224225Seven.Remaining P ↔ Other P ∧
    ∀ k, TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (82+288*k) → Pruned P k := by
  constructor
  · intro all
    refine ⟨fun d D g u v mem _ => all d D g u v mem,?_⟩
    intro k below
    apply (pruned_iff hp k below).mp
    have b : 2^1*(41+144*k)=82+288*k := by omega
    apply all 1 4 3 (41+144*k) (415+1458*k) (by decide +kernel)
    · rw [b]; exact free_parent k
    · rw [b]; omega
    · exact ⟨20+72*k,by omega⟩
    · exact ⟨207+729*k,by omega⟩
    · norm_num; omega
    · rwa [b]
  · rintro ⟨other,core⟩ d D g u v mem free adm oddU oddV shape below
    by_cases row : (g,d,D)=(3,1,4)
    · have vals : g=3 ∧ d=1 ∧ D=4 := by simpa only [Prod.mk.injEq] using row
      obtain ⟨rfl,rfl,rfl⟩:=vals
      have sh : 81*u=1+8*v := shape
      have ad : (2*u)%9=1 := adm
      obtain ⟨k,b,rfl,rfl⟩:=coordinates (B:=2*u) rfl ad oddV sh
      have paid : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (82+288*k) := by
        change TriplingAgreementBelowWith TriplingJoint224225Seven.rank P (2*(41+144*k)) at below
        rwa [b] at below
      exact (pruned_iff hp k paid).mpr (core k paid)
    · exact other d D g u v mem row free adm oddU oddV shape below

#print axioms prices
#print axioms positive
#print axioms bounded_iff
#print axioms native_merger
#print axioms negative
#print axioms pruned_iff
#print axioms remaining_iff
end CollatzConjecture.TriplingClockThreeOneFourOrdinary
