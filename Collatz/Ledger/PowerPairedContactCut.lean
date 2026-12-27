import Collatz.Ledger.PowerPairedContact

/-!
# Crossing at the actual buyer, or its first failed minus-five index

Orient the unbought comparison using a single physical endpoint, not
just the truth value of the biconditional Q. No predicate is changed.
-/
namespace CollatzConjecture.PowerPairedContact
open PowerCofactorJoins (A B left turn right b_cycle)
open PowerTradedPrice (factor)
open PowerSixBand (First)
open PowerAdjacentRules (Slot)
open PowerPairedLists (Prove Cross Goal)
open PowerPairedThird (Tree minfail inv early)
open PowerTwinPrice (Site)
open PowerLeftRay (iterate)
open PowerPairedUnit (one_mod two_mod)
open Row314CriticalTransfer (Inv)
open ThreeHeightSixGateCertificates (value)
open private arm matchArms from Collatz.Ledger.PowerCofactorJoins
set_option maxHeartbeats 6000000
set_option maxRecDepth 66000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {d b a y x z h r k l j m w u c e f n p v s : ℕ}
  {t : Slot → ℕ}

theorem lower (i : Inv P) (q : 0<v) : P (left v) ↔ P (B v) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero q.ne'
  rw [show left (j+1)=value (PowerHubPaths.line 7 65 0) j by
        unfold value PowerHubPaths.line left;dsimp;omega,
      show B (j+1)=value (arm (2^63) 5) j by unfold value arm B;dsimp;omega]
  exact matchArms (m:=80) (n:=63) i j (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem frame (site : Site d b a y x z h r k l j) (hi : 1 < m)
    (no : ¬Cross d b a y x z m t w u c e f) :
    Frame (Tree d b a x z m t w u c e f) d b m := by
  refine ⟨minfail hi no,inv,site.source.1,?_,?_,site.arms.fail .base
    (fun p => no ⟨_,.inr (.inl rfl),p⟩)⟩
  · intro n p g q
    exact ⟨fun h => .walk h (.base (.left ⟨⟨p,g⟩,.inl q⟩ .seed)),
      fun h => .walk h (.base (.right ⟨⟨p,g⟩,.inl q⟩ .seed))⟩
  intro n p g q
  exact ⟨fun h => .walk h (.base (.left ⟨⟨p,g⟩,.inr q⟩ .seed)),
    fun h => .walk h (.base (.right ⟨⟨p,g⟩,.inr q⟩ .seed))⟩

/-- These filters on the remaining index are purely numerical. -/
structure Remaining (d b a y m w p v : ℕ) : Prop where
  pos : 0<v
  upper : v≤p
  buyer : d=left v
  direction : a=9*d-1 ∧ y=d
  other : ∀ j, 0<j → b≠turn j
  primitive : ¬9∣v
  floor : m≤B v
  residue : v%3=2 → 3*m+1≤2*B v+1
  early : min (6*w+1) (2*m+1) ≤ (9*B v+5)/8

theorem Located.reduce (site : Site d b a y x z h r k l j)
    (hi : 1 < m) (no : ¬Cross d b a y x z m t w u c e f)
    (q : Located (Tree d b a x z m t w u c e f) d b p v) :
    Remaining d b a y m w p v := by
  have i:=(frame site hi no).inv
  have first:=minfail hi no
  have pos:=q.pos
  have l : ¬Tree d b a x z m t w u c e f d := by
    intro ok
    exact q.bad ((lower i pos).mp ((congrArg (Tree d b a x z m t w u c e f) q.buyer).mp ok))
  have a₁ : a=9*d-1 ∧ y=d := by
    rcases site.arms with ⟨rfl,rfl⟩|eq
    · exact (l .base).elim
    exact eq
  refine ⟨pos,q.upper,q.buyer,a₁,q.other,?_,?_,?_,?_⟩
  · rintro ⟨v,rfl⟩
    exact q.bad ((b_cycle i (by omega)).mpr (q.before (8*v) (by omega) (by omega)))
  · exact le_of_not_gt fun g => q.bad (first.earlier _ (by unfold B;omega) g)
  · intro k
    by_contra! bad
    exact q.bad (two_mod i first (by unfold B;omega)
      (by unfold PowerPairedUnit.next;omega))
  by_contra! bad
  have e:=PowerTriplingBand.step i (x:=B v) (by unfold B;omega)
  unfold PowerTriplingBand.next at e
  exact q.bad (e.mpr (one_mod i first early (by unfold B;omega) bad))

def Contact (n p : ℕ) := ∀ P : ℕ → Prop, Inv P → (P n ↔ P (B p))

theorem meet (eq : shortcutStep^[h] n=shortcutStep^[j] (B p)) : Contact n p := by
  intro P i
  rw [iterate i h n,iterate i j (B p),eq]

theorem exit {i g u : ℕ} (o : 0<u)
    (lo : n+1=2^i*u) (hi : 3^i*u=2^g*B p+1) : Contact n p := by
  intro P a
  rw [show n=2^i*u-1 by omega,Row314TowerZero.minus_line a i u o,hi,
    Nat.add_sub_cancel,Row314TowerZero.zero_line a]

theorem replace_nines (i : Inv P) (q : 0<s) (k : ℕ) :
    P (B (9^k*s)) ↔ P (B (8^k*s)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,b_cycle i (show 0<9^k*s by positivity),
      mul_left_comm 8,ih (by omega : 0<8*s),pow_succ,mul_assoc]

theorem Contact.shift (a : Contact n (9^k*s)) (q : 0<s) : Contact n (8^k*s) :=
  fun P i => (a P i).trans (replace_nines i q k)

theorem cut (site : Site d b a y x z h r k l j) (hi : 1 < m)
    (out : Goal x z m y t w u c e f n) (hit : Contact n p)
    (q : 0<p) (sm : A p < m)
    (cost : ∀ v, 0<v → d=right v → p<4608*factor v*v) :
    Cross d b a y x z m t w u c e f ∨
      ∃ v, Remaining d b a y m w p v ∧ Located (Tree d b a x z m t w u c e f) d b p v := by
  by_cases no : Cross d b a y x z m t w u c e f
  · exact .inl no
  have F:=frame site hi no
  obtain ⟨v,z⟩:=F.locate q sm cost (fun g => no ⟨n,out,(hit _ F.inv).mpr g⟩)
  exact .inr ⟨v,z.reduce site hi no,z⟩

theorem scale_cut (site : Site d b a y x z h r k l j) (hi : 1 < m)
    (out : Goal x z m y t w u c e f n) (hit : Contact n p)
    (q : 0<p) (room : 2^63*p≤74016*m) :
    Cross d b a y x z m t w u c e f ∨ ∃ v, Remaining d b a y m w p v := by
  by_cases no : Cross d b a y x z m t w u c e f
  · exact .inl no
  have F:=frame site hi no
  obtain ⟨v,z⟩:=F.locate_small q room (fun g => no ⟨n,out,(hit _ F.inv).mpr g⟩)
  exact .inr ⟨v,z.reduce site hi no⟩

theorem forward (site : Site d b a y x z h r k l j) (hi : 1 < m)
    (out : Goal x z m y t w u c e f n) (hit : Contact n p)
    (q : 0<p) (room : 2^63*p≤74016*m) (fw : a=d) :
    Cross d b a y x z m t w u c e f := by
  rcases scale_cut site hi out hit q room with c|⟨v,z⟩
  · exact c
  have e:=z.direction.1
  have a:=site.source.1.first.1
  omega

theorem at_turn (site : Site d b a y x z h r k l j) (hi : 1 < m)
    (out : Goal x z m y t w u c e f n) (hit : Contact n p)
    (q : 0<p) (sm : A p < m) (g : 0<v) (eq : d=turn v ∨ b=turn v) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have F:=frame site hi no
  exact no ⟨n,out,(hit _ F.inv).mpr (F.pay_turn g eq q sm)⟩

#print axioms lower
#print axioms frame
#print axioms Located.reduce
#print axioms meet
#print axioms exit
#print axioms replace_nines
#print axioms Contact.shift
#print axioms cut
#print axioms scale_cut
#print axioms forward
#print axioms at_turn
end CollatzConjecture.PowerPairedContact
