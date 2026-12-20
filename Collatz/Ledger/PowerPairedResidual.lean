import Collatz.Ledger.PowerPairedStrict

/-!
# Restricting every remaining witness

The alternative prices cover every m. Two strict comparison sectors
are removed at arbitrary heights. No 9w+1 divisible by 2^47 is needed.
-/
namespace CollatzConjecture.PowerPairedStrict
open PowerPairedHeight (Derive Win Allowed)
open PowerShortWitness (Missing)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {d b a y x z m h v k l j w u : ℕ} {t : Slot → ℕ}

theorem joint_cost (r : Room P m w x) (f : Allowed m w) : x ≤ m ∨ w ≤ 17*m := by
  have s:=PowerTriplingBand.at_first r.inv r.first
  have o:=s.bits
  have c:=s.trit
  have l:=f.seven
  have i:=f.short
  by_cases e : m%24=15
  · exact cost r e
  right
  omega

def Height (w x : ℕ) := ∀ h u, u%2=1 →
  (9*w+1=128*(4^h*u) ∨ 9*w+1=256*(4^h*u)) → x ≤ 3^h*u

theorem height (r : Room P m w x) (s : Missing P w) (f : Allowed m w) : Height w x := by
  intro h u o e
  exact e.elim (false_branch r (joint_cost r f) s o) (true_branch r s o)

theorem ratio (y : 20 ≤ h) : 34993*3^h < 128*4^h := by
  induction h, y using Nat.le_induction with
  | base => decide
  | succ h y ih => rw [pow_succ,pow_succ];omega

theorem height_lt (p : Height w x) (z : m ≤ 27*x) (f : w ≤ 144*m)
    (o : u%2=1) (e : 9*w+1=128*(4^h*u) ∨ 9*w+1=256*(4^h*u)) : h<20 := by
  by_contra! l
  have k:=p h u o e
  have a:=Nat.mul_lt_mul_of_pos_right (ratio l) (show 0<u by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at a
  have b:=Nat.le_mul_of_pos_left u (show 0<3^h by positivity)
  omega

theorem exclude_high (p : Height w x) (z : m ≤ 27*x) (f : w ≤ 144*m) : ¬(2^47 ∣ 9*w+1) := by
  rintro ⟨c,e⟩
  have g : c ≠ 0 := by intro h;rw [h,Nat.mul_zero] at e;omega
  obtain ⟨a,u,o,rfl⟩:=Nat.exists_eq_two_pow_mul_odd g
  have y:=Nat.odd_iff.mp o
  apply (show ¬(20+a/2<20) by omega)
  apply height_lt p z f y
  have l : (2:ℕ)^(2*(a/2))=4^(a/2) := by rw [pow_mul];rfl
  rw [e,pow_add]
  rcases (show a=2*(a/2) ∨ a=2*(a/2)+1 by omega) with b|b
  · left
    conv => lhs; rw [b,l]
    ring
  right
  conv => lhs; rw [b,pow_succ (2:ℕ) (2*(a/2)),l]
  ring

theorem room (hi : 1 < m) (no : ¬Win d b x z m t w) :
    Room (Derive d b x z m t w) m w x := by
  exact ⟨Derive.inv,⟨hi,fun g => no ⟨_,.inl (.inr (.inr (.inl rfl))),g⟩,
    fun _ p e => .input (.inl ⟨p,e⟩)⟩,Derive.early,
    fun _ l o g => .walk g (.base (.up o (by omega) .seed))⟩

theorem miss (f : Allowed m w) (no : ¬Win d b x z m t w) :
    Missing (Derive d b x z m t w) w :=
  ⟨f.odd,.single,fun q => no ⟨_,.inr rfl,q⟩,.triple⟩

structure Retain (m w x : ℕ) : Prop extends Allowed m w where
  budget : x ≤ m ∨ w ≤ 17*m
  strict : Height w x
  bounded : ¬(2^47 ∣ 9*w+1)

theorem retain (hi : 1 < m) (z₀ : m ≤ 27*x) (f : Allowed m w)
    (no : ¬Win d b x z m t w) : Retain m w x := by
  have r:=room hi no
  have g:=height r (miss f no) f
  exact ⟨f,joint_cost r f,g,exclude_high g z₀ f.upper⟩

theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m w, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Residual x z m t → x≤203*m → z≤769*m → Retain m w x →
      Buy d b a x z v k j ∨ Win d b x z m t w := by
  rw [PowerPairedHeight.joint_iff]
  constructor
  · intro ok d b a y x z h v k l j t m w g s e f c r p q i
    exact ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ g s e f c r p q i.toAllowed
  intro solve d b a y x z h v k l j t m w g s e f c r p q i
  by_cases no : Win d b x z m t w
  · exact .inr no
  have hi:=f.price.high
  exact solve _ _ _ _ _ _ _ _ _ _ _ _ _ _ g s e f c r p q (retain (by omega) c.min_up i no)

#print axioms joint_cost
#print axioms height
#print axioms ratio
#print axioms height_lt
#print axioms exclude_high
#print axioms room
#print axioms miss
#print axioms retain
#print axioms joint_iff
end CollatzConjecture.PowerPairedStrict
