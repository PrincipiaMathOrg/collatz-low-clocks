import Collatz.Ledger.HLResidue

/-!
# Using all odd-prime tests at one priority witness

Along any allowed transfer consider all stable predicates, not just a
preselected handful. At a bounded escaping input only finitely many
odd primes can have eventually periodic power dates. One extra test
therefore suffices to maximize this family.
-/

namespace CollatzConjecture.HLAllPrimes

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice HLResidue
open Finset

variable {x y e f g : Seq} {L : List Test} {l : ℕ}

/-- Compare by every test which also admits prepending arbitrary gaps. -/
def Preserve (e f : Seq) : Prop :=
  ∀ t : Test, Prefix t → t.holds e → t.holds f

theorem Preserve.refl (e : Seq) : Preserve e e := fun _ _ => id

theorem Preserve.trans (a : Preserve e f) (b : Preserve f g) : Preserve e g :=
  fun t p h => b t p (a t p h)

theorem Preserve.keep (a : Preserve e f) (s : Stable L) : keep L e f :=
  fun t m => a t (s t m)

theorem shift (e : Seq) (i : ℕ) : Preserve e (fun n => e (i+n)) :=
  fun t _ h => t.tail h i

theorem schedule {p q : Terms} {d D : ℕ} {w : Seq} (s : Schedule x e p q d D w) :
    Preserve e (fun i => w (i+1)-w i) := fun t _ h => t.signed s h

theorem pre (f : Seq) (k : ℕ) : Preserve f (HLRestartPrice.cons k f) :=
  fun _ p h => p h k

def Good (e : Seq) (l : ℕ) : Prop :=
  l.Prime ∧ (2:ZMod l) ≠ 0 ∧ Aperiodic l e

theorem Preserve.good (a : Preserve e f) (b : Good e l) : Good f l := by
  obtain ⟨p,h,w⟩ := b
  let : Fact l.Prime := ⟨p⟩
  exact ⟨p,h,a (test h) (stable h) w⟩

def Maximal (e : Seq) : Prop :=
  ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → Preserve e f →
    ∀ {l : ℕ}, Good f l → Good e l

theorem carry (h : Maximal e) (t : Preserve e f) : Maximal f :=
  fun hy u v _ b => t.good (h hy u (t.trans v) b)

def marker : Test where
  holds := Maximal
  tail := fun h i => carry h (shift _ i)
  signed := fun s h => carry h (schedule s)

theorem marker_stable : Prefix marker := fun h k => carry h (pre _ k)

theorem large_prime (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) {B : ℕ}
    (bound : ∀ i, e i ≤ B) (p : l.Prime) (two : (2:ZMod l) ≠ 0)
    (large : 2^B < l) : Aperiodic l e := by
  let : Fact l.Prime := ⟨p⟩
  intro i j eq
  apply HLScopeLift.distinct hx u
  intro n
  have a := eq n
  have b := eq (n+1)
  dsimp only at a b
  rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1,date,date,pow_add,pow_add,a] at b
  have c := mul_left_cancel₀ (pow_ne_zero (date e (j+n)) two) b
  have v : (Nat.cast ((2:ℕ)^e (i+n)):ZMod l) = Nat.cast ((2:ℕ)^e (j+n)) := by
    push_cast
    exact c
  have t := (ZMod.natCast_eq_natCast_iff _ _ _).mp v
  have low (n : ℕ) : 2^e n < l :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (bound n)) large
  unfold Nat.ModEq at t
  rw [Nat.mod_eq_of_lt (low _),Nat.mod_eq_of_lt (low _)] at t
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective t

/-- Find a maximal profile among escapes above the current one. -/
theorem extension (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (b : HLScopeRange.Bounded e) :
    ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Preserve e f ∧ Maximal f := by
  classical
  obtain ⟨B,b⟩ := b
  let S (f : Seq) := (range (2^B+1)).filter (fun l => ¬Good f l)
  have ex : ∃ k : ℕ, ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Preserve e f ∧
      (S f).card = k := ⟨_,x,e,hx,u,Preserve.refl e,rfl⟩
  obtain ⟨y,f,hy,uy,hf,hk⟩ := Nat.find_spec ex
  refine ⟨y,f,hy,uy,hf,?_⟩
  intro z g hz uz v l good
  by_contra neg
  have sm : S g ⊆ S f := by
    intro k kf
    obtain ⟨a,t⟩ := mem_filter.mp kf
    exact mem_filter.mpr ⟨a,fun m => t (v.good m)⟩
  have bad : l ≤ 2^B := by
    by_contra! large
    exact neg (hf.good ⟨good.1,good.2.1,large_prime hx u b good.1 good.2.1 large⟩)
  have elt : l ∈ S f := mem_filter.mpr ⟨mem_range.mpr (by omega),neg⟩
  have strict : S g ⊂ S f :=
    ⟨sm,fun d => (mem_filter.mp (d elt)).2 good⟩
  have a := card_lt_card strict
  have least := Nat.find_min' ex
    (show ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Preserve e f ∧
      (S f).card=(S g).card from ⟨z,g,hz,uz,hf.trans v,rfl⟩)
  omega

theorem maximal (h : Compared L x e) (s : Stable L) (m : marker ∈ L)
    (b : HLScopeRange.Bounded e) : Maximal e := by
  obtain ⟨y,f,hy,u,p,k⟩ := extension h.marks h.escapes b
  exact (h.compare hy u (p.keep (stable_tests s))).1 marker (by simp [tests,m]) k

#print axioms Preserve.good
#print axioms marker_stable
#print axioms large_prime
#print axioms extension
#print axioms maximal

end CollatzConjecture.HLAllPrimes
