import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingClockThirteenPhaseThreeBand

/-!
# Profile (0,2) of upper clock 13, every cofactor

B = u odd, 9u = 1 + 2^13 v, v odd, u ≡ 1 mod 9, so u = 60985 + 147456 k.
Upper arm: 9B − 1 has the label of v, and 38 v < B.
Lower arm: a ternary tree on k. Every class has a checked route below the parent
budget B (25 word leaves and three tower-fork leaves) except one chain of classes that
ends, twelve levels down, in the single class B ≡ 1 mod 3^14. There B carries the
ternary charge, so its own weight is at least 2^20 B and the initial interval
applies to B itself.
-/
namespace CollatzConjecture.TriplingClockThirteenDepthZeroPhaseTwo
open TriplingTowerForkRoute

/-- A cover tree with one more kind of leaf: the progression lies in the
charged class 1 mod 3^14. -/
inductive Chain where
  | leaf (c : Cover)
  | charged
  | three (l m r : Chain)

def ok (F den : ℕ) : Chain → ℕ → ℕ → Bool
  | .leaf c, a, s => accepts F den c a s
  | .charged, a, s => decide (a%4782969=1 ∧ s%4782969=0)
  | .three l m r, a, s => ok F den l a (3*s) && ok F den m (a+s) (3*s) && ok F den r (a+2*s) (3*s)

private theorem form_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) : (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

/-- Each point of an accepted chain tree either descends under the budget or is
in the charged class. -/
theorem chain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B F den : ℕ}
    (below : TriplingAgreementBelowWith W P B)
    (t : Chain) (a s k : ℕ) (h : ok F den t a s=true) (budget : F*(a+s*k) ≤ W B) :
    (∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y)) ∨ (a+s*k)%4782969=1 := by
  induction t generalizing a s k with
  | leaf c =>
    simp only [ok] at h
    exact Or.inl (cover_sound hp hw below c a s k h budget)
  | charged =>
    simp only [ok, decide_eq_true_eq] at h
    exact Or.inr (form_mod a s k _ _ h.1 h.2)
  | three l m r hl hm hr =>
    simp only [ok,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget

private def tree : Chain :=
  (.three
    (.three
      (.leaf (.word "OHOOHODDIRHOOHODDIIIIGHOOHHHOHOHODDIDDIDIIIRHHH"))
      (.three
        (.leaf (.word "OHOOHODDIRHODDDDIDIRHOHOHHHH"))
        (.leaf (.word "OHOOHODDIRHOOHODDIIIIGHOOHHHOHOHODDIDDIDIIIRHHH"))
        (.leaf (.word "OHOOHODDIRHOOHODDIIIIGHOOHHHOHOHODDIDDIDIIIRHHH")))
      (.leaf (.word "OHOOHODDIRHOOHODDIIIIGHOOHHHOHOHODDIDDIDIIIRHHH")))
    (.three
      (.leaf (.word "OHOOHODDIRHOOHODDIIIIGHOOHHHOHOHODDIDDIDIIIRHHH"))
      (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
      (.three
        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
        (.three
          (.three
            (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
            (.three
              (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
              (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
              (.three
                (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                (.three
                  (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                  (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                  (.three
                    (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                    (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                    (.three
                      (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                      (.three
                        (.three
                          (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "DIDIDDDIIDROOOOHHHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                          .charged
                          (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "DIDIDDDIIDROOOOHHHOHODDIDDIDRDIDROOHOOOHHHOHH")))
                        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))
                      (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))))
                (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))))
            (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))
          (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
          (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))
        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))))
    (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH")))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem treeChecked : ok 1 38 tree 60985 147456=true := by decide +kernel

private theorem heavy {u : ℕ} (h : u%4782969=1) : 1048576*u ≤ extendedTriplingWeight u := by
  unfold extendedTriplingWeight
  split_ifs <;> omega

private theorem cofactor {u v : ℕ} (adm : u%9=1) (hv : Odd v) (physical : 9*u=1+8192*v) :
    60985+147456*(u/147456)=u := by
  obtain ⟨t,ht⟩ := hv
  omega

private theorem posOf {u : ℕ} (adm : u%9=1) : 0<u := by omega

private theorem smallOf {u v : ℕ} (physical : 9*u=1+8192*v) : 38*v<u := by omega

private theorem bigOf {u w : ℕ} (hu : 0<u) (h : 1048576*u ≤ w) : 38*u<w := by omega

attribute [irreducible] tree

set_option maxHeartbeats 1600000 in
private theorem row {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (adm : u%9=1) (hv : Odd v) (physical : 9*u=1+8192*v)
    (upper : P (9*u-1) ↔ P v)
    (below : TriplingAgreementBelowWith W P u) : P u ↔ P (9*u-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, u=60985+147456*k := ⟨u/147456,(cofactor adm hv physical).symm⟩
  have hu := posOf adm
  have rank := (extendedTriplingWeight_ge (60985+147456*k)).trans (hw.1 _)
  have vPay := TriplingInitialInterval38.initial_interval hp hw below hv.pos
    ((smallOf physical).trans_le rank)
  have budget : 1*(60985+147456*k) ≤ W (60985+147456*k) := (one_mul _).le.trans rank
  rcases chain_sound hp hw below tree 60985 147456 k treeChecked budget with
    ⟨z,zPos,zFee,zLab⟩ | charged
  · exact (zLab.trans (TriplingInitialInterval38.initial_interval hp hw below zPos
      (zFee.trans_le budget))).trans (upper.trans vPay).symm
  · have big := bigOf hu ((heavy charged).trans (hw.1 _))
    exact (TriplingInitialInterval38.initial_interval hp hw below hu big).trans
      (upper.trans vPay).symm

/-- Physical depth and exponent pair covered by this certificate. -/
def clockThirteenDepthZeroPhaseTwoProfiles : List (ℕ × ℕ) := [(0,2)]

/-- Profile (0,2) at upper clock 13, for every compatible rank and every odd
cofactor. -/
theorem triplingClockThirteenDepthZeroPhaseTwoAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (profile : (d,D) ∈ clockThirteenDepthZeroPhaseTwoProfiles)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have pair : (d,D)=(0,2) := by simpa [clockThirteenDepthZeroPhaseTwoProfiles] using profile
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have e0 : 2^0*u=u := by rw [pow_zero, one_mul]
  have hu : 0<u := by rw [e0] at adm; omega
  have actual : (2:ℕ)=0+2 ∨ (2:ℕ)=0+3 := Or.inl rfl
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) actual physical
  rw [e0] at adm below upper ⊢
  have phys : 9*u=1+8192*v := by norm_num at physical; omega
  exact row hp hw adm hv phys upper below

#print axioms triplingClockThirteenDepthZeroPhaseTwoAgreement
end CollatzConjecture.TriplingClockThirteenDepthZeroPhaseTwo
