import Collatz.Community.Ledger.OriginalSlowDonorChains
import Collatz.Community.Ledger.OriginalSignedWallFixedGradeDelay
import Collatz.Community.Ledger.OriginalTwoDonorInterval

/-! # Iterating bounded contractions to pay the original sparse interval

On cofinal actual sparse parents, both ordinary components acquire the
specified ancestors at every level of a common finite plan. Their scale
bounds imply that the first six pairs miss the paper's interval, while
the twenty-first pair and all later pairs fund both original labels.
-/
namespace CollatzConjecture.OriginalSlowDonorSparse

open Function
open OriginalDonorAffineRays (Address Ray)
open OriginalIteratedTwoDonors (Rule ApartPair lowerClock upperClock)
open OriginalSlowDonorChains (Walk Band Long)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalTwoDonorInterval (Affordable)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

/-- A compatible ternary restriction on the actual original parent
retains cofinal joint sparse membership and arbitrary independent delay. -/
theorem sparse_class {d s b : ℕ} (deep : 244≤d) (precision : 32 ≤ s)
    (allow : 2^26*(b+6) ≡ 2264237915113009 [MOD 3^32]) (N L : ℕ) :
    ∃ w>L, Odd w ∧ ∃ B C, L<B ∧ B ≡ b [MOD 3^s] ∧ B+6=2^d*w ∧
      OriginalSignedWallJointRank.Step B C ∧ Apart B N := by
  obtain ⟨a,_,pick⟩:=linear_class (p:=3^s) (a:=2^d) (b:=0) (t:=b+6)
    (by positivity) (((by decide : Nat.Coprime 3 2).pow_right d).pow_left s)
  have sol : 2^d*a ≡ b+6 [MOD 3^s] := by
    simpa only [Nat.zero_add] using (pick a).mpr (Nat.ModEq.refl a)
  have incidence:=((sol.of_dvd (pow_dvd_pow 3 precision)).mul_left (2^26)).trans allow
  obtain ⟨w,wp,odd,near,B,C,big,mass,_,step,late⟩:=
    OriginalSignedWallFixedGradeDelay.cofinal (s:=s) deep incidence N L
  have address:=(near.mul_left (2^d)).trans sol
  rw [←mass] at address
  exact ⟨w,wp,odd,B,C,big,Nat.ModEq.add_right_cancel' 6 address,mass,step,late⟩

/-- One original parent, its genuine ranked child, the selected walks
in its two literal ordinary components, and an independent clock square. -/
structure Certificate (d N w B C₀ A C : ℕ) (word : List Rule) : Prop where
  odd : Odd w
  mass : B+6=2^d*w
  original_step : OriginalSignedWallJointRank.Step B C₀
  delay : Apart B (N+max (lowerClock word) (upperClock word))
  walk : Walk word (B,upper B) (A,C)

theorem Certificate.stages {d N w B C₀ A C : ℕ} {word : List Rule}
    (cert : Certificate d N w B C₀ A C word) (n : ℕ) (hn : n≤word.length) :
    ∃ q, Walk (word.take n) (B,upper B) q ∧ Walk (word.drop n) q (A,C) ∧ Band B n q :=
  cert.walk.stages ((Nat.zero_le C₀).trans_lt cert.original_step.same_pair.smaller) n hn

theorem Certificate.final_delay {d N w B C₀ A C : ℕ} {word : List Rule}
    (cert : Certificate d N w B C₀ A C word) : ApartPair (A,C) N :=
  cert.walk.apart cert.delay

theorem Certificate.payment {d N w B C₀ A C : ℕ} {word : List Rule}
    (cert : Certificate d N w B C₀ A C word) (room : 21≤word.length) :
    Affordable B B ∧ Affordable B (upper B) := by
  have pos : 0<B := (Nat.zero_le C₀).trans_lt cert.original_step.same_pair.smaller
  obtain ⟨_,_,low,high⟩:=cert.walk.band pos
  obtain ⟨⟨_,lb⟩,⟨_,ub⟩⟩:=cert.walk.rates
  change B≤7^word.length*A at lb
  change 9*B-1≤7^word.length*C at ub
  have ap : 0<A := by by_contra! bad;rw [show A=0 by omega,Nat.mul_zero] at lb;omega
  have cp : 0<C := by by_contra! bad;rw [show C=0 by omega,Nat.mul_zero] at ub;omega
  exact ⟨⟨A,ap,low (by omega),⟨lowerClock word,0,cert.walk.routes.1⟩⟩,
    ⟨C,cp,high room,⟨upperClock word,0,cert.walk.routes.2⟩⟩⟩

/-- The two final scalar prices discharge the original callback. -/
theorem Certificate.callback {d N w B C₀ A C : ℕ} {word : List Rule}
    (cert : Certificate d N w B C₀ A C word) (room : 21≤word.length)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P 1) ∧ (P (upper B) ↔ P 1) ∧ Q P B := by
  obtain ⟨l,r⟩:=cert.payment room
  have a:=l.label cert.original_step.parent_sparse inv below
  have b:=r.label cert.original_step.parent_sparse inv below
  exact ⟨a,b,a.trans b.symm⟩

theorem Certificate.ordinary {d N w B C₀ A C : ℕ} {word : List Rule}
    (cert : Certificate d N w B C₀ A C word) (room : 21≤word.length)
    (earlier : ∀ a, 0<a → a%9=1 → V a<V B → Meet a (upper a)) :
    Meet 1 B ∧ Meet 1 (upper B) ∧ Meet B (upper B) :=
  OriginalTwoDonorInterval.ordinary cert.original_step.parent_sparse
    (cert.payment room).1 (cert.payment room).2 earlier

/-- At every fixed physical binary grade, one plan of any given finite
length works on arbitrarily large actual sparse parents. Its original
pair and its final representatives both retain any specified ordinary
meeting delay. -/
theorem cofinal (d rounds M N : ℕ) (deep : 244≤d) :
    ∃ word : List Rule, word.length=rounds ∧ (∀ r∈word, Long r M) ∧ ∀ L,
      ∃ w>L, ∃ B>L, ∃ C₀ A C, L<A ∧ L<C ∧ Certificate d N w B C₀ A C word := by
  let b:ℕ:=1427203250446582
  let x : Ray:=⟨b,32,1,by decide,by decide,by decide,by decide,by decide⟩
  let y : Ray:=⟨upper b,34,1,by decide,by decide,by decide,by decide,by decide⟩
  have upper_form (t : ℕ) : y.eval t=upper (x.eval t) := by
    dsimp only [x,y,Ray.eval,upper,Nat.mul_one]
    simp only [Nat.mul_one]
    rw [show 3^34=(3^32:ℕ)*9 by decide, Nat.mul_add,show 3^32*9*t=9*(3^32*t) by ring]
    dsimp only [b];omega
  obtain ⟨a,c,f,word,len,long,all⟩:=OriginalSlowDonorChains.build rounds M x y
  refine ⟨word,len,long,?_⟩
  intro L
  let center:=x.eval a.start
  let precision:=32+a.digits
  have near : center ≡ b [MOD 3^32] := by
    dsimp only [center,x,Ray.eval]
    rw [Nat.mul_one]
    exact Nat.add_mul_mod_self_left ..
  have allow:=(near.add_right 6).mul_left (2^26)
  have compatible : 2^26*(b+6) ≡ 2264237915113009 [MOD 3^32] := by decide +kernel
  let cutoff:=center+3^precision*L
  have old : L≤cutoff := (Nat.le_mul_of_pos_left L (by positivity : 0<3^precision)).trans (Nat.le_add_left ..)
  obtain ⟨w,big,odd,B,C₀,far,addr,mass,step,late⟩:=sparse_class (s:=precision) deep
    (Nat.le_add_right ..) (allow.trans compatible) (N+max (lowerClock word) (upperClock word)) cutoff
  obtain ⟨z,rep⟩:=(Nat.modEq_iff_exists_eq_add ((Nat.le_add_right center _).trans far.le)).mp addr.symm
  have zl : L<z := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left (far.trans_eq rep))
  have lo : x.eval (a.eval z)=B := by
    rw [rep]
    dsimp only [center,precision,x,Ray.eval,Address.eval,Nat.mul_one]
    rw [pow_add];ring
  have up:=(upper_form (a.eval z)).trans (congrArg upper lo)
  have walk:=all z
  rw [lo,up] at walk
  exact ⟨w,old.trans_lt big,B,old.trans_lt far,C₀,c.eval z,f.eval z,zl.trans (c.large z),
    zl.trans (f.large z),odd,mass,step,late,walk⟩

#print axioms sparse_class
#print axioms Certificate.callback
#print axioms Certificate.ordinary
#print axioms cofinal
end CollatzConjecture.OriginalSlowDonorSparse
