import Collatz.Community.Ledger.OriginalSlowDonorRay
import Collatz.Community.Ledger.OriginalIteratedTwoDonors

/-! # Simultaneous chains of moderately contracting ordinary ancestors

Each coordinate follows its own words. The terminal rays retain their
one common parameter, and the two geometric bounds at each prefix
measure the price of its actual two representatives.
-/
namespace CollatzConjecture.OriginalSlowDonorChains

open Function
open OriginalDonorAffineRays (Ray Address)
open OriginalIteratedTwoDonors (Rule Pair ApartPair lowerClock upperClock)
open OriginalSlowDonorRay (Step donor)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper)
open private tails from Collatz.Community.Ledger.OriginalPairDoublingTransfer
local notation "T" => shortcutStep

def Long (r : Rule) (M : ℕ) : Prop :=
  M<r.lowerM ∧ r.lowerM+1≤3*r.lowerK ∧ M<r.upperM ∧ r.upperM+1≤3*r.upperK

inductive Walk : List Rule → Pair → Pair → Prop where
  | nil (p : Pair) : Walk [] p p
  | cons {r : Rule} {word : List Rule} {p q f : Pair}
      (low : Step r.lowerK r.lowerM p.1 q.1) (high : Step r.upperK r.upperM p.2 q.2)
      (rest : Walk word q f) : Walk (r::word) p f

theorem Walk.routes {word : List Rule} {p f : Pair} (h : Walk word p f) :
    T^[lowerClock word] f.1=p.1 ∧ T^[upperClock word] f.2=p.2 := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons r word p q f low high _ ih =>
    change T^[r.lowerClock+lowerClock word] f.1=p.1 ∧ T^[r.upperClock+upperClock word] f.2=p.2
    rw [iterate_add_apply T r.lowerClock (lowerClock word),iterate_add_apply T r.upperClock (upperClock word),ih.1,ih.2]
    exact ⟨low.reaches,high.reaches⟩

theorem Walk.meeting {word : List Rule} {p f : Pair} (h : Walk word p f) :
    Meet p.1 p.2 ↔ Meet f.1 f.2 := (tails h.routes.1 h.routes.2).symm

theorem Walk.apart {N : ℕ} {word : List Rule} {p f : Pair} (h : Walk word p f)
    (old : ApartPair p (N+max (lowerClock word) (upperClock word))) : ApartPair f N := by
  obtain ⟨l,r⟩:=h.routes
  intro i ii j jj hit
  apply old (i+upperClock word) (Nat.add_le_add ii (le_max_right ..))
    (j+lowerClock word) (Nat.add_le_add jj (le_max_left ..))
  rw [←l,←r,←iterate_add_apply,←iterate_add_apply]
  have joint:=congrArg (T^[lowerClock word+upperClock word]) hit
  simp only [←iterate_add_apply] at joint
  simpa only [show i+upperClock word+lowerClock word=lowerClock word+upperClock word+i by omega,
    show j+lowerClock word+upperClock word=lowerClock word+upperClock word+j by omega] using joint

private theorem extend_rates {n p q f : ℕ}
    (l : 2*q<p) (u : p<7*q) (tailL : 2^n*f≤q) (tailU : q≤7^n*f) :
    2^(n+1)*f≤p ∧ p≤7^(n+1)*f := by
  constructor
  · calc _=2*(2^n*f) := by rw [pow_succ];ring
         _≤2*q := Nat.mul_le_mul_left _ tailL
         _≤p := l.le
  · calc p≤7*q := u.le
         _≤7*(7^n*f) := Nat.mul_le_mul_left _ tailU
         _=_ := by rw [pow_succ];ring

theorem Walk.rates {word : List Rule} {p f : Pair} (h : Walk word p f) :
    (2^word.length*f.1≤p.1 ∧ p.1≤7^word.length*f.1) ∧
    (2^word.length*f.2≤p.2 ∧ p.2≤7^word.length*f.2) := by
  induction h with
  | nil => simp
  | cons low high _ ih => exact ⟨extend_rates low.lower low.upper ih.1.1 ih.1.2,
      extend_rates high.lower high.upper ih.2.1 ih.2.2⟩

theorem Walk.split {a b : List Rule} {p f : Pair} (h : Walk (a++b) p f) :
    ∃ q, Walk a p q ∧ Walk b q f := by
  induction a generalizing p with
  | nil => exact ⟨p,.nil p,h⟩
  | cons r a ih =>
    cases h with
    | cons low high rest =>
      obtain ⟨q,pre,post⟩:=ih rest
      exact ⟨q,.cons low high pre,post⟩

/-- The early and late inequalities concern the selected representative
at the indicated level of this chain. -/
def Band (B n : ℕ) (q : Pair) : Prop :=
  (n≤6 → B<196609*q.1) ∧ (n≤7 → B<196609*q.2) ∧
  (18≤n → 196609*q.1≤B) ∧ (21≤n → 196609*q.2≤B)

theorem Walk.band {B : ℕ} {word : List Rule} {f : Pair}
    (pos : 0<B) (h : Walk word (B,upper B) f) : Band B word.length f := by
  obtain ⟨⟨ll,lu⟩,⟨ul,uu⟩⟩:=h.rates
  change 2^word.length*f.1≤B at ll
  change B≤7^word.length*f.1 at lu
  change 2^word.length*f.2≤9*B-1 at ul
  change 9*B-1≤7^word.length*f.2 at uu
  have fl : 0<f.1 := by by_contra! ne;rw [show f.1=0 by omega,Nat.mul_zero] at lu;omega
  have fu : 0<f.2 := by by_contra! ne;rw [show f.2=0 by omega,Nat.mul_zero] at uu;omega
  refine ⟨?_,?_,?_,?_⟩
  · intro early
    have scale : 7^word.length≤117649 := (Nat.pow_le_pow_right (by decide : 0<(7:ℕ)) early).trans (by decide)
    exact (lu.trans (Nat.mul_le_mul_right _ scale)).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) fl)
  · intro early
    have scale : 7^word.length≤823543 := (Nat.pow_le_pow_right (by decide : 0<(7:ℕ)) early).trans (by decide)
    have lim:=uu.trans (Nat.mul_le_mul_right _ scale)
    omega
  · intro late
    have scale : 196609≤2^word.length := (by decide : 196609≤(2:ℕ)^18).trans
      (Nat.pow_le_pow_right (by decide) late)
    exact (Nat.mul_le_mul_right _ scale).trans ll
  · intro late
    have scale : 1769481≤2^word.length := (by decide : 1769481≤(2:ℕ)^21).trans
      (Nat.pow_le_pow_right (by decide) late)
    have lim:=(Nat.mul_le_mul_right _ scale).trans ul
    omega

theorem Walk.stages {B : ℕ} {word : List Rule} {f : Pair}
    (pos : 0<B) (h : Walk word (B,upper B) f) (n : ℕ) (hn : n≤word.length) :
    ∃ q, Walk (word.take n) (B,upper B) q ∧ Walk (word.drop n) q f ∧ Band B n q := by
  have partition : Walk (word.take n++word.drop n) (B,upper B) f := by simpa only [List.take_append_drop]
  obtain ⟨q,pre,post⟩:=partition.split
  exact ⟨q,pre,post,by simpa only [List.length_take,Nat.min_eq_left hn] using pre.band pos⟩

theorem joint (x y : Ray) (M : ℕ) :
    ∃ (a : Address) (c f : Ray) (r : Rule), Long r M ∧ ∀ t,
      Step r.lowerK r.lowerM (x.eval (a.eval t)) (c.eval t) ∧
      Step r.upperK r.upperM (y.eval (a.eval t)) (f.eval t) := by
  obtain ⟨k,m,a,c,l,lh,_,_,low⟩:=donor x M
  obtain ⟨u,n,b,f,r,rh,_,_,high⟩:=donor (y.restrict a) M
  refine ⟨a.thenApply b,c.restrict b,f,⟨k,m,u,n⟩,⟨l,lh,r,rh⟩,?_⟩
  intro t
  simpa only [Address.compose,Ray.restrict_eval] using And.intro (low (b.eval t)) (high t)

/-- A common remaining ternary parameter realizes every scalar step
on both rays, with both individual block lengths arbitrarily long. -/
theorem build (rounds M : ℕ) (x y : Ray) :
    ∃ (a : Address) (c f : Ray) (word : List Rule), word.length=rounds ∧
      (∀ r∈word, Long r M) ∧ ∀ t,
      Walk word (x.eval (a.eval t),y.eval (a.eval t)) (c.eval t,f.eval t) := by
  induction rounds generalizing x y with
  | zero =>
    refine ⟨⟨0,0⟩,x,y,[],rfl,by simp,?_⟩
    intro t
    simpa only [Address.eval,pow_zero,one_mul,zero_add] using Walk.nil (x.eval t,y.eval t)
  | succ rounds ih =>
    obtain ⟨a,c,f,r,long,head⟩:=joint x y M
    obtain ⟨b,c',f',word,len,all,rest⟩:=ih c f
    refine ⟨a.thenApply b,c',f',r::word,by simp [len],?_,?_⟩
    · intro z mem
      rcases List.mem_cons.mp mem with eq|rest
      · exact eq ▸ long
      · exact all z rest
    · intro t
      rw [Address.compose]
      exact .cons (head (b.eval t)).1 (head (b.eval t)).2 (rest t)

#print axioms Walk.rates
#print axioms Walk.stages
#print axioms build
end CollatzConjecture.OriginalSlowDonorChains
