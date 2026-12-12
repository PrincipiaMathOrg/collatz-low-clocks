import Collatz.Community.Ledger.OriginalDonorAffineRays

/-! # Finite simultaneous paid descents in two ordinary orbit components

Each round replaces both coordinates by admitted, strictly smaller
ordinary ancestors. Both coordinates depend on the same remaining
parameter throughout. All donor and auxiliary prices in the entire
chain are recorded against one original wallet.
-/
namespace CollatzConjecture.OriginalIteratedTwoDonors

open Function
open OriginalDonorAffineRays (Address Ray donor)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalSignedWallIterationTariff (tariff)
open OriginalParentReturnWords (Meet)
open OneFamilyChainEndToEnd (V)
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private tails from Collatz.Community.Ledger.OriginalPairDoublingTransfer
local notation "T" => shortcutStep

abbrev Pair := ℕ × ℕ

structure Rule where
  lowerK : ℕ
  lowerM : ℕ
  upperK : ℕ
  upperM : ℕ

def Rule.lowerClock (r : Rule) := 3*r.lowerK+r.lowerM
def Rule.upperClock (r : Rule) := 3*r.upperK+r.upperM

def Rule.longer (r : Rule) (M : ℕ) : Prop :=
  M<r.lowerM ∧ r.lowerM+24≤r.lowerK ∧ M<r.upperM ∧ r.upperM+24≤r.upperK

/-- Both individual donor words are ordinary, and their two auxiliary
labels and donor starts are paid from this same wallet. -/
def Step (wallet : ℕ) (r : Rule) (p q : Pair) : Prop := ∃ d e : ℕ,
  Return r.lowerK r.lowerM p.1 q.1 d ∧ Return r.upperK r.upperM p.2 q.2 e ∧
  tariff*q.1<wallet ∧ tariff*d<wallet ∧ tariff*q.2<wallet ∧ tariff*e<wallet

theorem Step.routes {W : ℕ} {r : Rule} {p q : Pair} (h : Step W r p q) :
    T^[r.lowerClock] q.1=p.1 ∧ T^[r.upperClock] q.2=p.2 := by
  obtain ⟨_,_,l,u,_⟩:=h
  exact ⟨clock l,clock u⟩

theorem Step.decreases {W : ℕ} {r : Rule} {p q : Pair} (h : Step W r p q) :
    q.1<p.1 ∧ q.2<p.2 := by
  obtain ⟨_,_,l,u,_⟩:=h
  exact ⟨(Nat.le_mul_of_pos_left _ (by decide : 0<tariff)).trans_lt l.lower_price,
    (Nat.le_mul_of_pos_left _ (by decide : 0<tariff)).trans_lt u.lower_price⟩

theorem Step.rank_prices {W : ℕ} {r : Rule} {p q : Pair} (h : Step W r p q) :
    ∃ d e : ℕ, Return r.lowerK r.lowerM p.1 q.1 d ∧ Return r.upperK r.upperM p.2 q.2 e ∧
      V q.1<W ∧ V d<W ∧ V q.2<W ∧ V e<W := by
  obtain ⟨d,e,l,u,a,b,c,f⟩:=h
  exact ⟨d,e,l,u,(rank_bounds _).2.trans_lt a,(rank_bounds _).2.trans_lt b,
    (rank_bounds _).2.trans_lt c,(rank_bounds _).2.trans_lt f⟩

inductive Chain (wallet : ℕ) : List Rule → Pair → Pair → Prop where
  | nil (p : Pair) : Chain wallet [] p p
  | cons {r : Rule} {word : List Rule} {p q f : Pair} (one : Step wallet r p q)
      (rest : Chain wallet word q f) : Chain wallet (r::word) p f

def lowerClock (word : List Rule) : ℕ := (word.map Rule.lowerClock).sum
def upperClock (word : List Rule) : ℕ := (word.map Rule.upperClock).sum

theorem Chain.routes {W : ℕ} {word : List Rule} {p f : Pair} (h : Chain W word p f) :
    T^[lowerClock word] f.1=p.1 ∧ T^[upperClock word] f.2=p.2 := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons r word p q f one _ ih =>
    change T^[r.lowerClock+lowerClock word] f.1=p.1 ∧ T^[r.upperClock+upperClock word] f.2=p.2
    rw [iterate_add_apply T r.lowerClock (lowerClock word),iterate_add_apply T r.upperClock (upperClock word),ih.1,ih.2]
    exact one.routes

theorem Chain.meeting {W : ℕ} {word : List Rule} {p f : Pair} (h : Chain W word p f) :
    Meet p.1 p.2 ↔ Meet f.1 f.2 := (tails h.routes.1 h.routes.2).symm

theorem Chain.depth_bound {W : ℕ} {word : List Rule} {p f : Pair} (h : Chain W word p f) :
    word.length+f.1≤p.1 ∧ word.length+f.2≤p.2 := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    obtain ⟨l,u⟩:=one.decreases
    rw [List.length_cons];omega

def ApartPair (p : Pair) (N : ℕ) := ∀ i≤N, ∀ j≤N, T^[i] p.1≠T^[j] p.2

theorem Chain.apart {W N : ℕ} {word : List Rule} {p f : Pair} (h : Chain W word p f)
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

/-- Both ray refinements use the same parameter; the already realized
lower round is transported through the upper parameter's additional digits. -/
theorem joint (x y : Ray) (M : ℕ) :
    ∃ (a : Address) (c f : Ray) (r : Rule), r.longer M ∧
      ∀ t W, x.eval (a.eval t)≤9*W → y.eval (a.eval t)≤9*W →
      Step W r (x.eval (a.eval t),y.eval (a.eval t)) (c.eval t,f.eval t) := by
  obtain ⟨m,mb,low⟩:=donor x M
  let k:=m+24
  obtain ⟨a,c,_,_,_,_,low⟩:=low k le_rfl
  obtain ⟨n,nb,high⟩:=donor (y.restrict a) M
  let l:=n+24
  obtain ⟨b,f,_,_,_,_,high⟩:=high l le_rfl
  refine ⟨a.thenApply b,c.restrict b,f,⟨k,m,l,n⟩,⟨mb,le_rfl,nb,le_rfl⟩,?_⟩
  intro t W xl yl
  rw [Address.compose] at xl yl ⊢
  obtain ⟨d,first,lc,ld⟩:=low (b.eval t)
  obtain ⟨e,second,hc,he⟩:=high t
  rw [Ray.restrict_eval] at second hc he ⊢
  have pay {u z : ℕ} (mul : 9*tariff*u<z) (lim : z≤9*W) : tariff*u<W :=
    Nat.lt_of_mul_lt_mul_left (a:=9) (by simpa only [Nat.mul_assoc] using mul.trans_le lim)
  exact ⟨d,e,first,second,pay lc xl,pay ld xl,pay hc yl,pay he yl⟩

/-- One progression realizes the entire fixed plan at every parameter.
Its input and both final positive affine rays retain a common parameter. -/
theorem build (rounds M : ℕ) (x y : Ray) :
    ∃ (a : Address) (c f : Ray) (word : List Rule), word.length=rounds ∧
      (∀ r∈word, r.longer M) ∧ ∀ t W, x.eval (a.eval t)≤9*W → y.eval (a.eval t)≤9*W →
      Chain W word (x.eval (a.eval t),y.eval (a.eval t)) (c.eval t,f.eval t) := by
  induction rounds generalizing x y with
  | zero =>
    refine ⟨⟨0,0⟩,x,y,[],rfl,by simp,?_⟩
    intro t W _ _
    simpa only [Address.eval,pow_zero,one_mul,zero_add] using Chain.nil (wallet:=W) (x.eval t,y.eval t)
  | succ rounds ih =>
    obtain ⟨a,c,f,r,long,head⟩:=joint x y M
    obtain ⟨b,c',f',word,len,all,tail⟩:=ih c f
    refine ⟨a.thenApply b,c',f',r::word,by simp [len],?_,?_⟩
    · intro z mem
      rcases List.mem_cons.mp mem with eq|rest
      · exact eq ▸ long
      · exact all z rest
    · intro t W xl yl
      rw [Address.compose] at xl yl ⊢
      have first:=head (b.eval t) W xl yl
      obtain ⟨l,u⟩:=first.decreases
      exact .cons first (tail t W (l.le.trans xl) (u.le.trans yl))

#print axioms joint
#print axioms build
#print axioms Chain.routes
#print axioms Chain.apart
end CollatzConjecture.OriginalIteratedTwoDonors
