import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback

/-! # Lifting a balanced lower contact on a one-tick row-zero source return

The primitive upper-source balance has parent-to-child slope
2^d / 3^(a−1), where the child source spends d+1 ticks and a odd steps.
After fixing the binary digits for a lower contact, the two strides are
2^i 3^(a+1) and 2^(i+d) 9. A finite check of the initial source slopes
then allows every further ternary refinement to carry cofinal genuinely
sparse original pairs with both ordinary contacts.
-/
namespace CollatzConjecture.OriginalRowZeroTemplateRealization

open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper Coupled Q Invariant)
open TriplingOneFamilySparseRequests (drops rank_at_sparse)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
local notation "T" => shortcutStep
set_option Elab.async false

structure Ray where
  b : ℕ
  c : ℕ
  delay : ℕ
  odds : ℕ
  low : ℕ

def Ray.bp (f : Ray) := 2^f.low*3^(f.odds+1)
def Ray.cp (f : Ray) := 2^(f.low+f.delay)*9
def Ray.B (f : Ray) (v : ℕ) := f.b+f.bp*v
def Ray.C (f : Ray) (v : ℕ) := f.c+f.cp*v

/-- Finite ordinary orbit, slope and ray-profile conditions at the seed. -/
structure Certified (f : Ray) : Prop where
  large : 154≤f.c
  smaller : f.c<f.b
  stride : f.cp≤f.bp
  price : f.b<196609*f.c
  price_stride : f.bp≤196609*f.cp
  b_phase : f.b%144=10
  c_phase : f.c%144=10
  b_stride : 144∣f.bp
  c_stride : 144∣f.cp
  lower_hit : T^[f.low] f.b=T^[f.low+f.delay] f.c
  lower_slope : shortcutSlope f.low f.b*3^(f.odds+1)=shortcutSlope (f.low+f.delay) f.c*9
  source_hit : T^[f.delay+1] (rowSource f.c)=T^[1] (rowSource f.b)
  source_slope : shortcutSlope (f.delay+1) (rowSource f.c)*9=shortcutSlope 1 (rowSource f.b)*3^(f.odds+1)
  child_slopes : ∀ i : Fin (f.delay+2), 2^i.val≤ shortcutSlope i.val (rowSource f.c)
  parent_slopes : ∀ i : Fin (f.low+3), 2^i.val≤ shortcutSlope i.val (rowSource f.b)

private theorem period (a m v : ℕ) : a+m*v ≡ a [MOD m] := by
  change (a+m*v)%m=a%m
  rw [Nat.add_mul_mod_self_left]

private theorem profile {a q : ℕ} (addr : a%144=10) (stride : 144∣q) (v : ℕ) : (a+q*v)%144=10 :=
  Eq.trans (show (a+q*v)%144=a%144 from (period a q v).of_dvd stride) addr

private theorem lines {f : Ray} (h : Certified f) (v : ℕ) :
    rowSource (f.B v)=rowSource f.b+2^(f.low+2)*(3^(f.odds+1)*v) ∧
    rowSource (f.C v)=rowSource f.c+2^(f.low+f.delay+2)*(9*v) := by
  have cp:=h.large
  have bp : 0<f.b := (by omega : 0<f.c).trans h.smaller
  have add (x q : ℕ) (xp : 0<x) : rowSource (x+q)=rowSource x+4*q := by
    unfold rowSource;rw [Nat.mul_add];omega
  constructor
  · change rowSource (f.b+f.bp*v)=_
    rw [add _ _ bp];unfold Ray.bp;rw [pow_add];ring
  · change rowSource (f.c+f.cp*v)=_
    rw [add _ _ (by omega)];unfold Ray.cp;rw [pow_add (2:ℕ) (f.low+f.delay) 2];ring

private theorem parallel {x y i j a b : ℕ} (eqn : T^[i] x=T^[j] y)
    (rate : shortcutSlope i x*a=shortcutSlope j y*b) (v : ℕ) :
    T^[i] (x+2^i*(a*v))=T^[j] (y+2^j*(b*v)) := by
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,eqn,←Nat.mul_assoc,←Nat.mul_assoc,rate]

theorem Certified.lower {f : Ray} (h : Certified f) (v : ℕ) :
    T^[f.low] (f.B v)=T^[f.low+f.delay] (f.C v) := by
  have core:=parallel h.lower_hit h.lower_slope v
  simpa only [Ray.B,Ray.C,Ray.bp,Ray.cp,Nat.mul_assoc] using core

private theorem source_forms {f : Ray} (h : Certified f) (v : ℕ) :
    rowSource (f.B v)=rowSource f.b+2^1*(3^(f.odds+1)*(2^(f.low+1)*v)) ∧
    rowSource (f.C v)=rowSource f.c+2^(f.delay+1)*(9*(2^(f.low+1)*v)) := by
  rw [(lines h v).1,(lines h v).2]
  rw [pow_add (2:ℕ) f.low 2,pow_add (2:ℕ) (f.low+f.delay) 2,pow_add (2:ℕ) f.low f.delay,
    pow_add (2:ℕ) f.delay 1,pow_add (2:ℕ) f.low 1]
  constructor <;> ring

theorem Certified.source {f : Ray} (h : Certified f) (v : ℕ) :
    T^[f.delay+1] (rowSource (f.C v))=T^[1] (rowSource (f.B v)) := by
  rw [(source_forms h v).1,(source_forms h v).2]
  exact parallel h.source_hit h.source_slope _

structure Step (f : Ray) (v : ℕ) : Prop where
  parent_live : drops (rowSource (f.B v)) (rowSource (f.B v)).size (rowSource (f.B v))=false
  child_live : drops (rowSource (f.C v)) (rowSource (f.C v)).size (rowSource (f.C v))=false
  parent_sparse : S (f.B v)
  child_sparse : S (f.C v)
  smaller : f.C v<f.B v
  outside_wallet : f.B v<196609*f.C v
  child_pos : 0<f.C v
  admitted : f.C v%9=1
  lower : T^[f.low] (f.B v)=T^[f.low+f.delay] (f.C v)
  upper_hit : T^[f.delay] (upper (f.C v))=upper (f.B v)

private theorem of_live {f : Ray} (h : Certified f) {v : ℕ} (live : Live (rowSource (f.B v))) : Step f v := by
  have large:=h.large.trans (Nat.le_add_right f.c (f.cp*v))
  have less:=Nat.add_lt_add_of_lt_of_le h.smaller (Nat.mul_le_mul_right v h.stride)
  have price : f.B v<196609*f.C v := by
    unfold Ray.B Ray.C;rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le h.price (Nat.mul_le_mul_right v h.price_stride)
  have bp:=profile h.b_phase h.b_stride v
  have cp:=profile h.c_phase h.c_stride v
  have pre : rowSource (f.C v) ≡ rowSource f.c [MOD 2^(f.delay+1)] := by
    rw [(source_forms h v).2];exact period ..
  have safe : ∀ i≤f.delay+1, rowSource (f.C v)≤T^[i] (rowSource (f.C v)) := fun i hi=>
    prefix_no_drop (pre.of_dvd (pow_dvd_pow 2 hi)) (h.child_slopes ⟨i,by omega⟩)
  have old:=(live_iff_drops live.1).mp live
  rw [←size_pos live.1] at old
  have small_source : rowSource (f.C v)≤rowSource (f.B v) := by
    change f.C v<f.B v at less;unfold rowSource;omega
  have size:=Nat.size_le_size small_source
  have hit:=h.source v
  have room : 1+(rowSource (f.C v)).size≤(f.delay+1)+(rowSource (f.B v)).size := by omega
  obtain ⟨young,sb,sc,_⟩:=OriginalRowZeroInheritedCallback.row_zero (B:=f.B v) (C:=f.C v) large less bp cp old hit safe room
  have positive : 0<f.C v := (by decide : 0<154).trans_le large
  have phase : f.C v%144=10 := cp
  have admitted : f.C v%9=1 := by omega
  exact ⟨old,young,sb,sc,less,price,positive,admitted,h.lower v,
    OriginalRowZeroInheritedCallback.direct_upper (Nat.le_add_left 1 f.delay) hit⟩

theorem Certified.at_source {f : Ray} (h : Certified f) {v : ℕ}
    (raw : drops (rowSource (f.B v)) ((rowSource (f.B v)).log2+1) (rowSource (f.B v))=false) :
    Step f v := by
  have big : 0<rowSource (f.B v) := by
    have lower:=h.large.trans_lt h.smaller
    change 0<4*(f.b+f.bp*v)-1;omega
  exact of_live h ((live_iff_drops big).mpr raw)

private theorem bits (d a : ℕ) : (2^d*3^a).factorization 2=d := by
  have odd:=Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=a))
  have nd : ¬2∣3^a := by omega
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd nd,Nat.add_zero]

/-- Every ternary class of this dyadic subray has arbitrarily large
genuine pairs, with the two straight ordinary contacts witnessed at the
certified clocks. -/
theorem Certified.cofinal {f : Ray} (h : Certified f) (s r L : ℕ) :
    ∃ v>L, v ≡ r [MOD 3^s] ∧ Step f v := by
  let n:=rowSource (f.B r)
  let q:=2^(f.low+2)*3^(f.odds+1+s)
  have init : n ≡ rowSource f.b [MOD 2^(f.low+2)] := by
    dsimp only [n];rw [(lines h r).1];exact period ..
  have head : ∀ i≤q.factorization 2, 2^i≤ shortcutSlope i n := by
    intro i hi
    have scope:=hi.trans_eq (bits (f.low+2) (f.odds+1+s))
    rw [slope_eq_of_modEq (init.of_dvd (pow_dvd_pow 2 scope))]
    exact h.parent_slopes ⟨i,by omega⟩
  obtain ⟨k,large,growth⟩:=exists_odd_tail_length (Nat.log2 (n+2*q)+1) L
  obtain ⟨t,lo,_,live⟩:=witness_window n q k (by dsimp [q];positivity) head growth
  let v:=r+3^s*t
  have tv : t≤v := (Nat.le_mul_of_pos_left t (by positivity : 0<(3:ℕ)^s)).trans (Nat.le_add_left ..)
  have eqn : rowSource (f.B v)=n+q*t := by
    dsimp only [v,n,q];rw [(lines h _).1,(lines h _).1,pow_add (3:ℕ) (f.odds+1) s];ring
  exact ⟨v,large.trans ((Nat.lt_two_pow_self.trans_le lo).trans_le tv),period r (3^s) t,of_live h (eqn ▸ live)⟩

theorem Step.straight {f : Ray} {v : ℕ} (h : Step f v) : Coupled (f.B v) (f.C v) :=
  .inl ⟨⟨_,_,h.lower⟩,0,_,h.upper_hit.symm⟩

theorem Step.rank {f : Ray} {v : ℕ} (h : Step f v) : V (f.C v)<V (f.B v) := by
  have cb : V (f.C v)=f.C v := rank_at_sparse h.child_sparse
  have bb : V (f.B v)=f.B v := rank_at_sparse h.parent_sparse
  rw [cb,bb];exact h.smaller

theorem Step.callback {f : Ray} {v : ℕ} (h : Step f v) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (f.B v)) : Q P (f.B v) :=
  (h.straight.agreement inv).mpr (below (f.C v) h.child_pos h.admitted h.rank)

#print axioms Certified.cofinal
#print axioms Step.callback
end CollatzConjecture.OriginalRowZeroTemplateRealization
