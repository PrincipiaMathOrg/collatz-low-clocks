import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback

/-! # A twelve-step row-zero return on every ternary subprogression

Fable's second and fifth examples are consecutive parameters on this
ray. Its source word has eight odd steps in twelve at the child, and
one odd step at the parent. Full-horizon occupancy of the parent's
six forced binary digits then gives the child's genuine source survival.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveReturn

open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open OriginalSinglePairReduction (upper)
open TriplingOneFamilySparseRequests (drops)
open TriplingMersenneSupport (S)
local notation "T" => shortcutStep
set_option Elab.async false

def B (u : ℕ) := 1071658+944784*u
def C (u : ℕ) := 1003546+884736*u

theorem sources (u : ℕ) :
    rowSource (B u)=4286631+3779136*u ∧ rowSource (C u)=4014183+3538944*u := by
  unfold rowSource B C;omega

/-- The exact affine balance and the strict numerical price of the child. -/
theorem bounds (u : ℕ) :
    2187*C u+482=2048*B u ∧ C u<B u ∧ B u<196609*C u ∧
    154≤C u ∧ B u%144=10 ∧ C u%144=10 := by unfold B C;omega

theorem source_return (u : ℕ) : T^[12] (rowSource (C u))=T^[1] (rowSource (B u)) := by
  obtain ⟨nb,pc⟩:=sources u
  have p : rowSource (C u)=4014183+2^12*(864*u) := pc.trans (by ring)
  have n : rowSource (B u)=4286631+2^1*(1889568*u) := nb.trans (by ring)
  rw [p,n,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[12] 4014183=T^[1] 4286631 by decide +kernel,
    show shortcutSlope 12 4014183=6561 by decide +kernel,show shortcutSlope 1 4286631=3 by decide]
  ring

private theorem good_prefix (u : ℕ) : ∀ i≤12, rowSource (C u)≤T^[i] (rowSource (C u)) := by
  have ph : rowSource (C u) ≡ 103 [MOD 2^12] := by
    rw [(sources u).2]
    change (4014183+3538944*u)%4096=103
    omega
  have finite : ∀ j : Fin 13, 2^j.val≤ shortcutSlope j.val 103 := by decide +kernel
  exact fun i hi=>prefix_no_drop (ph.of_dvd (pow_dvd_pow 2 hi)) (finite ⟨i,by omega⟩)

/-- The full data on a surviving original source, with the same literal
upper return at all parameters. -/
structure Step (u : ℕ) : Prop where
  parent_live : drops (rowSource (B u)) (rowSource (B u)).size (rowSource (B u))=false
  child_live : drops (rowSource (C u)) (rowSource (C u)).size (rowSource (C u))=false
  parent_sparse : S (B u)
  child_sparse : S (C u)
  smaller : C u<B u
  outside_wallet : B u<196609*C u
  upper_return : T^[11] (upper (C u))=upper (B u)

theorem of_live {u : ℕ} (live : Live (rowSource (B u))) : Step u := by
  obtain ⟨_,less,fee,low,bp,cp⟩:=bounds u
  have old:=(live_iff_drops live.1).mp live
  rw [←size_pos live.1] at old
  have ns := sources u
  have cmp : rowSource (C u)≤rowSource (B u) := by rw [ns.1,ns.2];omega
  have shorter:=Nat.size_le_size cmp
  obtain ⟨yes,sb,sc,_⟩:=OriginalRowZeroInheritedCallback.row_zero low less bp cp old (source_return u)
    (good_prefix u) (by omega)
  exact ⟨old,yes,sb,sc,less,fee,OriginalRowZeroInheritedCallback.direct_upper (by decide) (source_return u)⟩

private theorem bits (b s : ℕ) : (2^(6+b)*3^(10+s)).factorization 2=6+b := by
  have o:=Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=10+s))
  have notDiv : ¬2∣3^(10+s) := by omega
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd notDiv,Nat.add_zero]

private theorem period (x m t : ℕ) : x+m*t ≡ x [MOD m] := by
  change (x+m*t)%m=x%m
  rw [Nat.add_mul_mod_self_left]

/-- A fixed binary neighborhood of the parameter supports every additional
ternary refinement when all its forced source slopes are noncontracting. -/
theorem cofinal_binary (b a s r L : ℕ)
    (preOK : ∀ i≤6+b, 2^i≤ shortcutSlope i (rowSource (B a))) :
    ∃ v>L, (a+2^b*v) ≡ r [MOD 3^s] ∧ Step (a+2^b*v) := by
  have cp : (3^s).Coprime (2^b) := ((by decide : Nat.Coprime 3 2).pow_left s).pow_right b
  obtain ⟨c,_,choose⟩:=linear_class (p:=3^s) (a:=2^b) (b:=a) (t:=r) (by positivity) cp
  let z:=a+2^b*c
  let n:=rowSource (B z)
  let q:=2^(6+b)*3^(10+s)
  have init : n ≡ rowSource (B a) [MOD 2^(6+b)] := by
    have eqn : n=rowSource (B a)+2^(6+b)*(3^10*c) := by
      dsimp only [n,z];rw [(sources _).1,(sources _).1,pow_add (2:ℕ) 6 _];ring
    rw [eqn];exact period .. 
  have head : ∀ i≤q.factorization 2, 2^i≤ shortcutSlope i n := by
    intro i hi
    have ix : i≤6+b := hi.trans_eq (bits b s)
    rw [slope_eq_of_modEq (init.of_dvd (pow_dvd_pow 2 ix))]
    exact preOK i ix
  obtain ⟨k,large,growth⟩:=exists_odd_tail_length (Nat.log2 (n+2*q)+1) L
  obtain ⟨t,lo,_,live⟩:=witness_window n q k (by dsimp only [q];positivity) head growth
  let v:=c+3^s*t
  have tv : t≤v := (Nat.le_mul_of_pos_left t (by positivity : 0<(3:ℕ)^s)).trans (Nat.le_add_left _ _)
  have eqn : rowSource (B (a+2^b*v))=n+q*t := by
    dsimp only [v,n,q,z];rw [(sources _).1,(sources _).1,pow_add (2:ℕ) 6 _,pow_add (3:ℕ) 10 _];ring
  have vl : L<v := large.trans ((Nat.lt_two_pow_self.trans_le lo).trans_le tv)
  exact ⟨v,vl,(choose v).mpr (period c (3^s) t),of_live (eqn ▸ live)⟩

/-- Every prescribed ternary class of the parameter has arbitrarily
large pairs with both original row-zero memberships and the upper
return, although the positive child itself exceeds the wallet. -/
theorem cofinal (s r L : ℕ) : ∃ u>L, u ≡ r [MOD 3^s] ∧ Step u := by
  have init : rowSource (B 0) ≡ 39 [MOD 2^6] := by decide +kernel
  have tab : ∀ j : Fin 7, 2^j.val≤ shortcutSlope j.val 39 := by decide +kernel
  have head : ∀ i≤6+0, 2^i≤ shortcutSlope i (rowSource (B 0)) := by
    intro i hi
    rw [slope_eq_of_modEq (init.of_dvd (pow_dvd_pow 2 hi))]
    exact tab ⟨i,by omega⟩
  simpa using cofinal_binary 0 0 s r L head

#print axioms source_return
#print axioms cofinal_binary
#print axioms cofinal
end CollatzConjecture.OriginalRowZeroTwelveReturn
