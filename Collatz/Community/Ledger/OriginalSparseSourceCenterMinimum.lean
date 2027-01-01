import Collatz.Community.Ledger.OriginalSparseSourcePair

/-!
# A minimum for fixed signed-center comparisons on the complete source progression

The physical distance-two pair is three below and one below a common
multiple X of a high power of two. At the signed center X=0 both arms run
into the negative fixed point. This file checks the resulting arithmetic
constraints on a proposed affine child with the same two signed tails.
All ternary cofactors on the original progression are retained.
-/
namespace CollatzConjecture.OriginalSparseSourceCenterMinimum

/-- With odd denominator d, p/d denotes the magnitude of a negative
signed starting value. E counts even steps before its first visit to 1
(the signed fixed point is -1). -/
inductive Ends (d : ℕ) : ℕ → ℕ → Prop
  | done : Ends d d 0
  | even {p e} (ne : p≠d) (parity : p%2=0) (later : Ends d (p/2) e) : Ends d p (e+1)
  | odd {p e} (ne : p≠d) (parity : p%2=1) (later : Ends d ((3*p-d)/2) e) : Ends d p e

private theorem bounds {d p e : ℕ} (h : Ends d p e) : d≤p ∧ p≤d*2^e := by
  induction h with
  | done => simp
  | @even p e _ par _ ih => rw [pow_succ,←Nat.mul_assoc];omega
  | @odd p e _ par _ ih =>
    have dp : d≤p := by by_contra! lt;have := ih.1;omega
    have inc : p≤(3*p-d)/2 := by omega
    exact ⟨dp,inc.trans ih.2⟩

/-- A finite rejection can disprove a signed route of any length.
Exhausting the diagnostic fuel leaves the candidate undecided. -/
private def possible : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, d, p, e => decide (d≤p ∧ p≤d*2^e)
  | k+1, d, p, e =>
    if p<d ∨ d*2^e<p then false
    else if p=d then decide (e=0)
    else if p%2=0 then decide (0<e) && possible k d (p/2) (e-1)
    else possible k d ((3*p-d)/2) e

private theorem permitted {d p e : ℕ} (h : Ends d p e) (k : ℕ) : possible k d p e=true := by
  induction k generalizing p e with
  | zero => exact decide_eq_true (bounds h)
  | succ k ih =>
    have within : ¬(p<d ∨ d*2^e<p) := by have b:=bounds h;omega
    simp only [possible,ite_eq_right within]
    cases h with
    | done => simp
    | even ne par later => simp [ne,par,ih later]
    | odd ne par later => simp [ne,par,ih later]

private def power (s e : ℕ) (rev : Bool) := e+s+(if rev then 2 else 0)
private def other (e : ℕ) (rev : Bool) := e+(if rev then 4 else 0)
private def base (s j : ℕ) := (2^j*165564077216+8*3^s)%(9*3^s)

private def check (s e : ℕ) (rev : Bool) : Bool :=
  let j:=power s e rev
  let d:=3^s
  if 729*2^j>1024*d then true else
    (List.range (2^e/9+1)).all (fun k =>
      let p:=base s j+9*d*k
      !(possible 48 d p e && possible 48 d (9*p+d) (other e rev)) ||
        decide (s=6 ∧ e=2 ∧ rev=true ∧ p=953))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ s : Fin 22, ∀ e : Fin 13, ∀ rev : Bool, check s.val e.val rev=true := by
  decide +kernel

/-- The two relative signed slopes differ by two powers of three. Each
even step removes one factor of two with no compensating factor of three;
each odd step removes a two and adds a three. Accordingly an arm order
selects either equal even counts or four more on the upper arm.

For the full ternary progression the existing source has the least slope
among candidates satisfying these signed-route and address constraints.
Equality forces the same orientation and the same rational center. -/
private theorem unique {s e p : ℕ} {rev : Bool} (precision : s≤21)
    (first : Ends (3^s) p e) (second : Ends (3^s) (9*p+3^s) (other e rev))
    (slower : 729*2^(power s e rev)≤1024*3^s)
    (address : p%(9*3^s)=base s (power s e rev)) :
    s=6 ∧ e=2 ∧ rev=true ∧ p=953 := by
  have ecap : e<13 := by
    by_contra! he
    have comparison : ∀ s : Fin 22, 1024*3^s.val<729*2^(13+s.val) := by decide +kernel
    have small : 1024*3^s<729*2^(13+s) := comparison ⟨s,by omega⟩
    have mon : 13+s≤power s e rev := by unfold power;omega
    have := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) mon)
    omega
  let k:=p/(9*3^s)
  have form : p = base s (power s e rev)+9*3^s*k := by
    have expr := Nat.mod_add_div p (9*3^s)
    rw [address] at expr
    exact expr.symm
  have kcap : k≤2^e/9 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<9)).mpr
    have cap : (3^s)*(k*9)≤(3^s)*(2^e) := calc
      _ = 9*3^s*k := by ring
      _ ≤ p := by omega
      _ ≤ _ := (bounds first).2
    exact Nat.le_of_mul_le_mul_left cap (by positivity)
  have all := checked ⟨s,by omega⟩ ⟨e,ecap⟩ rev
  change check s e rev=true at all
  simp only [check,show ¬729*2^(power s e rev)>1024*3^s from Nat.not_lt.mpr slower,ite_false] at all
  have one := List.all_eq_true.mp all k (List.mem_range.mpr (by omega))
  rw [←form] at one
  simpa only [permitted first,permitted second,Bool.true_and,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using one

/-- The proposed affine parent takes positive integer addresses congruent
to one modulo nine throughout a dyadic subprogression of the original row.
The integer X/4 here equals (physical u + 3)/4. -/
def Address (s j p r H : ℕ) : Prop :=
  ∀ t : ℕ, ∃ c : ℕ, c%9=1 ∧
    3^s*c+p=2^j*(165564077216+188286357654*(r+2^H*t))

private theorem environment {s j p r H : ℕ} (legal : Address s j p r H) :
    s≤21 ∧ p%(9*3^s)=base s j := by
  let d:=3^s
  let K:=9*d
  let f:=fun u : ℕ => 2^j*(165564077216+188286357654*u)
  have equivalent (t : ℕ) : f (r+2^H*t) ≡ d+p [MOD K] := by
    obtain ⟨c,phase,value⟩ := legal t
    have cf : c=1+9*(c/9) := by omega
    change 2^j*(165564077216+188286357654*(r+2^H*t)) ≡ d+p [MOD K]
    rw [←value,cf]
    change d*(1+9*(c/9))+p ≡ d+p [MOD K]
    rw [show d*(1+9*(c/9))+p=d+p+K*(c/9) by dsimp only [K];ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  have zero : f r ≡ d+p [MOD K] := by simpa using equivalent 0
  have step : f (r+2^H) ≡ f r [MOD K] := by simpa using (equivalent 1).trans zero.symm
  have form : f (r+2^H)=f r+2^j*188286357654*2^H := by dsimp only [f];ring
  rw [form] at step
  have diff : 2^j*188286357654*2^H ≡ 0 [MOD K] :=
    Nat.ModEq.add_left_cancel' (f r) (by simpa using step)
  have div := Nat.modEq_zero_iff_dvd.mp diff
  have modulus : K=3^(s+2) := by dsimp only [K,d];rw [pow_add];ring
  have increment : 2^j*188286357654*2^H = 2^(j+H+1)*3^23 := by rw [pow_succ,pow_add];ring
  rw [modulus,increment] at div
  have plain : 3^(s+2)∣3^23 := ((by decide : Nat.Coprime 3 2).pow (s+2) (j+H+1)).dvd_of_dvd_mul_left div
  have le : (3:ℕ)^(s+2)≤3^23 := Nat.le_of_dvd (by positivity) plain
  have limit := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp le
  have off : K ∣ 2^j*188286357654*r := by
    have dk : K∣3^23 := modulus ▸ plain
    apply dk.trans
    refine ⟨2^j*2*r,?_⟩
    ring
  have away : f r ≡ 2^j*165564077216 [MOD K] := by
    have f0 : f r=2^j*165564077216+2^j*188286357654*r := by dsimp only [f];ring
    rw [f0]
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr off).add_left (2^j*165564077216)
  have e := (zero.symm.trans away).add_right (8*d)
  change (d+p+8*d)%K=(2^j*165564077216+8*d)%K at e
  rw [show d+p+8*d=p+K by dsimp only [K];ring,Nat.add_mod_right] at e
  exact ⟨by omega,e⟩

private def weight (n : ℕ) := n.factorization 2+n.factorization 3

private theorem weight_mul {a b : ℕ} (pa : a≠0) (pb : b≠0) :
    weight (a*b)=weight a+weight b := by
  simp only [weight,Nat.factorization_mul pa pb,Finsupp.add_apply]
  omega

private theorem wt (i : ℕ) : weight (2^i)=i := by
  have unit : ¬3∣(2:ℕ)^i := fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  simp only [weight,Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd unit,Nat.add_zero]

private theorem wh (i : ℕ) : weight (3^i)=i := by
  have unit : ¬2∣(3:ℕ)^i := fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)
  simp only [weight,Nat.factorization_pow_self Nat.prime_three,Nat.factorization_eq_zero_of_not_dvd unit,Nat.zero_add]

/-- Exact matching of the two affine slopes after all four signed prefixes
have reached -1. Here l,k are child clocks and i,h are additional clocks
on the original distance-two arms after their three-step signed entrance.
The two orientations interchange the factors 3 and 27 at that entrance. -/
def Slopes (s j e f l k i h : ℕ) (rev : Bool) : Prop :=
  e≤l ∧ f≤k ∧
    2^j*3^(l-e)*2^3*2^i = 2^2*3^s*2^l*3^((if rev then 3 else 1)+i) ∧
    3^2*2^j*3^(k-f)*2^3*2^h = 2^2*3^s*2^k*3^((if rev then 1 else 3)+h)

private theorem slope_counts {s j e f l k i h : ℕ} {rev : Bool} (sl : Slopes s j e f l k i h rev) :
    j=power s e rev ∧ f=other e rev := by
  obtain ⟨el,fk,left,right⟩ := sl
  have a := congrArg weight left
  have b := congrArg weight right
  simp (disch := positivity) only [weight_mul,wt,wh] at a b
  cases rev <;> simp only [power,other,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

/-- A single fixed pair of affine signed-prefix comparisons across a whole
dyadic subprogression cannot improve on the row's existing smaller source.
The assertion includes both arm orders and arbitrarily long prefixes after
the signed centers have entered the fixed point. -/
theorem minimum {s j e f p r H l k i h : ℕ} {rev : Bool}
    (legal : Address s j p r H) (left : Ends (3^s) p e) (right : Ends (3^s) (9*p+3^s) f)
    (sl : Slopes s j e f l k i h rev) (size : 729*2^j≤1024*3^s) :
    s=6 ∧ j=10 ∧ p=953 ∧ rev=true ∧
    ∀ u c : ℕ, 3^s*c+p=2^j*(165564077216+188286357654*u) →
      c=OriginalPairSparseInheritance.Z u := by
  obtain ⟨rfl,rfl⟩ := slope_counts sl
  obtain ⟨cap,addr⟩ := environment legal
  obtain ⟨rfl,rfl,rfl,rfl⟩ := unique cap left right size addr
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro u c v
  change 729*c+953=1024*(165564077216+188286357654*u) at v
  rw [(OriginalPairSparseInheritance.coordinates u).2.2.2]
  omega

/-- The actual smaller row-262 source realizes the sharp bound on every
dyadic slice. Its signed clocks are 11 on both arms after padding. -/
theorem attained (r H : ℕ) : Address 6 10 953 r H ∧ Ends 729 953 2 ∧
    Ends 729 (9*953+729) 6 ∧ Slopes 6 10 2 6 11 11 0 0 true := by
  refine ⟨?_,?_,?_,by unfold Slopes;decide +kernel⟩
  · intro t
    refine ⟨OriginalPairSparseInheritance.Z (r+2^H*t),?_⟩
    rw [(OriginalPairSparseInheritance.coordinates _).2.2.2]
    constructor <;> omega
  · repeat first | exact Ends.done | apply Ends.even (by decide +kernel) (by decide +kernel) | apply Ends.odd (by decide +kernel) (by decide +kernel)
  · repeat first | exact Ends.done | apply Ends.even (by decide +kernel) (by decide +kernel) | apply Ends.odd (by decide +kernel) (by decide +kernel)

#print axioms minimum
#print axioms attained
end CollatzConjecture.OriginalSparseSourceCenterMinimum
