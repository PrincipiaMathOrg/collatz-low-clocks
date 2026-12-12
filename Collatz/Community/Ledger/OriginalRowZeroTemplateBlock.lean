import Collatz.Community.Ledger.OriginalRowZeroTemplateRealization
import Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock

/-! # The complete wide block on any certified row-zero return

The prescribed parent center must agree in the ternary digits fixed by
the primitive ray. All later digits are free. The binary prefix may have
any fixed length. Its length is subtracted from the odd lift so that the
physical parent stride is exactly the published wide stride.
-/
namespace CollatzConjecture.OriginalRowZeroTemplateBlock

open Function Filter FullHorizonOccupancy
open OriginalRowZeroTemplateRealization (Ray Certified Step)
open OriginalRowZeroInheritedCallback (rowSource)
open WidePaidProgression (stride)
open WidePaidEnumeration (count)
open private lines of_live from Collatz.Community.Ledger.OriginalRowZeroTemplateRealization
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private population_cap gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
local notation "T" => shortcutStep
set_option Elab.async false

def Physical (f : Ray) (a m : ℕ) : Prop := ∃ A, 2^(1000*m)≤A ∧ A ≡ a [MOD 3^(10*m-1)] ∧
  ∀ t<count m, let P:=A+stride m*t
    P.log2+1≤1251*m ∧ ∃ v, P=f.B v ∧ Step f v

private theorem block_bound {m N q H l t : ℕ} (hm : 10≤ m) (start : N<2*q)
    (period : q*2^H=4*stride m) (head : l<2*2^H) (inside : t<count m) :
    N+q*(l+2^H*t)<2^(1251*m) := by
  let D:=WidePaidProgression.modulus m
  have fit:=population_cap (by omega : 4≤ m) inside
  have align : 243*(4*stride m)=2^(1000*m+7)*D := by
    dsimp only [D,stride,WidePaidProgression.modulus]
    rw [show 10*m+4=(10*m-1)+5 by omega,pow_add (3:ℕ) (10*m-1) 5,
      pow_add (2:ℕ) (1000*m) 109,pow_add (2:ℕ) (1000*m) 7]
    ring
  have rate : 4*stride m≤2^(1000*m+7)*D := by rw [←align];omega
  have p : 0<(2:ℕ)^H := by positivity
  calc
    _ < q*(2+l+2^H*t) := by nlinarith only [start]
    _ ≤ q*(2^H*(t+4)) := Nat.mul_le_mul_left _ (by nlinarith only [head,p])
    _ = (4*stride m)*(t+4) := by rw [←Nat.mul_assoc,period]
    _ ≤ 2^(1000*m+7)*(D*(t+4)) := by simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right (t+4) rate
    _ ≤ 2^(1000*m+7)*2^(250*m+2) := Nat.mul_le_mul_left _ fit.le
    _ = 2^((1000*m+7)+(250*m+2)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem start_phase {f : Ray} {a e M Q : ℕ} (ef : e=f.odds+1) (mp : 0<M)
    (factor : Q=3^e*M) (cop : M.Coprime (2^f.low)) (same : f.b ≡ a [MOD 3^e]) :
    ∃ r<M, f.B r ≡ a [MOD Q] := by
  obtain ⟨r,small,sel⟩:=linear_class (b:=f.b/3^e) (t:=a/3^e) mp cop
  have eqn:=(sel r).mpr (Nat.ModEq.refl _)
  have mult:=eqn.mul_left' (3^e)
  rw [←factor] at mult
  have add:=mult.add_left (f.b%3^e)
  have old : f.b%3^e+3^e*(f.b/3^e+2^f.low*r)=f.B r := by
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div]
    unfold Ray.B Ray.bp;rw [←ef];ring
  have rhs : f.b%3^e+3^e*(a/3^e)=a := by
    change f.b%3^e=a%3^e at same
    rw [same,Nat.mod_add_div]
  rw [old,rhs] at add
  exact ⟨r,small,add⟩

/-- Every compatible positive-center address has complete physical
blocks at all sufficiently large scales, including the exact original
rank comparison and source survival at every index. -/
theorem block {f : Ray} (cert : Certified f) (a : ℕ) (same : f.b ≡ a [MOD 3^(f.odds+1)]) :
    ∀ᶠ m in atTop, Physical f a m := by
  let e:=f.odds+1
  let n₀:=rowSource f.b
  filter_upwards [eventually_ge_atTop (10+f.low+e+n₀.log2+1)] with m far
  have hm : 10≤ m := by omega
  have room : e≤10*m-1 := by omega
  let Q:=3^(10*m-1)
  let M:=3^(10*m-1-e)
  let h:=f.low+2
  let L:=1000*m+109-f.low
  let q:=2^h*Q
  have lp : f.low+L=1000*m+109 := by dsimp only [L];omega
  have factor : Q=3^e*M := by dsimp only [Q,M];rw [←pow_add];congr 1;omega
  have mp : 0<M := by dsimp [M];positivity
  have qp : 0<Q := by dsimp [Q];positivity
  have cop : M.Coprime (2^f.low) := by dsimp only [M];exact (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,rs,near⟩:=start_phase (f:=f) (e:=e) rfl mp factor cop same
  let v (s : ℕ):=r+M*s
  let N:=rowSource (f.B r)
  have p_line (s : ℕ) : f.B (v s)=f.B r+(2^f.low*Q)*s := by
    unfold Ray.B Ray.bp;dsimp only [v];rw [factor];dsimp only [e];ring
  have source (s : ℕ) : rowSource (f.B (v s))=N+q*s := by
    dsimp only [N,v,q,h];rw [(lines cert _).1,(lines cert _).1,factor];dsimp only [e];ring
  have seed_small : n₀<q := calc
    n₀ < 2^(n₀.log2+1) := Nat.lt_log2_self
    _ ≤ 2^(10*m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ Q := Nat.pow_le_pow_left (by decide) _
    _ ≤ q := Nat.le_mul_of_pos_left _ (by positivity : 0<(2:ℕ)^h)
  have start : N<2*q := by
    have inc : 2^h*(3^e*r)<q := by
      dsimp only [q];rw [factor]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left rs (by positivity)) (by positivity)
    have original : N=n₀+2^h*(3^e*r) := (lines cert r).1
    omega
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q h Q L rfl (by dsimp only [Q];exact (by decide : Odd (3:ℕ)).pow)
  let A:=f.B (v l)
  have large : 2^(1000*m)≤A := calc
    _ ≤ 2^(f.low+L) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^f.low*2^L := pow_add ..
    _ ≤ 2^f.low*l := Nat.mul_le_mul_left _ lo
    _ ≤ 2^f.low*(Q*l) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ qp)
    _ ≤ A := by dsimp only [A];rw [p_line,←Nat.mul_assoc];exact Nat.le_add_left .. 
  have address : A ≡ a [MOD Q] := by
    dsimp only [A];rw [p_line,show 2^f.low*Q*l=Q*(2^f.low*l) by ring]
    exact (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans near
  have period : (2^f.low*Q)*2^L=stride m := by unfold stride;rw [←lp,pow_add];dsimp only [Q];ring
  have source_period : q*2^L=4*stride m := by
    rw [←period];dsimp only [q,h];rw [pow_add];ring
  refine ⟨A,large,address,?_⟩
  intro t inside
  let s:=l+2^L*t
  have phys : A+stride m*t=f.B (v s) := by
    dsimp only [A,s];rw [p_line,p_line,←period];ring
  have bound:=block_bound hm start source_period hi inside
  have value : rowSource (f.B (v s))<2^(1251*m) := (source s).trans_lt bound
  have bgt : 0<f.B (v s) := by
    have base:=cert.large.trans_lt cert.smaller
    unfold Ray.B;omega
  have pos : 0<rowSource (f.B (v s)) := by unfold rowSource;omega
  have cap := (Nat.log2_lt pos.ne').mpr value
  have congr : rowSource (f.B (v s)) ≡ rowSource f.b [MOD 2^h] := by
    rw [(lines cert _).1];exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have pre (i : ℕ) (scope : i≤h) : rowSource (f.B (v s))≤T^[i] (rowSource (f.B (v s))) :=
    prefix_no_drop (congr.of_dvd (pow_dvd_pow 2 scope)) (cert.parent_slopes ⟨i,by dsimp only [h] at scope;omega⟩)
  have bit : 2^L∣T^[h] (rowSource (f.B (v s)))+1 := by
    rw [source]
    have split : N+q*s=(N+q*l)+2^h*(2^L*(Q*t)) := by dsimp only [s,q];ring
    rw [split,shortcutIterate_add_pow]
    have div : 2^L∣shortcutSlope h (N+q*l)*(2^L*(Q*t)) := (dvd_mul_right ..).mul_left _
    rw [show T^[h] (N+q*l)+shortcutSlope h (N+q*l)*(2^L*(Q*t))+1=
        (T^[h] (N+q*l)+1)+shortcutSlope h (N+q*l)*(2^L*(Q*t)) by omega]
    exact dvd_add tail div
  have live : Live (rowSource (f.B (v s))) := ⟨pos,full_horizon_of_odd_tail (C:=400*m) pos pre bit
    (by dsimp only [h,L];omega) (gain (by dsimp only [L];omega))⟩
  rw [phys]
  refine ⟨?_,v s,rfl,of_live cert live⟩
  apply (Nat.log2_lt bgt.ne').mpr
  exact (by unfold rowSource at value;omega : f.B (v s)<2^(1251*m))

/-- The frozen source digits are necessary as well. Every additional
ternary digit of a compatible integer parent center can be prescribed. -/
theorem block_iff {f : Ray} (cert : Certified f) (a : ℕ) :
    (∀ᶠ m in atTop, Physical f a m) ↔ f.b ≡ a [MOD 3^(f.odds+1)] := by
  refine ⟨?_,block cert a⟩
  intro all
  obtain ⟨m,big,run⟩:=Filter.Eventually.exists ((eventually_ge_atTop (f.odds+5)).and all)
  obtain ⟨A,_,near,full⟩:=run
  have pos : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega : 4≤ m))
  obtain ⟨_,v,zero,_⟩:=full 0 pos
  have eqn : A=f.B v := by simpa using zero
  have base : f.B v ≡ f.b [MOD 3^(f.odds+1)] := by
    unfold Ray.B Ray.bp;rw [show 2^f.low*3^(f.odds+1)*v=3^(f.odds+1)*(2^f.low*v) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  rw [eqn] at near
  exact base.symm.trans (near.of_dvd (pow_dvd_pow 3 (by omega)))

#print axioms block
#print axioms block_iff
end CollatzConjecture.OriginalRowZeroTemplateBlock
