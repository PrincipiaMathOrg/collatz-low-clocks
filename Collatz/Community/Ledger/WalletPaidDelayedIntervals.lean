import Collatz.Community.Ledger.WalletCriticalWordShare
import Collatz.Community.Ledger.WalletCriticalOriginalTickets
namespace CollatzConjecture.WalletDelayedPrefixes
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible tailArm eval_prefix compat_prefix)
open PairedWalk (Win words fraction)
local notation "T" => shortcutStep
noncomputable section
def sub (p:Arm) (e r:ℕ):Arm:=tailArm p e r 1 (by decide)
theorem value (p:Arm) (e r v:ℕ):val (sub p e r) v=T^[e] (val p (r+2^e*v)):=by
  simpa [sub] using eval_prefix p e r 1 v (by decide)
theorem word (p q:Arm) (e r d w:ℕ):Win p q (e+d) (r+2^e*w) ↔ Win (sub p e r) (sub q e r) d w:=by
  unfold Win;apply forall_congr';intro n
  rw [value,value,←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm d e,
    show r+2^e*(w+2^d*n)=r+2^e*w+2^(e+d)*n by rw [pow_add];ring]
theorem has_delay {p q:Arm} (comp:Compatible p q) (e r:ℕ) (alive:¬Win p q e r):
    WalletFairTail.Law (fraction (sub p e r) (sub q e r)):=by
  apply WalletFairTail.compatible (compat_prefix _ _ 1 (by decide) comp)
  intro agree;apply alive;intro n
  have step:val (sub p e r) n=val (sub q e r) n:=agree n
  simpa only [value] using step
theorem root_diff {p q:Arm} {e r} (alive:¬Win p q e r):¬∀n,val p n=val q n:=by
  intro eq;apply alive;intro n;rw [eq]
def fail (p q:Arm) (d:ℕ):Finset ℕ:=Finset.range (2^d) \ words p q d
theorem fail_fraction (p q:Arm) (d:ℕ):((fail p q d).card:ℝ)/2^d=1-fraction p q d:=by
  classical
  have inc:words p q d⊆Finset.range (2^d):=Finset.filter_subset _ _
  have nle:(words p q d).card≤2^d:=by simpa using Finset.card_le_card inc
  unfold fail fraction PairedWalk.count;rw [Finset.card_sdiff_of_subset inc,Finset.card_range,Nat.cast_sub nle,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity)]
def emb (e r:ℕ):ℕ↪ℕ:=⟨fun n=>r+2^e*n,fun i j eq=>by
  have h:2^e*i=2^e*j:=Nat.add_left_cancel eq
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
def selected (p q:Arm) (e r d:ℕ):Finset ℕ:=(fail (sub p e r) (sub q e r) d).map (emb e r)
theorem mem_selected {p q:Arm} {e r d v:ℕ} (small:r<2^e):v∈selected p q e r d ↔ v∈fail p q (e+d) ∧ v%2^e=r:=by
  classical
  have pp:0<2^e:=by positivity
  have test {p q:Arm} {d v:ℕ}:v∈fail p q d↔v<2^d ∧ ¬Win p q d v:=by
    simp only [fail,words,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range];tauto
  constructor
  · intro h;obtain ⟨w,win,eq⟩:=Finset.mem_map.mp h
    change r+2^e*w=v at eq;subst v
    obtain ⟨bound,non⟩:=test.mp win
    have b:2^e*(w+1)≤2^(e+d):=by rw [pow_add];exact Nat.mul_le_mul_left _ bound
    refine ⟨test.mpr ⟨?_,fun a=>non ((word _ _ _ _ _ _).mp a)⟩,?_⟩
    · rw [Nat.mul_add,Nat.mul_one] at b;omega
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  · rintro ⟨h,mod⟩;obtain ⟨bound,non⟩:=test.mp h
    have shape:r+2^e*(v/2^e)=v:=by simpa only [mod] using Nat.mod_add_div v (2^e)
    apply Finset.mem_map.mpr
    refine ⟨v/2^e,test.mpr ⟨?_,?_⟩,shape⟩
    · exact (Nat.div_lt_iff_lt_mul pp).mpr (by rwa [pow_add,mul_comm] at bound)
    · intro win;apply non;exact shape ▸ (word _ _ _ _ _ _).mpr win
theorem relative_count {p q:Arm} (comp:Compatible p q) {e r:ℕ} (alive:¬Win p q e r) :
    ∃δ:ℝ,0<δ ∧ ∀ d:ℕ,0<d→δ*(fail p q (e+d)).card≤(selected p q e r d).card:=by
  obtain ⟨δ,dp,ok⟩:=WalletCriticalWordShare.relative (WalletFairTail.compatible comp (root_diff alive)) (has_delay comp e r alive) e
  refine ⟨δ,dp,?_⟩;intro d hd
  have fact:=ok d hd
  rw [←fail_fraction,←fail_fraction] at fact
  unfold selected;rw [Finset.card_map,pow_add] at *
  have dpos:0<(2:ℝ)^e*2^d:=by positivity
  field_simp at fact
  exact fact
#print axioms mem_selected
#print axioms relative_count
end
end CollatzConjecture.WalletDelayedPrefixes

namespace CollatzConjecture.WalletDelayedIntervals
open WalletPairedWords (Arm val)
open PairedWalk (Win hits)
open WalletDelayedPrefixes (sub value selected fail)
local notation "T" => shortcutStep
noncomputable section
open scoped Classical
theorem offset {P r:ℕ} (small:r<P) (a:ℕ):∃i<P,(a+i)%P=r:=by
  have ap:=Nat.mod_lt a (show 0<P by omega)
  by_cases le:a%P≤r
  · refine ⟨r-a%P,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show r-a%P<P by omega),Nat.add_sub_of_le le,Nat.mod_eq_of_lt small]
  · refine ⟨P+r-a%P,by omega,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show P+r-a%P<P by omega),show a%P+(P+r-a%P)=r+P by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]
theorem two_steps {p q:Arm} {d t:ℕ} (non:¬Win p q d (t%2^d)):
    T^[d] (val p t)≠T^[d] (val q t) ∨ T^[d] (val p (t+2^d))≠T^[d] (val q (t+2^d)):=by
  by_contra! both
  let r:=t%2^d
  let v:=t/2^d
  have at0:r+2^d*v=t:=Nat.mod_add_div _ _
  have at1:r+2^d*(v+1)=t+2^d:=by rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,at0]
  have eq (z:ℕ):val (sub p d r) z=T^[d] (val p (r+2^d*z)):=value _ _ _ _
  have eq' (z:ℕ):val (sub q d r) z=T^[d] (val q (r+2^d*z)):=value _ _ _ _
  have v0:val (sub p d r) v=val (sub q d r) v:=by rw [eq,eq',at0,both.1]
  have v1:val (sub p d r) (v+1)=val (sub q d r) (v+1):=by rw [eq,eq',at1,both.2]
  unfold val at v0 v1
  simp only [Nat.mul_add,Nat.mul_one] at v1
  have slope:(sub p d r).slope=(sub q d r).slope:=by omega
  rw [slope] at v0
  have base:(sub p d r).base=(sub q d r).base:=by omega
  apply non;intro z
  change T^[d] (val p (r+2^d*z))=T^[d] (val q (r+2^d*z))
  rw [←eq,←eq'];unfold val;rw [slope,base]
theorem lower {P:ℕ} (pp:0<P) (S:Finset ℕ) (E:ℕ→Prop) (good:∀r∈S,r<P)
    (pair:∀r∈S,∀t,t%P=r→E t ∨ E (t+P)) (a N:ℕ) :
    S.card*(N/(2*P))≤hits E a N:=by
  let m:=N/(2*P)
  let b (k:ℕ):=a+(2*P)*k
  let ExistsAt (k r:ℕ):Prop:=∃ i<2*P,E (b k+i) ∧ (b k+i)%P=r
  have produce {r:ℕ} (h:r∈S) (k:ℕ):ExistsAt k r:=by
    obtain ⟨i,ip,ir⟩:=offset (good r h) (b k)
    rcases pair r h _ ir with left|right
    · exact ⟨i,by omega,left,ir⟩
    · exact ⟨i+P,by omega,by simpa only [←Nat.add_assoc] using right,by rw [←Nat.add_assoc,Nat.add_mod_right,ir]⟩
  let off (k r:ℕ):ℕ:=if h:ExistsAt k r then h.choose else 0
  have pick {r:ℕ} (h:r∈S) (k:ℕ):off k r<2*P ∧ E (b k+off k r) ∧ (b k+off k r)%P=r:=by
    have e:=produce h k;simpa only [off,dite_eq_left e] using e.choose_spec
  change S.card*m≤_
  rw [←Finset.card_range m,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun u:ℕ×ℕ=>(2*P)*u.2+off u.2 u.1)
  · rintro ⟨r,k⟩ mem;obtain ⟨hr,hk⟩:=Finset.mem_product.mp mem
    have klt:=Finset.mem_range.mp hk
    obtain ⟨ob,live,_⟩:=pick hr k
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_range.mpr ?_,by simpa [b,Nat.add_assoc] using live⟩
    have left:=Nat.mul_le_mul_left (2*P) (show k+1 ≤ m by omega)
    have right:(2*P)*m≤N:=Nat.mul_div_le N (2*P)
    change 2*P*k+off k r<N
    change off k r<2*P at ob
    rw [Nat.mul_add,Nat.mul_one] at left;omega
  · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj equal
    obtain ⟨hr,_⟩:=Finset.mem_product.mp hk;obtain ⟨hs,_⟩:=Finset.mem_product.mp hj
    obtain ⟨kr,_,er⟩:=pick hr k;obtain ⟨js,_,es⟩:=pick hs j
    change 2*P*k+off k r=2*P*j+off j s at equal
    have kg (z x:ℕ) (h:x<2*P):(2*P*z+x)/(2*P)=z:=by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]
    have kj:=congrArg (·/(2*P)) equal
    rw [kg _ _ kr,kg _ _ js] at kj
    subst j
    have offeq:off k r=off k s:=by omega
    rw [offeq] at er;congr 1;exact er.symm.trans es
def Scalar (p q:Arm) (d t:ℕ):Prop:=T^[d] (val p t)≠T^[d] (val q t)
theorem membership {p q:Arm} {d t:ℕ} (h:Scalar p q d t):t%2^d∈fail p q d:=by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  intro m
  have w:=(Finset.mem_filter.mp m).2 (t/2^d)
  rw [Nat.mod_add_div] at w;exact h w
theorem multiples {P N:ℕ} (pp:0<P) (big:2*P≤N):N/P+1≤4*(N/(2*P)):=by
  have step:N/P/2=N/(2*P):=by rw [Nat.div_div_eq_div_mul,Nat.mul_comm P 2]
  have ge:2≤N/P:=(Nat.le_div_iff_mul_le pp).mpr big
  omega
theorem scalar_share {p q:Arm} (comp:WalletPairedAll.Compatible p q) {e r:ℕ} (rb:r<2^e) (alive:¬Win p q e r):
    ∃δ:ℝ,0<δ ∧ ∀ d:ℕ,0<d→∀a N:ℕ,2*2^(e+d)≤N→
      δ*hits (Scalar p q (e+d)) a N≤hits (fun t=>t%2^e=r ∧ Scalar p q (e+d) t) a N:=by
  obtain ⟨δ,dp,share⟩:=WalletDelayedPrefixes.relative_count comp alive
  refine ⟨δ/4,by positivity,?_⟩
  intro d hd a N big
  let P:ℕ:=2^(e+d)
  let F:=fail p q (e+d)
  let S:=selected p q e r d
  let H:=Scalar p q (e+d)
  let E (t:ℕ):Prop:=t%2^e=r ∧ H t
  have pp:0<P:=by dsimp [P];positivity
  have upper:hits H a N≤F.card*(N/P+1):=PairedWalk.residue_cap pp F (fun _ h=>membership h) a N
  have good {v} (m:v∈S):v∈F ∧ v%2^e=r:=(WalletDelayedPrefixes.mem_selected rb).mp m
  have lt (v) (m:v∈S):v<P:=Finset.mem_range.mp (Finset.mem_sdiff.mp (good m).1).1
  have pair (v) (hv:v∈S) (t) (eq:t%P=v):E t ∨ E (t+P):=by
    have dv:2^e∣P:=Nat.pow_dvd_pow 2 (Nat.le_add_right e d)
    have addr (i:ℕ) (eqi:i%P=v):i%2^e=r:=by rw [←Nat.mod_mod_of_dvd i dv,eqi,(good hv).2]
    have nv:¬Win p q (e+d) (t%P):=by
      rw [eq];intro h;exact (Finset.mem_sdiff.mp (good hv).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt v hv),h⟩)
    rcases two_steps nv with left|right
    · exact Or.inl ⟨addr _ eq,left⟩
    · exact Or.inr ⟨addr _ (by rw [Nat.add_mod_right,eq]),right⟩
  have low:=lower pp S E lt pair a N
  have up:=upper.trans (Nat.mul_le_mul_left _ (multiples pp big))
  have upper':(hits H a N:ℝ)≤(F.card:ℝ)*(4*(N/(2*P):ℕ)):=by exact_mod_cast up
  have lower':(S.card:ℝ)*(N/(2*P):ℕ)≤hits E a N:=by exact_mod_cast low
  have frac:δ*(F.card:ℝ)≤S.card:=share d hd
  change δ/4*(hits H a N:ℝ)≤hits E a N
  calc
    _≤δ/4*((F.card:ℝ)*(4*(N/(2*P):ℕ))):=mul_le_mul_of_nonneg_left upper' (by positivity)
    _=(δ*(F.card:ℝ))*(N/(2*P):ℕ):=by ring
    _≤_ := (mul_le_mul_of_nonneg_right frac (by positivity)).trans lower'
#print axioms two_steps
#print axioms lower
#print axioms scalar_share
end
end CollatzConjecture.WalletDelayedIntervals

namespace CollatzConjecture.WalletCriticalScalarShare
open WalletCriticalSeeds
open WalletCriticalWordShare (normalized normalized_val)
open WalletLadderWords (up)
open PairedWalk (Win hits)
local notation "T" => shortcutStep
def Delayed (b:Bool) (D t:ℕ):Prop:=
  T^[D+bits b] (raw b t)≠T^[D+bits b] (up (raw b t))
theorem scalar (b:Bool) (D t:ℕ):WalletDelayedIntervals.Scalar (normalized b false) (normalized b true) D t ↔ Delayed b D t:=by
  unfold WalletDelayedIntervals.Scalar Delayed
  rw [normalized_val,normalized_val]
  simp only [Bool.false_eq_true,↓reduceIte,Function.iterate_add_apply]
theorem comp (b:Bool):WalletPairedAll.Compatible (normalized b false) (normalized b true):=by
  refine ⟨shortcutOddCount (bits b) (up (a b))+2,shortcutOddCount (bits b) (a b),?_⟩
  simp only [normalized,PairedWalk.armAfter,Bool.false_eq_true,↓reduceIte,Nat.add_zero,pow_add]
  ring
theorem live (b:Bool):¬Win (normalized b false) (normalized b true) (split b) (r b):=by
  intro w
  have hit:=w 0
  simp only [Nat.mul_zero,Nat.add_zero,normalized_val,Bool.false_eq_true,↓reduceIte,←Function.iterate_add_apply] at hit
  have clk:split b+bits b=k b 0:=by cases b <;> decide
  have addr:parentRay b 0 0=raw b (r b):=by simp [parentRay,x]
  have eq:=owner_ends b 0 0
  rw [addr] at eq
  rw [clk,eq.1,eq.2] at hit
  unfold p q at hit;simp at hit
theorem intervals (b:Bool):∃δ:ℝ,0<δ ∧∀d:ℕ,0<d→∀a N:ℕ,2*2^(split b+d)≤N→
    δ*hits (Delayed b (split b+d)) a N≤
      hits (fun t=>t%2^(split b)=r b ∧ Delayed b (split b+d) t) a N:=by
  have small:r b<2^(split b):=by cases b <;> decide
  obtain ⟨δ,dp,ineq⟩:=WalletDelayedIntervals.scalar_share (comp b) small (live b)
  exact ⟨δ,dp,fun d hd a N big=>by simpa only [funext (fun t=>propext (scalar b (split b+d) t))] using ineq d hd a N big⟩
#print axioms intervals
end CollatzConjecture.WalletCriticalScalarShare

namespace CollatzConjecture.WalletPaidDelayedIntervals
open PairedWalk (hits)
open WalletCriticalScalarShare (Delayed)
open WalletCriticalSeeds (split r x)
open WalletCriticalPhases (idx)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Paid)
private theorem hits_mono {E F:ℕ→Prop} (inc:∀t,E t→F t) (a N:ℕ):hits E a N≤hits F a N:=by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨inwin,haveE⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨inwin,inc _ haveE⟩
theorem receipt (b:Bool) {t:ℕ} (address:t%2^(split b)=r b):Paid old (idx b t):=by
  have shape:x b 0 (t/2^(split b))=t:=by
    change r b+2^(split b)*(t/2^(split b))=t
    exact (congrArg (fun n:ℕ=>n+2^(split b)*(t/2^(split b))) address.symm).trans (Nat.mod_add_div _ _)
  rw [←shape]
  exact WalletCriticalOriginalTickets.local_paid b _
theorem paid (b:Bool):∃δ:ℝ,0<δ ∧∀d:ℕ,0<d→∀a N:ℕ,2*2^(split b+d)≤N→
    δ*hits (Delayed b (split b+d)) a N≤
      hits (fun t=>Paid old (idx b t) ∧ Delayed b (split b+d) t) a N:=by
  classical
  obtain ⟨δ,good,ok⟩:=WalletCriticalScalarShare.intervals b
  refine ⟨δ,good,?_⟩;intro d hd a N hn
  apply (ok d hd a N hn).trans
  apply Nat.cast_le.mpr
  exact hits_mono (fun _ ⟨phase,fail⟩=>⟨receipt b phase,fail⟩) a N
#print axioms paid
end CollatzConjecture.WalletPaidDelayedIntervals
