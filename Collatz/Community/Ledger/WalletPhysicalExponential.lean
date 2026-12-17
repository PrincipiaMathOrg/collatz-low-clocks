import Collatz.Community.Ledger.WalletPhysicalTail
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.WalletBinaryScalar
namespace CollatzConjecture.WalletRegularScalar
open WalletPairedWords (Arm val)
open PairedWalk (Holds Win)
local notation "T" => shortcutStep

theorem exact_overhead (d x:ℕ) : ∃ e, 2^d*T^[d] x=shortcutSlope d x*x+e ∧ e+2^d≤2^(d-shortcutOddCount d x)*shortcutSlope d x :=by
  induction d generalizing x with
  | zero=>exact ⟨0,by simp [shortcutSlope],by simp [shortcutSlope,shortcutOddCount]⟩
  | succ d ih=>
    obtain ⟨e,eq,cap⟩:=ih (T x)
    let a:=shortcutSlope d (T x)
    let o:=shortcutOddCount d (T x)
    have lim:o≤d:=shortcutOddCount_le ..
    change e+2^d≤2^(d-o)*a at cap
    by_cases even:Even x
    · have h:2*T x=x:=by unfold shortcutStep;rw [ite_eq_left even];rw [Nat.even_iff] at even;omega
      refine ⟨2*e,?_,?_⟩
      · rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_left even,one_mul,Nat.mul_assoc,eq]
        change 2*(a*T x+e)=a*x+2*e
        calc _=a*(2*T x)+2*e:=by ring
             _=_:=by rw [h]
      · simp only [shortcutOddCount,shortcutSlope,ite_eq_left even,one_mul,Nat.add_zero]
        change 2*e+2^(d+1)≤2^(d+1-o)*a
        rw [show d+1-o=(d-o)+1 by omega,pow_succ' (2:ℕ) d,pow_succ' (2:ℕ) (d-o),Nat.mul_assoc]
        omega
    · have h:2*T x=3*x+1:=by unfold shortcutStep;rw [ite_eq_right even];rw [Nat.even_iff] at even;omega
      refine ⟨a+2*e,?_,?_⟩
      · rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_right even,Nat.mul_assoc,eq]
        change 2*(a*T x+e)=3*a*x+(a+2*e)
        calc _=a*(2*T x)+2*e:=by ring
             _=_:=by rw [h];ring
      · simp only [shortcutOddCount,shortcutSlope,ite_eq_right even]
        change a+2*e+2^(d+1)≤2^(d+1-(o+1))*(3*a)
        rw [show d+1-(o+1)=d-o by omega,pow_succ']
        have extra:a≤2^(d-o)*a:=Nat.le_mul_of_pos_left _ (by positivity)
        linarith only [cap,extra]

theorem regular_slope {m d k x y:ℕ} {c:ℤ} (line:(y:ℤ)=(3:ℤ)^k*x+c)
    (px:m ≤ shortcutOddCount d x) (py:m ≤ shortcutOddCount d y)
    (size:3^k*2^(d-m)+3*c.natAbs<2*3^k*x) (hit:T^[d] x=T^[d] y) :
    shortcutSlope d x=shortcutSlope d y*3^k :=by
  let a:=shortcutSlope d x
  let b:=shortcutSlope d y
  let K:ℤ:=3^k
  let H:ℤ:=2^(d-m)
  obtain ⟨e,leq,lc⟩:=exact_overhead d x
  obtain ⟨f,req,rc⟩:=exact_overhead d y
  rw [hit,req] at leq
  have eq':(b:ℤ)*y+f=a*x+e:=by exact_mod_cast leq
  rw [line] at eq'
  change (b:ℤ)*(K*x+c)+f=a*x+e at eq'
  have boundx:e≤2^(d-m)*a:=(Nat.le_add_right e _).trans (lc.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left px d))))
  have boundy:f≤2^(d-m)*b:=(Nat.le_add_right f _).trans (rc.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left py d))))
  have lcap:(e:ℤ)≤H*a:=by dsimp [H];exact_mod_cast boundx
  have rcap:(f:ℤ)≤H*b:=by dsimp [H];exact_mod_cast boundy
  have big:K*H+3*|c|<2*K*x:=by dsimp [K,H];rw [←Int.natCast_natAbs];exact_mod_cast size
  have cp:0≤|c|:=abs_nonneg _
  have kb:1≤K:=one_le_pow₀ (by decide)
  have hp:0<H:=by dsimp [H];positivity
  have pb:0<(b:ℤ):=by dsimp [b];rw [shortcutSlope_eq_three_pow];push_cast;positivity
  have z:=mul_lt_mul_of_pos_left big pb
  let i:=shortcutOddCount d x
  let j:=shortcutOddCount d y+k
  have az:(a:ℤ)=3^i:=by dsimp [a,i];rw [shortcutSlope_eq_three_pow];push_cast;rfl
  have bz:(b:ℤ)*K=3^j:=by dsimp [b,j,K];rw [shortcutSlope_eq_three_pow,pow_add];push_cast;rfl
  rcases lt_trichotomy i j with lt|eq|gt
  · have order:(a:ℤ)*3≤b*K:=by rw [az,bz,←pow_succ];exact pow_le_pow_right₀ (by decide) lt
    have major:=mul_le_mul_of_nonneg_right order (show (0:ℤ)≤x by positivity)
    have err:=mul_le_mul_of_nonneg_left order hp.le
    have off:=mul_le_mul_of_nonneg_left (neg_le_abs c) pb.le
    linarith only [eq',major,lcap,z,err,off,show 0≤(f:ℤ) by positivity]
  · rw [eq,←bz] at az;dsimp [a,b,K] at az;exact_mod_cast az
  · have order:(b:ℤ)*K*3≤a:=by rw [az,bz,←pow_succ];exact pow_le_pow_right₀ (by decide) gt
    have major:=mul_le_mul_of_nonneg_right order (show (0:ℤ)≤x by positivity)
    have err:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kb hp.le) pb.le
    have off:=mul_le_mul_of_nonneg_left (le_abs_self c) pb.le
    have absb:=mul_nonneg pb.le cp
    linarith only [eq',major,rcap,z,err,off,absb,show 0≤(e:ℤ) by positivity]

theorem regular_word {p q:Arm} {k m d t:ℕ} {c:ℤ} (rel:Holds (k,c) p q)
    (px:m ≤ shortcutOddCount d (val p t)) (py:m ≤ shortcutOddCount d (val q t))
    (size:3^k*2^(d-m)+3*c.natAbs<2*3^k*val p t) (hit:T^[d] (val p t)=T^[d] (val q t)) :
    Win p q d (t%2^d) :=WalletScalarCylinder.word_of_slope rel (regular_slope (rel t) px py size hit) hit
#print axioms exact_overhead
#print axioms regular_word
end CollatzConjecture.WalletRegularScalar

namespace CollatzConjecture.WalletPhysicalOddTail
open PairedWalk (Holds Win)
open WalletPairedWords (Arm val)
open WalletPhysicalWordCounts (physical missed offset locate)
open Finset
local notation "T" => shortcutStep
noncomputable section
open scoped Classical

def scarce (d m:ℕ) := (range (2^d)).filter (fun x=>shortcutOddCount d x < m)
def atypical (p:Arm) (d m a:ℕ) := (range (2^d)).filter (fun i=>shortcutOddCount d (val p (a+i)) < m)
theorem small (n:ℕ) : (scarce (5*n) n).card≤16^n :=by
  let z:ℝ:=1/3
  have zp:0<z:=by norm_num [z]
  have lower:(scarce (5*n) n).card*z^n ≤ (1+z)^(5*n) :=by
    calc
      _=∑ x ∈ scarce (5*n) n,z^n:=by rw [sum_const,nsmul_eq_mul]
      _≤∑ x ∈ scarce (5*n) n,z^shortcutOddCount (5*n) x:=by
        apply sum_le_sum;intro x hx
        exact pow_le_pow_of_le_one zp.le (by norm_num [z]) (mem_filter.mp hx).2.le
      _≤∑ x ∈ range (2^(5*n)),z^shortcutOddCount (5*n) x:=by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        intro x _ _;positivity
      _=_:=by simpa using sum_shortcutOddCount_pow_dyadic z (5*n) 1
  have upper:(1+z)^(5*n)≤(16:ℝ)^n*z^n:=by
    rw [pow_mul,←mul_pow];apply pow_le_pow_left₀ (by positivity);norm_num [z]
  have bound:=le_of_mul_le_mul_right (lower.trans upper) (pow_pos zp n)
  exact_mod_cast bound

theorem permute (p:Arm) (d m a:ℕ) : (atypical p d m a).card≤(scarce d m).card :=by
  apply Finset.card_le_card_of_injOn (fun i=>val p (a+i)%2^d)
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    rw [shortcutOddCount_mod_pow];exact (mem_filter.mp hi).2
  · intro i hi j hj eq
    have bi:=mem_range.mp (mem_filter.mp hi).1
    have bj:=mem_range.mp (mem_filter.mp hj).1
    have cop:(2^d).Coprime p.slope:= (Nat.coprime_two_left.mpr p.odd).pow_left _
    change p.base+p.slope*(a+i)≡p.base+p.slope*(a+j) [MOD 2^d] at eq
    have term:=Nat.ModEq.add_left_cancel' a ((Nat.ModEq.add_left_cancel' p.base eq).cancel_left_of_coprime cop)
    change i%2^d=j%2^d at term
    rwa [Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bj] at term

theorem gap {p q:Arm} {k:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (d m a:ℕ) :
    (missed p q d).card ≤ (physical p q d a).card+2*(scarce d m).card+(2^(d-m)+2*c.natAbs+1) :=by
  let N:=2^d
  let tail:=range (2^(d-m)+2*c.natAbs+1)
  let good:=physical p q d a
  let A:=atypical p d m a
  let B:=atypical q d m a
  have cover:(missed p q d).card≤(((good ∪ A) ∪ B) ∪ tail).card :=by
    apply Finset.card_le_card_of_injOn (offset a N)
    · intro r hr
      obtain ⟨rb,miss⟩:=mem_filter.mp hr
      obtain ⟨bound,z,_⟩:=locate a (mem_range.mp rb)
      let i:=offset a N r
      have split: i∈good ∨ i∈A ∨ i∈B ∨ i∈tail:=by
        by_cases scalar:T^[d] (val p (a+i))=T^[d] (val q (a+i))
        · by_cases one:shortcutOddCount d (val p (a+i)) < m
          · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr bound,one⟩))
          by_cases two:shortcutOddCount d (val q (a+i)) < m
          · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr bound,two⟩)))
          apply Or.inr;apply Or.inr;apply Or.inr;apply mem_range.mpr
          by_contra! expensive
          have valbig:2^(d-m)+2*c.natAbs<val p (a+i):=by
            have ps:0<p.slope:=by obtain ⟨l,h⟩:=p.odd;omega
            have h:i≤val p (a+i):=(Nat.le_add_left ..).trans ((Nat.le_mul_of_pos_left _ ps).trans (Nat.le_add_left ..))
            omega
          have cost:3^k*2^(d-m)+3*c.natAbs<2*3^k*val p (a+i):=by
            have mult:=Nat.mul_lt_mul_of_pos_left valbig (show 0<2*3^k by positivity)
            have surcharge:c.natAbs≤3^k*c.natAbs:=Nat.le_mul_of_pos_left _ (by positivity)
            linarith only [mult,surcharge,show 0≤3^k*2^(d-m) by positivity,show 0≤c.natAbs by positivity]
          have win:=WalletRegularScalar.regular_word rel (by omega) (by omega) cost scalar
          exact miss (z ▸ win)
        · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr bound,scalar⟩)
      change i∈((good∪A)∪B)∪tail
      simpa only [mem_union,or_assoc] using split
    · intro r hr t ht eq
      have rr:=locate a (mem_range.mp (mem_filter.mp hr).1)
      have tt:=locate a (mem_range.mp (mem_filter.mp ht).1)
      exact rr.2.1.symm.trans ((congrArg (fun w=>(a+w)%N) eq).trans tt.2.1)
  have h1:=Finset.card_union_le ((good∪A)∪B) tail
  have h2:=Finset.card_union_le (good∪A) B
  have h3:=Finset.card_union_le good A
  have h4:=permute p d m a
  have h5:=permute q d m a
  change A.card≤_ at h4
  change B.card≤_ at h5
  change _≤good.card+_+_
  have sz:tail.card=2^(d-m)+2*c.natAbs+1:=card_range _
  omega

theorem exponential {p q:Arm} {k:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (n a:ℕ) :
    (missed p q (5*n)).card≤(physical p q (5*n) a).card+3*16^n+2*c.natAbs+1 :=by
  have h:=gap rel (5*n) n a
  have r:5*n-n=4*n:=by omega
  rw [r,pow_mul] at h
  have e:=small n
  change _≤_+2*_+(16^n+2*c.natAbs+1) at h
  omega
#print axioms exponential
end
end CollatzConjecture.WalletPhysicalOddTail
