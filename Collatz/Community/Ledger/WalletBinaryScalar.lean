import Collatz.Community.Ledger.WalletParentDistanceBook
namespace CollatzConjecture.WalletBinaryScalar
open WalletPairedWords (Arm val)
open PairedWalk (Holds Win)
local notation "T" => shortcutStep

theorem overhead (d x:ℕ) : ∃ e, 2^d*T^[d] x=shortcutSlope d x*x+e ∧ 6*e≤2^d*shortcutSlope d x :=by
  induction d generalizing x with
  | zero=>exact ⟨0,by simp [shortcutSlope],by simp⟩
  | succ d ih=>
    obtain ⟨e,eq,cap⟩:=ih (T x)
    let a:=shortcutSlope d (T x)
    by_cases even:Even x
    · have h:2*T x=x:=by unfold shortcutStep;rw [ite_eq_left even];rw [Nat.even_iff] at even;omega
      refine ⟨2*e,?_,?_⟩
      · rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_left even,one_mul,Nat.mul_assoc,eq]
        change 2*(a*T x+e)=a*x+2*e
        calc _=a*(2*T x)+2*e:=by ring
             _=_:=by rw [h]
      · rw [pow_succ',shortcutSlope,ite_eq_left even,one_mul,Nat.mul_assoc];omega
    · have h:2*T x=3*x+1:=by unfold shortcutStep;rw [ite_eq_right even];rw [Nat.even_iff] at even;omega
      refine ⟨a+2*e,?_,?_⟩
      · rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_right even,Nat.mul_assoc,eq]
        change 2*(a*T x+e)=3*a*x+(a+2*e)
        calc _=a*(2*T x)+2*e:=by ring
             _=_:=by rw [h];ring
      · rw [pow_succ',shortcutSlope,ite_eq_right even]
        change 6*(a+2*e)≤2*2^d*(3*a)
        change 6*e≤2^d*a at cap
        rcases d with _|d
        · norm_num [a,shortcutSlope] at cap ⊢;omega
        · have two:2≤(2:ℕ)^(d+1):=Nat.le_self_pow (by omega) _
          have bound:=Nat.mul_le_mul_right a two
          nlinarith [cap,bound]

theorem final_odd (d z:ℕ) : ∃ x e,2^(d+1)*T^[d+1] x=shortcutSlope (d+1) x*x+e ∧
    6*e=2^(d+1)*shortcutSlope (d+1) x :=by
  let x:=2^d*(2*z+1)
  have first:T^[d] x=2*z+1:=WalletWholeWindow.halves ..
  have sl:shortcutSlope d x=1:=by
    have shift:=shortcutSlope_add_pow d 0 (2*z+1)
    have zero (j:ℕ):shortcutSlope j 0=1:=by
      induction j with
      | zero=>rfl
      | succ j ih=>simpa [shortcutSlope,shortcutStep] using ih
    simpa only [Nat.zero_add,zero,x] using shift
  have odd:¬Even (2*z+1):=by rw [Nat.even_iff];omega
  have final:T (2*z+1)=3*z+2:=by unfold shortcutStep;rw [ite_eq_right odd];omega
  have total:shortcutSlope (d+1) x=3:=by rw [shortcutSlope_add,sl,first];simp [shortcutSlope,odd]
  refine ⟨x,2^d,?_,?_⟩
  · rw [Function.iterate_succ_apply',first,final,total,pow_succ];dsimp [x];ring
  · rw [total,pow_succ];ring

theorem binary_slope {d k x y:ℕ} {c:ℤ} (line:(y:ℤ)=(3:ℤ)^k*x+c)
    (size:3^k*2^d+18*c.natAbs<12*3^k*x) (hit:T^[d] x=T^[d] y) :
    shortcutSlope d x=shortcutSlope d y*3^k :=by
  let a:=shortcutSlope d x
  let b:=shortcutSlope d y
  let K:ℤ:=3^k
  let H:ℤ:=2^d
  obtain ⟨e,leq,lc⟩:=overhead d x
  obtain ⟨f,req,rc⟩:=overhead d y
  rw [hit,req] at leq
  have eq':(b:ℤ)*y+f=a*x+e:=by exact_mod_cast leq
  rw [line] at eq'
  change (b:ℤ)*(K*x+c)+f=a*x+e at eq'
  have lcap:6*(e:ℤ)≤H*a:=by dsimp [H,a];exact_mod_cast lc
  have rcap:6*(f:ℤ)≤H*b:=by dsimp [H,b];exact_mod_cast rc
  have big:K*H+18*|c|<12*K*x:=by dsimp [K,H];rw [←Int.natCast_natAbs];exact_mod_cast size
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

theorem binary_word {p q:Arm} {k d t:ℕ} {c:ℤ} (rel:Holds (k,c) p q)
    (size:3^k*2^d+18*c.natAbs<12*3^k*val p t) (hit:T^[d] (val p t)=T^[d] (val q t)) :
    Win p q d (t%2^d) :=WalletScalarCylinder.word_of_slope rel (binary_slope (rel t) size hit) hit
def one:Arm:=⟨0,1,by decide⟩
def three:Arm:=⟨0,3,by decide⟩
theorem binary_lower (n:ℕ) :
    let x:=5*2^n
    let d:=n+11
    T^[d] (val one x)=T^[d] (val three x) ∧ ¬Win one three d (x%2^d) :=by
  dsimp only
  have div (v:ℕ):T^[n+11] (2^n*v)=T^[11] v:=by
    rw [Nat.add_comm n 11,Function.iterate_add_apply,WalletWholeWindow.halves]
  have small:5*2^n<2^(n+11):=by rw [pow_add,Nat.mul_comm 5];exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  have lp:val one (5*2^n)=2^n*5:=by unfold val one;ring
  have rp:val three (5*2^n)=2^n*15:=by unfold val three;ring
  refine ⟨by rw [lp,rp,div,div];decide +kernel,?_⟩
  intro hit
  have cert:=hit 1
  rw [Nat.mod_eq_of_lt small,Nat.mul_one] at cert
  have l:val one (5*2^n+2^(n+11))=2^n*(5+2^11):=by unfold val one;rw [pow_add];ring
  have r:val three (5*2^n+2^(n+11))=2^n*(15+3*2^11):=by unfold val three;rw [pow_add];ring
  rw [l,r,div,div] at cert
  exact (by decide +kernel : T^[11] (5+2^11)≠T^[11] (15+3*2^11)) cert
#print axioms binary_lower
#print axioms final_odd
#print axioms binary_word
end CollatzConjecture.WalletBinaryScalar
