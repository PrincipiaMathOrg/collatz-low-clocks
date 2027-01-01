import Collatz.Community.Ledger.WalletRationalGerm
import Collatz.Community.Ledger.WalletAffineUnitChain

namespace CollatzConjecture.WalletSeparateRationalGerm
open AffineMergeChecker (Aff)
open WalletRationalGerm (Jet atQ T)
open private next_div ext_point from Collatz.Community.Ledger.WalletAffineUnitChain
local notation "S" => shortcutStep
def see (D Z : ℤ) (d : ℕ) (f : Aff) : Jet :=atQ D Z d (f.a,f.s)
def Compatible (D Z : ℤ) (d r : ℕ) : Prop :=∃ q : ℤ,Z=D*r+2^d*q
def At (D Z : ℤ) (i j : ℕ) (f g : Aff) :=
  (T D)^[i] (see D Z 0 f)=(T D)^[j] (see D Z 0 g)
def On (d r i j : ℕ) (f g : Aff) :=
  ∀ t : ℕ,S^[i] (f.eval (r+2^d*t))=S^[j] (g.eval (r+2^d*t))

theorem residue {D : ℤ} (odd : D%2=1) (Z : ℤ) (d : ℕ) :
    ∃ r<2^d,Compatible D Z d r :=by
  induction d generalizing Z with
  | zero=>exact ⟨0,by decide,Z,by simp⟩
  | succ d ih=>
    let a:ℕ:=if Z%2=0 then 0 else 1
    let q:ℤ:=(Z-D*a)/2
    have bit:a≤1:=by dsimp [a];split <;> omega
    have splitZ:Z=D*a+2*q:=by dsimp [q,a];split <;> simp <;> omega
    obtain ⟨r,small,w,eq⟩:=ih q
    refine ⟨a+2*r,by rw [pow_succ'];omega,w,?_⟩
    push_cast
    calc Z=D*a+2*q:=splitZ
         _=D*a+2*(D*r+2^d*w):=by rw [eq]
         _=_:=by ring

private theorem encode (D u : ℤ) (d r : ℕ) (f : Aff) :
    see D u d (f.at_ r (2^d))=see D (D*r+2^d*u) 0 f :=by
  apply Prod.ext
  · change D*((f.a+f.s*r:ℕ):ℤ)+((f.s*2^d:ℕ):ℤ)*u=_
    simp only [see,atQ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat];ring
  · change ((f.s*2^d:ℕ):ℚ)/2^d=(f.s:ℚ)/2^0
    push_cast;field_simp

private theorem inject {D u : ℤ} (nz : D≠0) (d : ℕ) : Function.Injective (see D u d) :=by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  have sl:(s:ℚ)/2^d=(t:ℚ)/2^d:=congrArg Prod.snd h
  have ss:s=t:=by exact_mod_cast (div_left_inj₀ (by positivity : (2:ℚ)^d≠0)).mp sl
  subst t
  have x:D*(a:ℤ)+(s:ℤ)*u=D*b+s*u:=congrArg Prod.fst h
  have eq:a=b:=by exact_mod_cast mul_left_cancel₀ nz (add_right_cancel x)
  subst b;rfl

private theorem move (D Z : ℤ) (odd : D%2=1) (d : ℕ) (f : Aff) (n : ℕ) (div : 2^n∣f.s) :
    see D Z d (Aff.step^[n] f)=(T D)^[n] (see D Z d f) :=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨ev,dv⟩:=next_div div
    have label:(f.step.a,f.step.s)=RayComponentCore.advance (f.a,f.s):=by
      rcases f with ⟨a,s⟩;dsimp only at ev
      simp only [Aff.step,RayComponentCore.advance,Prod.snd,ev,ite_true]
      split <;> dsimp <;> congr 1 <;> omega
    have first: see D Z d f.step=T D (see D Z d f) :=by
      unfold see;rw [label];exact WalletRationalGerm.advance_at _ _ odd _ _ ev
    rw [Function.iterate_succ_apply,ih _ dv,first,Function.iterate_succ_apply]

/-- Equality of signed jets at separate clocks is equivalent to the actual
ordinary contact on the entire positive parameter cylinder. -/
theorem fixed {D Z : ℤ} (odd : D%2=1) {d r i j : ℕ} (ctr : Compatible D Z d r)
    (f g : Aff) (left : 2^i∣f.s*2^d) (right : 2^j∣g.s*2^d) :
    At D Z i j f g ↔ On d r i j f g :=by
  obtain ⟨q,rfl⟩:=ctr
  let F:=f.at_ r (2^d);let G:=g.at_ r (2^d)
  have a:2^i∣F.s:=left
  have b:2^j∣G.s:=right
  have eq1:At D (D*r+2^d*q) i j f g ↔ Aff.step^[i] F=Aff.step^[j] G :=by
    unfold At
    rw [←encode D q d r f,←encode D q d r g,←move D q odd d F i a,←move D q odd d G j b]
    exact (inject (by omega : D≠0) d).eq_iff
  rw [eq1]
  constructor
  · intro eq t
    have atT:=congrArg (fun y:Aff=>y.eval t) eq
    simpa only [WalletAffineUnitChain.eval_steps F i a,WalletAffineUnitChain.eval_steps G j b,
      F,G,Aff.eval_at] using atT
  · intro all
    apply ext_point
    intro t
    rw [WalletAffineUnitChain.eval_steps F i a,WalletAffineUnitChain.eval_steps G j b]
    simpa only [F,G,Aff.eval_at] using all t

private theorem div (s n d : ℕ) (le : n≤d) : 2^n∣s*2^d :=
  dvd_mul_of_dvd_right (pow_dvd_pow _ le) s

theorem bounded {D Z : ℤ} (odd : D%2=1) (i j : ℕ) (f g : Aff) :
    At D Z i j f g ↔ ∃ r<2^(max i j),Compatible D Z (max i j) r ∧ On (max i j) r i j f g :=by
  obtain ⟨r,small,ctr⟩:=residue odd Z (max i j)
  constructor
  · intro hit;exact ⟨r,small,ctr,(fixed odd ctr f g (div _ _ _ (le_max_left ..)) (div _ _ _ (le_max_right ..))).mp hit⟩
  · rintro ⟨v,_,cv,hit⟩
    exact (fixed odd cv f g (div _ _ _ (le_max_left ..)) (div _ _ _ (le_max_right ..))).mpr hit

theorem arbitrary {D Z : ℤ} (odd : D%2=1) (i j : ℕ) (f g : Aff) :
    At D Z i j f g ↔ ∃ d r,Compatible D Z d r ∧ On d r i j f g :=by
  constructor
  · intro h;obtain ⟨r,_,c,ok⟩:=(bounded odd i j f g).mp h;exact ⟨_,r,c,ok⟩
  · rintro ⟨d,r,⟨q,e⟩,ok⟩
    let m:=max i j
    obtain ⟨v,_,u,eq⟩:=residue odd q m
    have c:Compatible D Z (d+m) (r+2^d*v):=by
      refine ⟨u,?_⟩;rw [e,eq];push_cast;ring
    apply (fixed odd c f g (div _ _ _ (by dsimp [m];omega)) (div _ _ _ (by dsimp [m];omega))).mpr
    intro t
    have sub:r+2^d*v+2^(d+m)*t=r+2^d*(v+2^m*t):=by ring
    rw [sub];exact ok _

#print axioms residue
#print axioms fixed
#print axioms bounded
#print axioms arbitrary
end CollatzConjecture.WalletSeparateRationalGerm
