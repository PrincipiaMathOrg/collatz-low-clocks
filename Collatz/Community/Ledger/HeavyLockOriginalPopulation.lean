import Collatz.Community.Ledger.HeavyLockEighteenBlocks
import Collatz.Community.Ledger.HeavyLockPurchased
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
namespace CollatzConjecture.HeavyLockExtendedRectangle
open Function HeavyLockUpperRectangle
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

private theorem growth (j n : ℕ) :
    shortcutStep^[j] n+1≤2^j*(n+1) ∧ n≤2^j*shortcutStep^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    let x:=shortcutStep^[j] n
    have h : shortcutStep x+1≤2*(x+1) ∧ x≤2*shortcutStep x := by
      by_cases ev : Even x
      · rw [shortcutStep,if_pos ev];have := Nat.even_iff.mp ev;omega
      · rw [shortcutStep,if_neg ev];omega
    rw [iterate_succ_apply',pow_succ]
    constructor
    · exact h.1.trans ((Nat.mul_le_mul_left 2 ih.1).trans_eq (by ring))
    · exact ih.2.trans ((Nat.mul_le_mul_left (2^j) h.2).trans_eq (by ring))

theorem extended {q H p : ℕ} (lock : 2^H∣940+6561*q) (span : 18*p+12 ≤ H)
    {j k : ℕ} (hj : j ≤ H+6+p) (hk : k ≤ H+6+p) :
    shortcutStep^[j] (82+576*q)≠shortcutStep^[k] (9*(82+576*q)-1) := by
  let E:=940+6561*q
  let B:=82+576*q
  let R:=9*B-1
  let J:=H+6
  have el : (0:ℕ)<E := by dsimp [E];omega
  have emax : 2^H ≤ E := Nat.le_of_dvd el lock
  have eprice : 4096*2^p ≤ E := by
    calc 4096*2^p = (2:ℕ)^(12+p) := (pow_add 2 12 p).symm
         _ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by omega)
         _ ≤ E := emax
  have ep : (940:ℚ)≤E := by exact_mod_cast (show 940 ≤ E by dsimp [E];omega)
  have pl (i : ℕ) (h : i ≤ J) : val (turn^[i] firstL) E=729*(shortcutStep^[i] B:ℕ) := by
    apply physical (g:=1) (by dsimp [B,E];push_cast;ring) (divides lock h)
  have pr (i : ℕ) (h : i ≤ J) : val (turn^[i] firstR) E=729*(shortcutStep^[i] R:ℕ) := by
    apply physical (g:=9) (by dsimp [R,B,E];rw [Nat.cast_sub (by omega : 1≤9*(82+576*q))];push_cast;ring) (divides lock h)
  have lf (i : ℕ) (h : i ≤ J) : 729*shortcutStep^[i] B≤640*E := by
    have X:=(HeavyLockEighteenBlocks.prefix_bounds i ep).1
    rw [pl i h] at X;exact_mod_cast X
  have rf (i : ℕ) (h : i ≤ J) : 300*E<729*shortcutStep^[i] R := by
    have X:=(HeavyLockEighteenBlocks.prefix_bounds i ep).2
    rw [pr i h] at X;exact_mod_cast X
  have br:=HeavyLockEighteenBlocks.edge span (by exact_mod_cast eprice : 4096*(2:ℚ)^p ≤ E)
  rw [pl J le_rfl,pr J le_rfl] at br
  have ln : 2^p*(729*shortcutStep^[J] B+729)<300*E := by exact_mod_cast br.1
  have rn : 2^p*(640*E)<729*shortcutStep^[J] R := by exact_mod_cast br.2
  have gl (i : ℕ) (h : J < i) (hi : i ≤ J+p) : 729*shortcutStep^[i] B<300*E := by
    let a:=i-J
    have adec : a+J=i := Nat.sub_add_cancel (by omega)
    have g:=(growth a (shortcutStep^[J] B)).1
    rw [←iterate_add_apply,adec] at g
    have small:=Nat.pow_le_pow_right (by decide : 0<2) (show a ≤ p by dsimp [a];omega)
    have total:=g.trans (Nat.mul_le_mul_right _ small)
    nlinarith
  have gr (i : ℕ) (h : J < i) (hi : i ≤ J+p) : 640*E<729*shortcutStep^[i] R := by
    let a:=i-J
    have adec : a+J=i := Nat.sub_add_cancel (by omega)
    have g:=(growth a (shortcutStep^[J] R)).2
    rw [←iterate_add_apply,adec] at g
    have small:=Nat.pow_le_pow_right (by decide : 0<2) (show a ≤ p by dsimp [a];omega)
    have total:=g.trans (Nat.mul_le_mul_right _ small)
    have less : 2^p*(640*E)<2^p*(729*shortcutStep^[i] R) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left less
  by_cases jl : j ≤ J
  · by_cases kl : k ≤ J
    · exact HeavyLockUpperRectangle.upper lock jl kl
    · have a:=lf j jl;have b:=gr k (by omega) hk
      change shortcutStep^[j] B≠shortcutStep^[k] R;omega
  · have a:=gl j (by omega) hj
    by_cases kl : k ≤ J
    · have b:=rf k kl;change shortcutStep^[j] B≠shortcutStep^[k] R;omega
    · have b:=gr k (by omega) hk;change shortcutStep^[j] B≠shortcutStep^[k] R;omega

#print axioms extended
end CollatzConjecture.HeavyLockExtendedRectangle
namespace CollatzConjecture.HeavyLockEveryDepth
open HeavyLockFloorBook
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
def A : ℕ := 1412977733636
def D0 : ℕ := 847288609443
private def Small (x : Plate) : Prop := 0 < x.modulus ∧ (D0*x.modulus)%2=1 ∧
  x.phase < x.modulus ∧ x.bits≤100 ∧ 2*(D0*x.modulus)<2^124 ∧ A+D0*x.phase<2^124
private instance (x : Plate) : Decidable (Small x) := by unfold Small;infer_instance
private theorem all_small : plates.all (fun x=>decide (Small x))=true := by decide +kernel

private theorem even_seed (a d n : ℕ) (unit : d%2=1) : ∃ v w, v<2^n ∧ a+d*v=2^n*w := by
  induction n with
  | zero => exact ⟨0,a,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨v,w,small,eq⟩:=ih
    by_cases even : w%2=0
    · refine ⟨v,w/2,by rw [pow_succ];omega,?_⟩
      rw [eq,pow_succ,mul_assoc,show 2*(w/2)=w by omega]
    · refine ⟨v+2^n,(w+d)/2,by rw [pow_succ];omega,?_⟩
      calc a+d*(v+2^n)=2^n*(w+d) := by rw [Nat.mul_add,←Nat.add_assoc,eq];ring
           _=2^(n+1)*((w+d)/2) := by rw [pow_succ,mul_assoc,show 2*((w+d)/2)=w+d by omega]

theorem odd_seed (a d n : ℕ) (unit : d%2=1) :
    ∃ v w, v<2^(n+1) ∧ w%2=1 ∧ a+d*v=2^n*w := by
  obtain ⟨v,w,sv,eq⟩:=even_seed a d n unit
  by_cases odd : w%2=1
  · exact ⟨v,w,by rw [pow_succ];omega,odd,eq⟩
  refine ⟨v+2^n,w+d,by rw [pow_succ];omega,by omega,?_⟩
  rw [Nat.mul_add,←Nat.add_assoc,eq];ring

def extraClocks (H : ℕ) := (H-12)/18
def population (H : ℕ) := 2^(extraClocks H-128)

theorem whole {x : Plate} (mem : x∈plates) (H : ℕ) (large : 3000 ≤ H) :
    ∃ T : ℕ→ℕ, Function.Injective T ∧
    ∀ z, z < population H →
    ∃ c, c%2=1 ∧ 940+6561*Qparam (T z)=2^H*c ∧ Hit x (T z) ∧
      (∀ i j, i ≤ max 768 (B (T z)).log2 → j ≤ max 768 (B (T z)).log2 →
        shortcutStep^[i] (B (T z))≠shortcutStep^[j] (9*B (T z)-1)) := by
  obtain ⟨pos,unit,tiny,cut,cap,base⟩:=of_decide_eq_true ((List.all_eq_true.mp all_small) _ mem)
  let n:=H-9
  let p:=extraClocks H
  let a:=A+D0*x.phase
  let d:=D0*x.modulus
  obtain ⟨v,w,sv,odd,seed⟩:=odd_seed a d n unit
  have nlarge : 124 ≤ n := by dsimp [n];omega
  have pbig : 128 ≤ p := by dsimp [p,extraClocks];omega
  have span : 18*p+12 ≤ H := by dsimp [p,extraClocks];omega
  have amax : a≤2^n := (Nat.le_of_lt base).trans (Nat.pow_le_pow_right (by decide) nlarge)
  have dpos : 0 < d := Nat.mul_pos (by decide : 0 < D0) pos
  have wb : w≤2*d := by
    have inc:=Nat.mul_lt_mul_of_pos_left sv dpos
    rw [pow_succ] at inc
    have less : 2^n*w <2^n*(1+2*d) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left less;omega
  let T:=fun z=>x.phase+x.modulus*(v+2^(n+1)*z)
  refine ⟨T,?_,?_⟩
  · intro z y eq
    dsimp [T] at eq
    have mul:=Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel mul)
  intro z hz
  let c:=w+2*d*z
  have oddc : c%2=1 := by dsimp [c];rw [show 2*d*z=2*(d*z) by ring];omega
  have cs : c<2^p := by
    have w0 : w<2^124 := Nat.lt_of_le_of_lt wb cap
    have phase : z+1≤2^(p-128) := hz
    have upper : w+2*d*z<2^124*(z+1) := by
      have mm : 2*d*z≤(2:ℕ)^124*z := Nat.mul_le_mul_right z (Nat.le_of_lt cap)
      nlinarith
    have top : (2:ℕ)^124*2^(p-128)≤2^p := by
      rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    exact upper.trans_le ((Nat.mul_le_mul_left _ phase).trans top)
  have link : E (T z)=2^n*c := by
    change A+D0*(x.phase+x.modulus*(v+2^(n+1)*z))=2^n*(w+2*d*z)
    calc
      _ = a+d*v+2^n*(2*d*z) := by dsimp [d,a];rw [pow_succ];ring
      _ = _ := by rw [seed];ring
  have raw : 940+6561*Qparam (T z)=2^H*c := by
    have nine : H=n+9 := by dsimp [n];omega
    calc
      _ = 512*E (T z) := by unfold E Qparam;omega
      _ = 2^(n+9)*c := by rw [link,pow_add];ring
      _ = 2^H*c := by rw [←nine]
  have hit : Hit x (T z) := by
    refine ⟨?_,?_⟩
    · dsimp [T];rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt tiny]
    · rw [link];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have scaled : 729*B (T z)+382=64*(940+6561*Qparam (T z)) := by unfold B Qparam;omega
  have wd : B (T z)<2^(H+p) := by
    have bnd := Nat.mul_lt_mul_of_pos_left cs (Nat.two_pow_pos H)
    rw [raw] at scaled;rw [pow_add];nlinarith
  have bp : 0 < B (T z) := by unfold B;omega
  have lk : max 768 (B (T z)).log2 ≤ H+6+p := by have :=(Nat.log2_lt (Nat.ne_of_gt bp)).mpr wd;omega
  exact ⟨c,oddc,raw,hit,fun _ _ hi hj=>HeavyLockExtendedRectangle.extended ⟨c,raw⟩ span (hi.trans lk) (hj.trans lk)⟩

#print axioms whole
end CollatzConjecture.HeavyLockEveryDepth
namespace CollatzConjecture.HeavyLockDisjointScales
open HeavyLockFloorBook HeavyLockEveryDepth
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
def wall (t : ℕ) : Prop := ∀ i j, i ≤ max 768 (B t).log2 → j ≤ max 768 (B t).log2 →
  shortcutStep^[i] (B t)≠shortcutStep^[j] (9*B t-1)

private def separated (x y : Plate) := x==y ||
  decide (x.phase%Nat.gcd x.modulus y.modulus ≠ y.phase%Nat.gcd x.modulus y.modulus)
private theorem table : plates.all (fun x=>plates.all (separated x))=true := by decide +kernel
private theorem unique {x y : Plate} (hx : x∈plates) (hy : y∈plates) {t : ℕ}
    (left : Hit x t) (right : Hit y t) : x=y := by
  have eq:= (List.all_eq_true.mp ((List.all_eq_true.mp table) _ hx)) _ hy
  rcases Bool.or_eq_true_iff.mp eq with same|out
  · exact beq_iff_eq.mp same
  have g:=Nat.gcd_dvd_left x.modulus y.modulus
  have h:=Nat.gcd_dvd_right x.modulus y.modulus
  have lhs:=Nat.mod_mod_of_dvd t g
  have rhs:=Nat.mod_mod_of_dvd t h
  rw [left.1] at lhs;rw [right.1] at rhs
  exact False.elim ((of_decide_eq_true out) (lhs.trans rhs.symm))

def atIdx (i : Fin 45) := plates[i.val]'(by rw [count];exact i.isLt)
theorem existsIdx (i : Fin 45) : atIdx i∈plates := List.getElem_mem _
private theorem idx_inj : Function.Injective atIdx := by
  intro i j eq
  have nd : plates.Nodup := by decide +kernel
  exact Fin.ext (nd.getElem_inj.mp eq)

theorem every (H : ℕ) (deep : 3000 ≤ H) :
    ∃ T : Fin 45 × Fin (population H) → ℕ, Function.Injective T ∧
      ∀ v, ∃ c, c%2=1 ∧ 940+6561*Qparam (T v)=2^H*c ∧
        Hit (atIdx v.1) (T v) ∧ wall (T v) := by
  have src (i : Fin 45) : _ := HeavyLockEveryDepth.whole (existsIdx i) H deep
  choose f inj good using src
  let T:=fun v:Fin 45 × Fin (population H)=>f v.1 v.2.val
  have evidence (v : Fin 45 × Fin (population H)) :
      ∃ c, c%2=1 ∧ 940+6561*Qparam (T v)=2^H*c ∧ Hit (atIdx v.1) (T v) ∧ wall (T v) := by
    obtain ⟨c,odd,eq,hit,no⟩:=good v.1 v.2.val v.2.isLt
    exact ⟨c,odd,eq,hit,no⟩
  refine ⟨T,?_,evidence⟩
  rintro ⟨i,z⟩ ⟨j,y⟩ same
  have ui:=(evidence (i,z)).choose_spec.2.2.1
  have uj:=(evidence (j,y)).choose_spec.2.2.1
  rw [same] at ui
  have eq : i=j := idx_inj (unique (existsIdx _) (existsIdx _) ui uj)
  subst j
  exact Prod.ext rfl (Fin.ext (inj i same))

#print axioms every
end CollatzConjecture.HeavyLockDisjointScales
namespace CollatzConjecture.HeavyLockExactProportion
open HeavyLockFloorBook HeavyLockDisjointScales
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000

def U : ℕ := 2153693963075557766310747
def hits (z : ℕ) : Prop := ∃ i:Fin 45, z%(atIdx i).modulus=(atIdx i).phase
def Tickets := (i : Fin 45) × Fin (U/(atIdx i).modulus)
private def uniq (x y : Plate) := x==y ||
  decide (x.phase%Nat.gcd x.modulus y.modulus ≠ y.phase%Nat.gcd x.modulus y.modulus)
private theorem all_u : plates.all (fun x=>plates.all (uniq x))=true := by decide +kernel
private theorem nonoverlap {x y : Plate} (hx : x∈plates) (hy : y∈plates) {z : ℕ}
    (a : z%x.modulus=x.phase) (b : z%y.modulus=y.phase) : x=y := by
  rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp ((List.all_eq_true.mp all_u) _ hx)) _ hy) with same|out
  · exact beq_iff_eq.mp same
  have l:=Nat.mod_mod_of_dvd z (Nat.gcd_dvd_left x.modulus y.modulus)
  have r:=Nat.mod_mod_of_dvd z (Nat.gcd_dvd_right x.modulus y.modulus)
  rw [a] at l;rw [b] at r;exact False.elim ((of_decide_eq_true out) (l.trans r.symm))
private theorem limits (i : Fin 45) :
    0<(atIdx i).modulus ∧ (atIdx i).phase<(atIdx i).modulus ∧ (atIdx i).modulus∣U := by
  have all : plates.all (fun x=>decide (0 < x.modulus ∧ x.phase < x.modulus ∧ x.modulus∣U))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp all) _ (existsIdx i))

instance : Fintype Tickets := inferInstanceAs (Fintype (Σ i:Fin 45, Fin (U/(atIdx i).modulus)))
theorem ticket_count : Fintype.card Tickets=6971335391917 := by
  change Fintype.card (Σ i:Fin 45, Fin (U/(atIdx i).modulus))=_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel

private def target (v : Tickets) : Fin U :=
  let x:=atIdx v.1
  ⟨x.phase+x.modulus*v.2.val,by
    obtain ⟨mp,hp,div⟩:=limits v.1
    have z:=v.2.isLt
    have range:=Nat.mul_le_mul_left x.modulus (show v.2.val+1 ≤ U/x.modulus from z)
    rw [Nat.mul_div_cancel' div] at range
    change x.phase+x.modulus*v.2.val < U
    have cut : x.phase < x.modulus := hp
    rw [Nat.mul_add,Nat.mul_one] at range;omega⟩
private theorem addr (v : Tickets) : (target v).val%(atIdx v.1).modulus=(atIdx v.1).phase := by
  change ((atIdx v.1).phase+(atIdx v.1).modulus*v.2.val)%(atIdx v.1).modulus=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limits _).2.1]
private theorem target_inj : Function.Injective target := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have left:=addr (⟨i,a⟩:Tickets)
  have right:=addr (⟨j,b⟩:Tickets)
  rw [eq] at left
  have same:=nonoverlap (existsIdx i) (existsIdx j) left right
  have nd : plates.Nodup := by decide +kernel
  have ij : i=j := Fin.ext (nd.getElem_inj.mp same)
  subst j
  have equal:=congrArg Fin.val eq
  change (atIdx i).phase+(atIdx i).modulus*a.val=(atIdx i).phase+(atIdx i).modulus*b.val at equal
  have ab : a=b := Fin.ext (Nat.eq_of_mul_eq_mul_left (limits _).1 (Nat.add_left_cancel equal))
  subst b;rfl
private theorem represent {z : Fin U} (isHit : hits z.val) : ∃v, target v=z := by
  obtain ⟨i,hi⟩:=isHit
  let m:=(atIdx i).modulus
  obtain ⟨mp,_,d⟩:=limits i
  have size : z.val/m < U/m := by
    apply (Nat.div_lt_iff_lt_mul mp).mpr
    rw [Nat.div_mul_cancel d];exact z.isLt
  refine ⟨⟨i,⟨z.val/m,size⟩⟩,Fin.ext ?_⟩
  change (atIdx i).phase+m*(z.val/m)=z.val
  rw [←hi];exact Nat.mod_add_div _ _

private theorem stable (z : ℕ) : hits (z%U) ↔ hits z := by
  constructor <;> rintro ⟨i,h⟩ <;> refine ⟨i,?_⟩
  · simpa only [Nat.mod_mod_of_dvd _ (limits i).2.2] using h
  · simpa only [Nat.mod_mod_of_dvd _ (limits i).2.2] using h
def actual (t0 stride : ℕ) := {u : Fin U // hits (t0+stride*u.val)}
noncomputable instance (t0 stride : ℕ) : Fintype (actual t0 stride) := by
  classical
  unfold actual
  infer_instance

theorem exact_count (t0 stride : ℕ) (unit : Nat.Coprime U stride) :
    Fintype.card (actual t0 stride)=6971335391917 := by
  classical
  let f:Fin U→Fin U:=fun z=>⟨(t0+stride*z.val)%U,Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have v : t0+stride*a.val ≡ t0+stride*b.val [MOD U] := congrArg Fin.val eq
    have m:=Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_left_cancel' t0 v)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using m)
  let e:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  let g : Tickets → actual t0 stride := fun v=>
    ⟨e.symm (target v),by
      apply (stable _).mp
      have h : (f (e.symm (target v))).val=(target v).val := congrArg Fin.val (e.apply_symm_apply _)
      change hits ((f (e.symm (target v))).val);rw [h]
      exact ⟨v.1,addr v⟩⟩
  have gi : Function.Injective g := by
    intro a b eq
    have same : e.symm (target a)=e.symm (target b) := congrArg Subtype.val eq
    exact target_inj (e.symm.injective same)
  have gs : Function.Surjective g := by
    rintro ⟨z,hz⟩
    have hit : hits (f z).val := (stable _).mpr hz
    obtain ⟨v,eq⟩:=represent hit
    refine ⟨v,Subtype.ext ?_⟩
    change e.symm (target v)=z
    rw [eq];exact e.symm_apply_apply z
  exact (Fintype.card_congr (Equiv.ofBijective g ⟨gi,gs⟩)).symm.trans ticket_count

#print axioms exact_count
end CollatzConjecture.HeavyLockExactProportion
namespace CollatzConjecture.HeavyLockPaidFraction
open HeavyLockFloorBook HeavyLockEveryDepth HeavyLockDisjointScales HeavyLockExactProportion
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

def blockCount (H : ℕ) := 2^(extraClocks H-123)
def stride (H : ℕ) := 2^(H-8)
def Slot (seed H k : ℕ) := seed+stride H*(U*k)
def Physical (H t : ℕ) : Prop := ∃ c, c%2=1 ∧ 940+6561*Qparam t = 2^H*c ∧ B t<2^(H+extraClocks H) ∧
  (∀ i j, i ≤ max 768 (B t).log2 → j ≤ max 768 (B t).log2 →
    shortcutStep^[i] (B t)≠shortcutStep^[j] (9*B t-1))

private theorem low {x : Plate} (h : x∈plates) : x.bits≤100 := by
  have e : plates.all (fun x=>decide (x.bits≤100))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp e) x h)

theorem frequency (H : ℕ) (large : 3000 ≤ H) :
    ∃ seed, ∀ k, k < blockCount H →
      Fintype.card (actual (Slot seed H k) (stride H))=6971335391917 ∧
      (∀ i:Fin U, Physical H (Slot seed H k+stride H*i.val)) ∧
      (∀ i:actual (Slot seed H k) (stride H),
        ∃ x∈plates, Hit x (Slot seed H k+stride H*i.val.val)) := by
  let n:=H-9
  let p:=extraClocks H
  have span : 18*p+12 ≤ H := by dsimp [p,extraClocks];omega
  have pbig : 123 ≤ p := by dsimp [p,extraClocks];omega
  have st : stride H=2^(n+1) := congrArg (fun k:ℕ=>2^k) (by dsimp [n];omega)
  obtain ⟨seed,c0,tiny,odd,eq⟩:=HeavyLockEveryDepth.odd_seed A D0 n (by decide)
  have amax : A≤2^n := (by decide : A≤2^64).trans (Nat.pow_le_pow_right (by decide) (by dsimp [n];omega))
  have wmax : c0≤2*D0 := by
    have inc:=Nat.mul_lt_mul_of_pos_left tiny (by decide : 0 < D0)
    rw [pow_succ] at inc
    have less : 2^n*c0 <2^n*(1+2*D0) := by nlinarith
    have :=Nat.lt_of_mul_lt_mul_left less;omega
  have link (u : ℕ) : E (seed+stride H*u)=2^n*(c0+2*D0*u) := by
    change A+D0*(seed+stride H*u)=_
    rw [st,pow_succ]
    calc A+D0*(seed+(2^n*2)*u)=A+D0*seed+2^n*(2*D0*u) := by ring
         _ =_ := by rw [eq];ring
  refine ⟨seed,?_⟩
  intro k inside
  have unit : Nat.Coprime U (stride H) := (by decide : Nat.Coprime U 2).pow_right _
  refine ⟨exact_count _ _ unit,?_,?_⟩
  · intro i
    let v:=U*k+i.val
    let t:=Slot seed H k+stride H*i.val
    have address : t=seed+stride H*v := by unfold t Slot v;ring
    let c:=c0+2*D0*v
    have oddc : c%2=1 := by dsimp [c];rw [show 2*D0*v=2*(D0*v) by ring];omega
    have cap : c<2^p := by
      have x : v+1 ≤ U*(k+1) := by dsimp [v];rw [Nat.mul_add,Nat.mul_one];have := i.isLt;omega
      have aux : k+1≤2^(p-123) := inside
      have ub : U≤2^81 := by decide
      have vb : v+1≤2^81*2^(p-123) := x.trans (Nat.mul_le_mul ub aux)
      have co : c≤2*D0*(v+1) := by dsimp [c];nlinarith
      have powbound : (2:ℕ)^41*(2^81*2^(p-123))≤2^p := by
        rw [←pow_add,←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
      have csmall : 2*D0<2^41 := by decide
      exact (co.trans_lt (Nat.mul_lt_mul_of_pos_right csmall (by omega))).trans_le ((Nat.mul_le_mul_left _ vb).trans powbound)
    have eform : E t=2^n*c := by rw [address];exact link v
    have raw : 940+6561*Qparam t=2^H*c := by
      have height : n+9=H := by dsimp [n];omega
      calc _=512*E t := by unfold E Qparam;omega
           _=2^(n+9)*c := by rw [eform,pow_add];ring
           _=_ := by rw [height]
    have scaled : 729*B t+382=64*(940+6561*Qparam t) := by unfold B Qparam;omega
    have sz : B t<2^(H+p) := by
      have v:=Nat.mul_lt_mul_of_pos_left cap (Nat.two_pow_pos H)
      rw [raw] at scaled;rw [pow_add];nlinarith
    have bp : 0 < B t := by unfold B;omega
    have clk : max 768 (B t).log2 ≤ H+6+p := by have :=(Nat.log2_lt (Nat.ne_of_gt bp)).mpr sz;omega
    exact ⟨c,oddc,raw,sz,fun _ _ hi hj=>HeavyLockExtendedRectangle.extended ⟨c,raw⟩ span (hi.trans clk) (hj.trans clk)⟩
  · intro i
    obtain ⟨j,addr⟩:=i.property
    let x:=atIdx j
    have m:=existsIdx j
    let v:=U*k+i.val.val
    have co : Slot seed H k+stride H*i.val.val=seed+stride H*v := by dsimp [v];unfold Slot;ring
    refine ⟨x,m,addr,?_⟩
    rw [co,link]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show x.bits ≤ n by have :=low m;dsimp [n,x];omega)) _

#print axioms frequency
end CollatzConjecture.HeavyLockPaidFraction
namespace CollatzConjecture.HeavyLockPopulationCore
open HeavyLockFloorBook HeavyLockEveryDepth HeavyLockExactProportion HeavyLockPaidFraction
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def Tickets (seed H : ℕ) := (k:Fin (blockCount H)) × actual (Slot seed H k.val) (stride H)
noncomputable instance (seed H : ℕ) : Fintype (Tickets seed H) :=
  inferInstanceAs (Fintype (Σ k:Fin (blockCount H),actual (Slot seed H k.val) (stride H)))
def param {seed H : ℕ} (v : Tickets seed H) := Slot seed H v.1.val+stride H*v.2.val.val
private theorem distinct (seed H : ℕ) : Function.Injective (fun v:Tickets seed H=>B (param v)) := by
  rintro ⟨k,i⟩ ⟨j,u⟩ eq
  have pi : 0 < stride H := Nat.two_pow_pos _
  have peq : param (⟨k,i⟩:Tickets seed H)=param (⟨j,u⟩:Tickets seed H) := by
    change B (param (⟨k,i⟩:Tickets seed H))=B (param (⟨j,u⟩:Tickets seed H)) at eq
    unfold B Qparam at eq;omega
  change seed+stride H*(U*k.val)+stride H*i.val.val=seed+stride H*(U*j.val)+stride H*u.val.val at peq
  have fact : stride H*(U*k.val+i.val.val)=stride H*(U*j.val+u.val.val) := by
    rw [Nat.mul_add,Nat.mul_add];omega
  have same:=Nat.eq_of_mul_eq_mul_left pi fact
  have lo:=i.val.isLt
  have hi:=u.val.isLt
  have kj : k=j := by apply Fin.ext;unfold U at same lo hi;omega
  subst j
  have iu : i=u := Subtype.ext (Fin.ext (Nat.add_left_cancel same))
  subst u;rfl

theorem funded (paid : ℕ→Prop) (buy : ∀ {x t}, x∈plates → Hit x t → paid t)
    (H : ℕ) (large : 3000 ≤ H) :
    ∃ seed, Fintype.card (Tickets seed H)=blockCount H*6971335391917 ∧
      Function.Injective (fun v:Tickets seed H=>B (param v)) ∧
      ∀ v:Tickets seed H, Physical H (param v) ∧ paid (param v) := by
  obtain ⟨seed,each⟩:=frequency H large
  have rate (k:Fin (blockCount H)) : _ := (each k.val k.isLt).1
  refine ⟨seed,?_,distinct seed H,?_⟩
  · change Fintype.card (Σ k:Fin (blockCount H),actual (Slot seed H k.val) (stride H))=_
    rw [Fintype.card_sigma]
    simp only [rate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  · rintro ⟨k,i⟩
    obtain ⟨_,pure,funds⟩:=each k.val k.isLt
    obtain ⟨x,m,hit⟩:=funds i
    exact ⟨pure i.val,buy m hit⟩

theorem first_card : blockCount 3000*6971335391917=61320514596312796664692736 := by decide +kernel
#print axioms funded
end CollatzConjecture.HeavyLockPopulationCore
namespace CollatzConjecture.HeavyLockOriginalPopulation
open HeavyLockFloorBook HeavyLockEveryDepth HeavyLockExactProportion HeavyLockPaidFraction
open Row314CommonRank (parent)
open Row314CrossedFloorBatchCriterion (weight)
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

theorem actual_paid (H : ℕ) (large : 3000 ≤ H) :
    ∃ seed, Fintype.card (HeavyLockPopulationCore.Tickets seed H)=blockCount H*6971335391917 ∧
      Function.Injective (fun v:HeavyLockPopulationCore.Tickets seed H=>B (HeavyLockPopulationCore.param v)) ∧
      ∀ v:HeavyLockPopulationCore.Tickets seed H, Physical H (HeavyLockPopulationCore.param v) ∧
        ∀ h, parent h=B (HeavyLockPopulationCore.param v) → Row314PaidCrossed.PaidCrossed weight h :=
  HeavyLockPopulationCore.funded (fun t=>∀ h, parent h=B t → Row314PaidCrossed.PaidCrossed weight h)
    (fun m hit _ src=>HeavyLockPurchased.original m src hit) H large

theorem first_card : blockCount 3000*6971335391917=61320514596312796664692736 := HeavyLockPopulationCore.first_card
#print axioms actual_paid
end CollatzConjecture.HeavyLockOriginalPopulation
