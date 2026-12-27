import Mathlib.Analysis.Subadditive
import Collatz.Community.Ledger.WalletCriticalDualPorts
namespace CollatzConjecture.WalletTerminalBlocks
open Finset
local notation "T" => shortcutStep
local notation "L" => shortcutSlope
def Unique (m:ℕ) (A:Finset ℕ):Prop:=∀x y:ℕ,x%2^m∈A→y%2^m∈A→T^[m] x=T^[m] y→x=y
def admiss (m n:ℕ) (A B:Finset ℕ) (v:ℕ):Prop:=v%2^m∈A ∧ (T^[m] v)%2^n∈B
noncomputable section
open scoped Classical
def prod (m n:ℕ) (A B:Finset ℕ):=(range (2^(m+n))).filter (admiss m n A B)
theorem lift (m x:ℕ):T^[m] x=T^[m] (x%2^m)+L m (x%2^m)*(x/2^m):=by
  have eq:=shortcutIterate_add_pow m (x%2^m) (x/2^m);rwa [Nat.mod_add_div] at eq
theorem suffix {m:ℕ} {A:Finset ℕ} (licensed:∀r∈A,∀s∈A,∀y:ℕ,y%L m r=T^[m] r → y%L m s=T^[m] s → r=s):Unique m A:=by
  intro x y hx hy same
  have mod_ (u:ℕ):(T^[m] u)%L m (u%2^m)=T^[m] (u%2^m):=by
    rw [lift m u,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    exact (shortcutIterate_lt_slope_mul_iff m _ 1).mpr (by simpa using Nat.mod_lt u (Nat.two_pow_pos m)) |>.trans_eq (Nat.mul_one _)
  have r:=licensed _ hx _ hy _ (mod_ x) (same ▸ mod_ y)
  have eq:=same;rw [lift m x,lift m y,r] at eq
  have pos:0<L m (y%2^m):=by rw [shortcutSlope_eq_three_pow];positivity
  have dv:=Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  calc
    _=x%2^m+2^m*(x/2^m):=(Nat.mod_add_div ..).symm
    _=y:=by rw [r,dv,Nat.mod_add_div]
theorem read {m n:ℕ} {A B:Finset ℕ} (v:ℕ) (hit:v%2^(m+n)∈prod m n A B):admiss m n A B v:=by
  obtain ⟨_,a,b⟩:=mem_filter.mp hit
  let r:=v%2^(m+n);let k:=v/2^(m+n)
  have eq:r+2^(m+n)*k=v:=Nat.mod_add_div .. 
  have form:r+2^m*(2^n*k)=v:=by rw [←Nat.mul_assoc,←pow_add];exact eq
  have lv:=shortcutIterate_add_pow m r (2^n*k)
  rw [form] at lv
  constructor
  · rw [←form,Nat.add_mul_mod_self_left];exact a
  · rw [lv,show L m r*(2^n*k)=2^n*(L m r*k) by ring,Nat.add_mul_mod_self_left];exact b
theorem unique_prod {m n:ℕ} {A B:Finset ℕ} (ua:Unique m A) (ub:Unique n B):Unique (m+n) (prod m n A B):=by
  intro x y a b eq
  obtain ⟨ax,bx⟩:=read _ a;obtain ⟨ay,by_⟩:=read _ b
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply] at eq
  exact ua x y ax ay (ub _ _ bx by_ eq)
theorem lift_phase (m n r s:ℕ) (sb:s<2^n):∃k<2^n,(T^[m] (r+2^m*k))%2^n=s:=by
  let F (i:Fin (2^n)):Fin (2^n):=⟨(T^[m] (r+2^m*i.val))%2^n,Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  have inj:Function.Injective F:=by
    intro i j eq
    have ee:=congrArg Fin.val eq
    change Nat.ModEq (2^n) (T^[m] (r+2^m*i.val)) (T^[m] (r+2^m*j.val)) at ee
    rw [shortcutIterate_add_pow,shortcutIterate_add_pow] at ee
    have cp:Nat.Coprime (2^n) (L m r):=by rw [shortcutSlope_eq_three_pow];exact ((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
    have cancel:=Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_left_cancel' _ ee)
    apply Fin.ext;change i.val%2^n=j.val%2^n at cancel;simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using cancel
  obtain ⟨k,hit⟩:=Finite.surjective_of_injective inj (⟨s,sb⟩:Fin (2^n))
  exact ⟨k.val,k.isLt,congrArg Fin.val hit⟩
theorem capacity (m n:ℕ) (A B:Finset ℕ) (sa:∀a∈A,a<2^m) (sb:∀b∈B,b<2^n):
    A.card*B.card≤(prod m n A B).card:=by
  let k (a b:ℕ):ℕ:=if h:b<2^n then (lift_phase m n a b h).choose else 0
  have props (a b:ℕ) (h:b<2^n):k a b<2^n ∧ (T^[m] (a+2^m*k a b))%2^n=b:=by
    simpa only [k,dif_pos h] using (lift_phase m n a b h).choose_spec
  rw [←card_product];apply card_le_card_of_injOn (fun pair:ℕ×ℕ=>pair.1+2^m*k pair.1 pair.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩:=mem_product.mp h;obtain ⟨kb,match_⟩:=props a b (sb b hb)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,?_,?_⟩
    · rw [pow_add];have t:=Nat.mul_le_mul_left (2^m) (show k a b+1≤2^n by omega)
      rw [Nat.mul_add,Nat.mul_one] at t;have:=sa a ha;dsimp;omega
    · dsimp;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (sa a ha)];exact ha
    · change (T^[m] (a+2^m*k a b))%2^n∈B;rw [match_];exact hb
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' eq
    obtain ⟨ha,hb⟩:=mem_product.mp h;obtain ⟨hc,hd⟩:=mem_product.mp h'
    have l:=congrArg (·%2^m) eq
    dsimp at l;rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (sa a ha),Nat.mod_eq_of_lt (sa c hc)] at l
    have r:=congrArg (fun z=>(T^[m] z)%2^n) eq
    change (T^[m] (a+2^m*k a b))%2^n=(T^[m] (c+2^m*k c d))%2^n at r
    rw [(props a b (sb b hb)).2,(props c d (sb d hd)).2] at r
    exact Prod.ext l r
#print axioms capacity
#print axioms unique_prod
#print axioms suffix
end
end CollatzConjecture.WalletTerminalBlocks

namespace CollatzConjecture.WalletEndpointCapacity
open WalletTerminalBlocks (Unique unique_prod suffix)
open Finset
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
noncomputable section
open scoped Classical
def E (m:ℕ):=(range (2^m)).image (T^[m])
def menus (m:ℕ):=((range (2^m)).powerset).filter (Unique m)
def B (m:ℕ):=(menus m).sup card
theorem pack {m:ℕ} {A:Finset ℕ} (range_:∀a∈A,a<2^m) (un:Unique m A):A.card≤B m:=
  le_sup (mem_filter.mpr ⟨mem_powerset.mpr (fun a ha=>mem_range.mpr (range_ a ha)),un⟩)
private theorem achieve (m:ℕ):∃A∈menus m,A.card=B m:=by
  have ok:(∅:Finset ℕ)∈menus m:=by simp [menus,WalletTerminalBlocks.Unique]
  obtain ⟨a,ha,top⟩:=Finset.exists_max_image (menus m) card ⟨_,ok⟩
  exact ⟨a,ha,Nat.le_antisymm (le_sup ha) (Finset.sup_le top)⟩
theorem lower (m:ℕ):B m≤(E m).card:=by
  obtain ⟨A,am,eq⟩:=achieve m;rw [←eq]
  obtain ⟨ar,au⟩:=mem_filter.mp am
  have sub:=mem_powerset.mp ar
  apply card_le_card_of_injOn (T^[m])
  · intro x h;exact mem_image.mpr ⟨x,sub h,rfl⟩
  · intro x a y b same;change x∈A at a;change y∈A at b
    exact au _ _ (by simpa only [Nat.mod_eq_of_lt (mem_range.mp (sub a))] using a) (by simpa only [Nat.mod_eq_of_lt (mem_range.mp (sub b))] using b) same
theorem mul (m n:ℕ):B m*B n≤B (m+n):=by
  obtain ⟨A,am,e⟩:=achieve m;obtain ⟨D,dm,f⟩:=achieve n
  obtain ⟨ar,au⟩:=mem_filter.mp am;obtain ⟨dr,du⟩:=mem_filter.mp dm
  rw [←e,←f]
  exact (WalletTerminalBlocks.capacity m n A D (fun _ h=>mem_range.mp (mem_powerset.mp ar h)) (fun _ h=>mem_range.mp (mem_powerset.mp dr h))).trans
    (pack (fun _ h=>mem_range.mp (mem_filter.mp h).1) (unique_prod au du))
def slice (m h:ℕ):=((range (2^m)).filter (fun x=>O m x=h)).image (T^[m])
theorem one_level (m h:ℕ):(slice m h).card≤B m:=by
  let rep (y:ℕ):ℕ:=if g:y∈slice m h then (mem_image.mp g).choose else 0
  have facts {y:ℕ} (g:y∈slice m h):rep y<2^m ∧ O m (rep y)=h ∧ T^[m] (rep y)=y:=by
    have v:=(mem_image.mp g).choose_spec
    rw [show rep y=(mem_image.mp g).choose by simp [rep,g]]
    exact ⟨mem_range.mp (mem_filter.mp v.1).1,(mem_filter.mp v.1).2,v.2⟩
  let A:=(slice m h).image rep
  have card:(slice m h).card=A.card:=by
    symm;apply card_image_of_injOn
    intro x hx y hy eq;exact (facts hx).2.2.symm.trans ((congrArg (T^[m]) eq).trans (facts hy).2.2)
  rw [card];apply pack
  · intro a g;obtain ⟨y,gm,rfl⟩:=mem_image.mp g;exact (facts gm).1
  · apply suffix;intro a am b bm y rs rt
    obtain ⟨v,vm,rfl⟩:=mem_image.mp am
    obtain ⟨u,um,rfl⟩:=mem_image.mp bm
    rw [shortcutSlope_eq_three_pow,(facts vm).2.1,(facts vm).2.2] at rs
    rw [shortcutSlope_eq_three_pow,(facts um).2.1,(facts um).2.2] at rt
    exact congrArg rep (rs.symm.trans rt)
theorem upper (m:ℕ):(E m).card≤(m+1)*B m:=by
  have sub:E m⊆(range (m+1)).biUnion (slice m):=by
    intro y mem;obtain ⟨x,xm,rfl⟩:=mem_image.mp mem
    exact mem_biUnion.mpr ⟨O m x,mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le ..)),mem_image.mpr ⟨x,mem_filter.mpr ⟨xm,rfl⟩,rfl⟩⟩
  apply (card_le_card sub).trans (card_biUnion_le.trans _)
  calc
    _≤∑_i∈range (m+1),B m:=sum_le_sum (fun i _=>one_level m i)
    _=_:=by simp
#print axioms lower
#print axioms mul
#print axioms upper
end
end CollatzConjecture.WalletEndpointCapacity

namespace CollatzConjecture.WalletImageEntropy
open WalletEndpointCapacity (E B)
open Filter Set
open scoped Topology
noncomputable section
theorem bp (n:ℕ):0<B n:=by
  have num:1≤B n:=by
    calc
      _=({0}:Finset ℕ).card:=by simp
      _≤B n:=by
        apply WalletEndpointCapacity.pack
        · intro a m;simp only [Finset.mem_singleton] at m;subst a;positivity
        · apply WalletTerminalBlocks.suffix;intro r a s b _ _ _;simp_all
  omega
theorem plain (n:ℕ):B n≤2^n:=(WalletEndpointCapacity.lower n).trans (Finset.card_image_le.trans (Finset.card_range _).le)
def f (n:ℕ):ℝ:=-Real.log (B n)
theorem sub:Subadditive f:=by
  intro m n
  have le: (B m:ℝ)*B n≤B (m+n):=by exact_mod_cast WalletEndpointCapacity.mul m n
  have lg:=Real.log_le_log (mul_pos (Nat.cast_pos.mpr (bp _)) (Nat.cast_pos.mpr (bp _))) le
  unfold f;rw [Real.log_mul (by exact_mod_cast (bp _).ne') (by exact_mod_cast (bp _).ne')] at lg;linarith
theorem bound:BddBelow (Set.range fun n:ℕ=>f n/n):=by
  refine ⟨-Real.log 2,?_⟩;rintro _ ⟨n,rfl⟩
  by_cases z:n=0
  · subst n;simp [Real.log_nonneg (by norm_num:1≤(2:ℝ))]
  have ge:(0:ℝ)<n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  have le:(B n:ℝ)≤(2:ℝ)^n:=by exact_mod_cast plain n
  have lg:=Real.log_le_log (Nat.cast_pos.mpr (bp n)) le
  rw [Real.log_pow] at lg;apply (le_div_iff₀ ge).mpr;unfold f;linarith
def L:ℝ:=-sub.lim
theorem capacity:Tendsto (fun n:ℕ=>Real.log (B n)/n) atTop (𝓝 L):=by
  simpa only [L,f,neg_div,neg_neg] using (sub.tendsto_lim bound).neg
theorem log_error:Tendsto (fun n:ℕ=>Real.log (n+1:ℝ)/n) atTop (𝓝 0):=by
  have input:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have r:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/n) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp input
  have c:Tendsto (fun n:ℕ=>Real.log 2/(n:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop input
  have add:Tendsto (fun n:ℕ=>Real.log 2/(n:ℝ)+Real.log n/n) atTop (𝓝 0):=by simpa using c.add r
  apply squeeze_zero_norm' _ add
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have one:(1:ℝ)≤n:=by exact_mod_cast hn
  have np:(0:ℝ)<n:=by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) np.le)]
  rw [←add_div,←Real.log_mul (by norm_num) np.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) np.le
theorem endpoints:Tendsto (fun n:ℕ=>Real.log ((E n).card:ℝ)/n) atTop (𝓝 L):=by
  have tops:Tendsto (fun n:ℕ=>Real.log (n+1:ℝ)/n+Real.log (B n)/n) atTop (𝓝 L):=by simpa using log_error.add capacity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le capacity tops
  · intro n;apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Real.log_le_log (Nat.cast_pos.mpr (bp n)) (by exact_mod_cast WalletEndpointCapacity.lower n)
  · intro n;dsimp only;rw [←add_div,←Real.log_mul (by positivity) (Nat.cast_pos.mpr (bp _)).ne']
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.log_le_log (Nat.cast_pos.mpr ((bp n).trans_le (WalletEndpointCapacity.lower n)))
    exact_mod_cast WalletEndpointCapacity.upper n
set_option backward.isDefEq.respectTransparency false in
theorem certificate {m:ℕ} (mp:0 < m):Real.log (B m)/m≤L:=by
  have q:=sub.lim_le_div bound mp.ne';unfold L;unfold f at q;rw [neg_div] at q;have h:=neg_le_neg q;rw [neg_neg] at h;exact h
#print axioms endpoints
#print axioms certificate
end
end CollatzConjecture.WalletImageEntropy

namespace CollatzConjecture.WalletEndpointCode
open Finset
local notation "T" => shortcutStep
local notation "L" => shortcutSlope
def sheet:List ℕ:=[255, 239, 191, 169, 159, 127, 103, 27, 251, 235, 233, 231, 225, 167, 155, 137, 121, 111, 91, 71, 47, 41, 31, 249, 219, 199, 187, 175, 171, 161, 139, 129, 123, 107, 105, 97, 81, 73, 57, 39, 25, 9, 7, 209, 203, 201, 193, 185, 153, 135, 89, 59, 43, 33, 11, 1, 217, 65]
def ok:Bool:=sheet.all (fun a=>a<256) && sheet.all (fun a=>sheet.all fun b=>
  decide (a=b ∨ T^[8] a%Nat.gcd (L 8 a) (L 8 b) ≠ T^[8] b%Nat.gcd (L 8 a) (L 8 b)))
theorem size:sheet.toFinset.card=58:=by decide +kernel
theorem checked:ok=true:=by decide +kernel
private theorem residue {a b y:ℕ} (first:y%L 8 a=T^[8] a) (second:y%L 8 b=T^[8] b):
    T^[8] a%Nat.gcd (L 8 a) (L 8 b)=T^[8] b%Nat.gcd (L 8 a) (L 8 b):=by
  rw [←first,←second,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
theorem capacity:58≤WalletEndpointCapacity.B 8:=by
  have all:=checked
  unfold ok at all
  rw [Bool.and_eq_true] at all
  obtain ⟨range_,pairs⟩:=all
  rw [List.all_eq_true] at range_ pairs
  rw [←size];apply WalletEndpointCapacity.pack
  · intro a h
    have z:=range_ a (List.mem_toFinset.mp h)
    exact of_decide_eq_true z
  · apply WalletTerminalBlocks.suffix
    intro a am b bm y l h
    have p:=pairs a (List.mem_toFinset.mp am)
    rw [List.all_eq_true] at p
    exact (of_decide_eq_true (p b (List.mem_toFinset.mp bm))).resolve_right (not_not_intro (residue l h))
#print axioms capacity
end CollatzConjecture.WalletEndpointCode
