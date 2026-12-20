import Collatz.Community.Ledger.WalletRoundedBlock
import Collatz.Community.Ledger.WalletRoundedRough

namespace CollatzConjecture.WalletRoundedBoundary
open WalletRoundedBlock (Align donor)
open PairedWalk (Sparse)
def buyer (c m g N x : ℕ) := 1+g*(c+m*N)+x
def gap (m g N x i : ℕ) := 1+x%(g*m)+(g*m)*(N-i)

theorem balance {i N : ℕ} (hi : i≤N) (c m g x : ℕ) :
    buyer c m g N x=g*donor c m g x i+gap m g N x i := by
  unfold buyer donor gap
  have parts : (N-i)+i=N := Nat.sub_add_cancel hi
  calc _ = 1+g*(c+m*((N-i)+i))+(x%(g*m)+(g*m)*(x/(g*m))) := by rw [parts,Nat.mod_add_div]
       _ = _ := by ring

theorem bounds {i N : ℕ} (hi : i≤N) (c m g x : ℕ) (positive : 0<g*m) :
    g*donor c m g x i<buyer c m g N x ∧ gap m g N x i≤(g*m)*(N+1) := by
  have bal:=balance hi c m g x
  have bound:=Nat.mod_lt x positive
  have monot:=Nat.mul_le_mul_left (g*m) (Nat.sub_le N i)
  unfold gap at *
  rw [Nat.mul_succ];omega

theorem maximal (c m g N x : ℕ) (positive : 0<g*m) :
    g*donor c m g x N <buyer c m g N x ∧ buyer c m g N x≤g*(donor c m g x N+m) := by
  refine ⟨(bounds (le_refl N) c m g x positive).1,?_⟩
  have bal:=balance (le_refl N) c m g x
  have small:=Nat.mod_lt x positive
  simp only [gap,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at bal
  rw [Nat.mul_add];omega

theorem sharp_sparse (c m u v N : ℕ) (cp : 0<c) (mp : 0 < m) :
    let g:=2^u*3^v
    Sparse (fun x=>¬∃h,∀i≤N,Align u h (buyer c m g N x) (donor c m g x i)) := by
  dsimp only
  apply (WalletRoundedBlock.sparse (1+(2^u*3^v)*(c+m*N)) c m u v (N+1) (by omega) cp mp).subset
  intro x bad ok
  obtain ⟨h,good⟩:=ok
  exact bad ⟨h,fun i ile=>good i (by omega)⟩

theorem strict_gain {W : ℕ→ℕ} {K : ℕ} (kp : 0<K)
    {c m g N x i : ℕ} (pos : 0<g*m) (hi : i≤N)
    (fixed : ∀ t,W (c+m*t)=K*(c+m*t)) (atB : W (buyer c m g N x)=K*buyer c m g N x) :
    g*W (donor c m g x i)<W (buyer c m g N x) := by
  have small:=(bounds hi c m g x pos).1
  rw [atB,show W (donor c m g x i)=K*donor c m g x i from fixed _,Nat.mul_left_comm g K]
  exact Nat.mul_lt_mul_of_pos_left small kp

theorem rough_cut {g c m N x i j k H : ℕ} (rough : WalletRoundedRough.Rough g)
    (pos : 0<g*m) (idx : i≤N) (jk : j≤H) (kk : k≤H)
    (hit : shortcutStep^[j] (buyer c m g N x)=shortcutStep^[k] (donor c m g x i)) :
    donor c m g x i≤((g*m)*(N+1)+2)*6^H := by
  rw [balance idx c m g x] at hit
  exact (WalletRoundedRough.lower rough jk kk hit).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (bounds idx c m g x pos).2 2))

#print axioms maximal
#print axioms sharp_sparse
#print axioms strict_gain
#print axioms rough_cut
end CollatzConjecture.WalletRoundedBoundary

namespace CollatzConjecture.WalletFiniteHorizonDensity
open PairedWalk (hits Win words fraction)
open WalletPairedWords (Arm val)
noncomputable section
open scoped Classical
def Rate (E : ℕ→Prop) (ε : ℝ) : Prop :=
  ∃ M,∀ N≥M,∀ a,(hits E a N:ℝ)≤ε*N
def Exhaust (E : ℕ→ℕ→Prop) : Prop :=
  ∀ ε : ℝ,0<ε→∃h,Rate (E h) ε
def Down (E : ℕ→ℕ→Prop) : Prop := ∀ i j,i≤j→∀x,E j x→E i x

theorem mono {E F : ℕ→Prop} {ε : ℝ} (rate : Rate E ε) (sub : ∀x,F x→E x) : Rate F ε := by
  obtain ⟨M,run⟩:=rate
  refine ⟨M,?_⟩
  intro N h a
  apply le_trans _ (run N h a)
  exact_mod_cast (show hits F a N≤hits E a N from Finset.card_le_card (by
    intro i hi;rcases Finset.mem_filter.mp hi with ⟨hi,yes⟩;exact Finset.mem_filter.mpr ⟨hi,sub _ yes⟩))

theorem sum {E F : ℕ→Prop} {ε δ : ℝ} (A : Rate E ε) (B : Rate F δ) :
    Rate (fun x=>E x∨F x) (ε+δ) := by
  obtain ⟨M,am⟩:=A
  obtain ⟨L,bm⟩:=B
  refine ⟨max M L,?_⟩
  intro N n a
  have cap : hits (fun t=>E t∨F t) a N≤hits E a N+hits F a N := by
    dsimp only [hits]
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro i hi
    have split (G : ℕ→Prop) (w : i∈(Finset.range N).filter fun t=>G (a+t)) : i∈Finset.range N∧G (a+i) := Finset.mem_filter.mp w
    rcases split (fun t=>E t∨F t) hi with ⟨ir,yes⟩
    apply Finset.mem_union.mpr
    exact yes.imp (fun he=>Finset.mem_filter.mpr ⟨ir,he⟩) (fun hf=>Finset.mem_filter.mpr ⟨ir,hf⟩)
  have rc : (hits (fun t=>E t∨F t) a N:ℝ) ≤ (hits E a N:ℝ)+hits F a N := by exact_mod_cast cap
  calc _ ≤ _ := rc
       _ ≤ ε*N+δ*N := add_le_add (am N (by omega) a) (bm N (by omega) a)
       _ = _ := by ring

theorem union {E F : ℕ→ℕ→Prop} (ed : Down E) (fd : Down F)
    (A : Exhaust E) (B : Exhaust F) : Exhaust (fun h x=>E h x∨F h x) := by
  intro ε p
  obtain ⟨i,a⟩:=A (ε/2) (by positivity)
  obtain ⟨j,b⟩:=B (ε/2) (by positivity)
  refine ⟨max i j,?_⟩
  convert mono (sum a b) (fun x hx=>Or.imp (ed i _ (le_max_left ..) x) (fd j _ (le_max_right ..) x) hx) using 1
  ring

theorem all {ι : Type*} (S : Finset ι) (E : ι→ℕ→ℕ→Prop)
    (down : ∀i∈S,Down (E i)) (each : ∀i∈S,Exhaust (E i)) :
    Exhaust (fun h x=>∃i∈S,E i h x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε ep
    refine ⟨0,0,?_⟩
    intro N _ a;simp [hits];positivity
  | @insert i S hi ih =>
    have dd : Down (fun h x=>∃i∈S,E i h x) := by
      intro a b hab x h
      obtain ⟨j,hj,hx⟩:=h
      exact ⟨j,hj,down j (by simp [hj]) a b hab x hx⟩
    have e:=union (down i (by simp)) dd (each i (by simp))
      (ih (fun j hj=>down j (by simp [hj])) (fun j hj=>each j (by simp [hj])))
    intro ε ep
    obtain ⟨h,r⟩:=e ε ep
    refine ⟨h,mono r ?_⟩
    rintro x ⟨j,hj,hx⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inl hx
    · exact Or.inr ⟨j,hj,hx⟩

theorem image {E : ℕ→ℕ→Prop} (a s : ℕ) (sp : 0<s) (A : Exhaust E) :
    Exhaust (fun h x=>∃t,E h t∧x=a+s*t) := by
  intro ε ep
  obtain ⟨h,M,run⟩:=A ε ep
  refine ⟨h,M,?_⟩
  intro N nl b
  exact (show (hits (fun x=>∃t,E h t∧x=a+s*t) b N:ℝ)≤hits (E h) ((b-a)/s) N by
    exact_mod_cast PairedWalk.image_cap (E h) a s b N sp).trans (run N nl _)

theorem compatible {p q : Arm} (comp : WalletPairedAll.Compatible p q) :
    Exhaust (fun h x=>shortcutStep^[h] (val p x)≠shortcutStep^[h] (val q x)) := by
  intro ε ep
  obtain ⟨d,hd⟩:=((PairedWalk.compatible_density comp).eventually_const_lt
    (by linarith : 1-ε/2<1)).exists
  let S:=Finset.range (2^d) \ words p q d
  have pos : 0<2^d := Nat.two_pow_pos d
  have cap : (S.card:ℝ)≤(ε/2)*(2^d:ℕ) := by
    have inc:words p q d⊆Finset.range (2^d):=Finset.filter_subset _ _
    have c:(words p q d).card≤2^d := by simpa using Finset.card_le_card inc
    dsimp [S];rw [Finset.card_sdiff_of_subset inc,Finset.card_range,Nat.cast_sub c]
    push_cast
    rw [fraction,lt_div_iff₀ (by positivity),PairedWalk.count] at hd
    linarith
  have cover (t : ℕ) (no : shortcutStep^[d] (val p t)≠shortcutStep^[d] (val q t)) :
      t%(2^d)∈S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
    intro win
    have w:=(Finset.mem_filter.mp win).2 (t/2^d)
    rw [Nat.mod_add_div] at w;exact no w
  refine ⟨d,2^d,?_⟩
  intro N hn a
  have x:=PairedWalk.residue_cap pos S cover a N
  have rc : (hits (fun t=>shortcutStep^[d] (val p t)≠shortcutStep^[d] (val q t)) a N:ℝ)≤
      (S.card:ℝ)*((N/(2^d):ℕ)+1:ℝ) := by exact_mod_cast x
  have lim : ((2^d:ℕ):ℝ)*((N/(2^d):ℕ)+1:ℝ)≤2*N := by
    exact_mod_cast (show 2^d*(N/2^d+1)≤2*N by rw [mul_add,mul_one];have:=Nat.mul_div_le N (2^d);omega)
  apply rc.trans
  nlinarith only [mul_le_mul_of_nonneg_right cap (by positivity : (0:ℝ)≤(N/2^d:ℕ)+1),
    mul_le_mul_of_nonneg_left lim ep.le]
#print axioms compatible
end
end CollatzConjecture.WalletFiniteHorizonDensity

namespace CollatzConjecture.WalletRoundedHorizon
open WalletFiniteHorizonDensity (Rate Exhaust Down)
open WalletRoundedBlock (Align donor)
open WalletRoundedBoundary (buyer)
open private extend from Collatz.Community.Ledger.WalletRoundedBlock
open PairedWalk (armAfter after_val hits)
local notation "T" => shortcutStep
noncomputable section
open scoped Classical
private theorem scalar (a b L v w m : ℕ) (mp : 0 < m) :
    Exhaust (fun h t=>T^[h+L] (a+(2^L*3^v*m)*t)≠T^[h] (b+3^w*m*t)) := by
  obtain ⟨j,s,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd mp.ne'
  have os : Odd (3^v*s) := ((by decide : Odd (3:ℕ)).pow).mul odd
  have od : Odd (3^w*s) := ((by decide : Odd (3:ℕ)).pow).mul odd
  let A:=armAfter (L+j) a (3^v*s) os
  let B:=armAfter j b (3^w*s) od
  have comp:WalletPairedAll.Compatible A B := by
    refine ⟨shortcutOddCount j b+w,shortcutOddCount (L+j) a+v,?_⟩
    dsimp [A,B,armAfter];simp only [pow_add];ring
  intro ε ep
  obtain ⟨k,rate⟩:=WalletFiniteHorizonDensity.compatible comp ε ep
  refine ⟨k+j,WalletFiniteHorizonDensity.mono rate ?_⟩
  intro t miss same
  apply miss
  change T^[k] (WalletPairedWords.val A t)=T^[k] (WalletPairedWords.val B t) at same
  rw [show WalletPairedWords.val A t=T^[L+j] (a+2^(L+j)*(3^v*s)*t) from after_val ..,
      show WalletPairedWords.val B t=T^[j] (b+2^j*(3^w*s)*t) from after_val ..,
      ←Function.iterate_add_apply,←Function.iterate_add_apply] at same
  rw [eq]
  simpa only [pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using same

private theorem falling (a b : ℕ→ℕ) (u : ℕ) :
    Down (fun h x=>T^[h+u] (a x)≠T^[h] (b x)) := by
  intro i j le x bad ok
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
  have z:=congrArg (T^[k]) ok
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at z
  apply bad
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using z

theorem pair (a b L v w m : ℕ) (ap : 0<a) (bp : 0<b) (mp : 0 < m) :
    Exhaust (fun h t=>¬Align L h (a+2^L*3^v*m*t) (b+3^w*m*t)) := by
  have joint:=WalletFiniteHorizonDensity.union (falling _ _ _) (falling _ _ _)
    (scalar a b L v w m mp) (scalar (9*a-1) (9*b-1) L v w (9*m) (by positivity))
  intro ε ep
  obtain ⟨h,r⟩:=joint ε ep
  refine ⟨h,WalletFiniteHorizonDensity.mono r ?_⟩
  intro t bad
  by_contra! yes
  have A : 9*(a+2^L*3^v*m*t)-1=9*a-1+2^L*3^v*(9*m)*t := by
    rw [Nat.mul_add,show 9*(2^L*3^v*m*t)=2^L*3^v*(9*m)*t by ring];omega
  have B : 9*(b+3^w*m*t)-1=9*b-1+3^w*(9*m)*t := by
    rw [Nat.mul_add,show 9*(3^w*m*t)=3^w*(9*m)*t by ring];omega
  apply bad
  exact ⟨yes.1,by rw [A,B];exact yes.2⟩

theorem clock (a c m u v N : ℕ) (ap : 0<a) (cp : 0<c) (mp : 0 < m) :
    Exhaust (fun h x=>¬∀i<N,Align u h (a+x) (donor c m (2^u*3^v) x i)) := by
  let S:=2^u*3^v*m
  have pos : 0<S := by dsimp [S];positivity
  let E (r i h t : ℕ):= ¬Align u h (a+r+S*t) (c+m*i+m*t)
  have down (r i : ℕ) : Down (E r i) :=
    fun _ _ le _ no yes=>no (extend le yes)
  have single (r i : ℕ) : Exhaust (E r i) := by
    simpa only [pow_zero,one_mul] using pair (a+r) (c+m*i) u v 0 m (by omega) (by omega) mp
  let F (r h t : ℕ):=∃i∈Finset.range N,E r i h t
  have all (r : ℕ) : Exhaust (F r) := WalletFiniteHorizonDensity.all _ _ (fun i _=>down r i) (fun i _=>single r i)
  let V (r h x : ℕ):=∃t,F r h t∧x=r+S*t
  have dd (r : ℕ) : Down (V r) := by
    rintro i j le x ⟨t,⟨k,mem,hk⟩,eq⟩
    exact ⟨t,⟨k,mem,down r k i j le t hk⟩,eq⟩
  have big:=WalletFiniteHorizonDensity.all (Finset.range S) V (fun r _=>dd r)
    (fun r _=>WalletFiniteHorizonDensity.image r S pos (all r))
  intro ε ep
  obtain ⟨h,rate⟩:=big ε ep
  refine ⟨h,WalletFiniteHorizonDensity.mono rate ?_⟩
  intro x bad
  push Not at bad
  obtain ⟨i,ib,bad⟩:=bad
  refine ⟨x%S,Finset.mem_range.mpr (Nat.mod_lt _ pos),x/S,⟨i,Finset.mem_range.mpr ib,?_⟩,(Nat.mod_add_div x S).symm⟩
  have B : a+x%S+S*(x/S)=a+x := by rw [Nat.add_assoc,Nat.mod_add_div]
  have D : c+m*i+m*(x/S)=donor c m (2^u*3^v) x i := by unfold donor;dsimp [S];ring
  unfold E; rwa [B,D]

theorem original_clock (c m u v N : ℕ) (cp : 0<c) (mp : 0 < m) :
    let g:=2^u*3^v
    Exhaust (fun h x=>¬∀i≤N,Align u h (buyer c m g N x) (donor c m g x i)) := by
  intro g ε ep
  obtain ⟨h,r⟩:=clock (1+g*(c+m*N)) c m u v (N+1) (by omega) cp mp ε ep
  exact ⟨h,WalletFiniteHorizonDensity.mono r (fun _ bad good=>bad (fun i hi=>good i (by omega)))⟩

#print axioms clock
#print axioms original_clock
end
end CollatzConjecture.WalletRoundedHorizon

namespace CollatzConjecture.WalletRoundedRational
open WalletFiniteHorizonDensity (Rate Exhaust Down)
open WalletRoundedBlock (Align)
open private extend from Collatz.Community.Ledger.WalletRoundedBlock
open PairedWalk (hits)
noncomputable section
open scoped Classical
def line (c m P Q A x i : ℕ) := c+m*((A+Q*x)/(P*m)+i)

theorem boundary {B c m P Q N A : ℕ} (addr : Q*B=1+P*(c+m*N)+A)
    (pos : 0<P*m) (x : ℕ) :
    P*line c m P Q A x N<Q*(B+x) ∧ Q*(B+x)≤P*(line c m P Q A x N+m) := by
  have eq : Q*(B+x)=1+P*line c m P Q A x N+(A+Q*x)%(P*m) := by
    calc _ = Q*B+Q*x := by ring
         _ = 1+P*(c+m*N)+((A+Q*x)%(P*m)+(P*m)*((A+Q*x)/(P*m))) := by rw [addr,Nat.mod_add_div];ring
         _ = _ := by unfold line;ring
  have bound:=Nat.mod_lt (A+Q*x) pos
  rw [eq,Nat.mul_add P (line c m P Q A x N) m];omega

theorem clocks (A B c m u v N : ℕ) (bp : 0<B) (cp : 0<c) (mp : 0 < m) :
    Exhaust (fun h x=>¬∀i<N,Align u h (B+x) (line c m (2^u) (3^v) A x i)) := by
  let S:=2^u*m
  have pos : 0<S := by dsimp [S];positivity
  let base (r i : ℕ):=line c m (2^u) (3^v) A r i
  have basePos (r i : ℕ) : 0<base r i := cp.trans_le (Nat.le_add_right ..)
  have unfoldLine (r n i : ℕ) :
      line c m (2^u) (3^v) A (r+S*n) i=base r i+(3^v*m)*n := by
    unfold line base line
    rw [show A+3^v*(r+S*n)=(A+3^v*r)+(3^v*n)*(2^u*m) by dsimp [S];ring,Nat.add_mul_div_right _ _ pos]
    ring
  let E (r i h t : ℕ):= ¬Align u h (B+r+S*t) (base r i+3^v*m*t)
  have down (r i : ℕ) : Down (E r i) := fun _ _ le _ no yes=>no (extend le yes)
  have single (r i : ℕ) : Exhaust (E r i) := by
    simpa only [pow_zero,Nat.mul_one] using WalletRoundedHorizon.pair (B+r) (base r i) u 0 v m (by omega) (basePos r i) mp
  let F (r h t : ℕ):=∃i∈Finset.range N,E r i h t
  have all (r : ℕ) : Exhaust (F r) := WalletFiniteHorizonDensity.all _ _ (fun i _=>down r i) (fun i _=>single r i)
  let V (r h x : ℕ):=∃t,F r h t∧x=r+S*t
  have dd (r : ℕ) : Down (V r) := by
    rintro i j le x ⟨t,⟨k,mem,hk⟩,eq⟩
    exact ⟨t,⟨k,mem,down r k i j le t hk⟩,eq⟩
  have big:=WalletFiniteHorizonDensity.all (Finset.range S) V (fun r _=>dd r)
    (fun r _=>WalletFiniteHorizonDensity.image r S pos (all r))
  intro ε ep
  obtain ⟨h,rate⟩:=big ε ep
  refine ⟨h,WalletFiniteHorizonDensity.mono rate ?_⟩
  intro x bad
  push Not at bad
  obtain ⟨i,ib,bad⟩:=bad
  refine ⟨x%S,Finset.mem_range.mpr (Nat.mod_lt _ pos),x/S,⟨i,Finset.mem_range.mpr ib,?_⟩,(Nat.mod_add_div x S).symm⟩
  have B' : B+x%S+S*(x/S)=B+x := by rw [Nat.add_assoc,Nat.mod_add_div]
  have D:=unfoldLine (x%S) (x/S) i
  rw [Nat.mod_add_div] at D
  unfold E; rwa [B',←D]
#print axioms boundary
#print axioms clocks
end
end CollatzConjecture.WalletRoundedRational

namespace CollatzConjecture.WalletRoundedRatio
open WalletFiniteHorizonDensity (Exhaust Down)
open WalletRoundedRational (line)
open private bounded gap from Collatz.Community.Ledger.WalletRoundedRough
local notation "T" => shortcutStep
def Match (i j h B D : ℕ) :=
  T^[h+i] B=T^[h+j] D ∧ T^[h+i] (9*B-1)=T^[h+j] (9*D-1)
def Incompatible (P Q : ℕ) := ∀i j a b:ℕ,2^j*3^a*P≠2^i*3^b*Q

theorem cutoff {B D P Q r i j H : ℕ} (bad : Incompatible P Q) (balance : Q*B=P*D+r)
    (ih : i≤H) (jh : j≤H) (hit : T^[i] B=T^[j] D) : D≤(r+2*Q)*6^H := by
  obtain ⟨a,e,ai,left,ec⟩:=bounded B i
  obtain ⟨b,f,bj,right,fc⟩:=bounded D j
  have eq : (2^j*3^a*P)*D+(2^j*3^a*r+Q*(2^j*e))=(2^i*3^b*Q)*D+Q*(2^i*f) := by
    calc _ = 2^j*3^a*(P*D+r)+Q*(2^j*e) := by ring
         _ = Q*2^j*(3^a*B+e) := by rw [←balance];ring
         _ = Q*2^i*(3^b*D+f) := by rw [←left,←right,hit];ring
         _ = _ := by ring
  have le (u v : ℕ) (uH : u≤H) (vH : v≤3^H) : 2^u*v≤6^H := by
    rw [show 6^H=2^H*3^H by rw [←mul_pow];rfl]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) uH) vH
  have o:=Nat.mul_le_mul_right r (le j (3^a) jh (Nat.pow_le_pow_right (by decide) (ai.trans ih)))
  have p:=Nat.mul_le_mul_left Q (le j e jh (ec.trans (Nat.pow_le_pow_right (by decide) ih)))
  have q:=Nat.mul_le_mul_left Q (le i f ih (fc.trans (Nat.pow_le_pow_right (by decide) jh)))
  have z:=gap (bad i j a b) eq
  calc D ≤ (2^j*3^a*r+Q*(2^j*e))+Q*(2^i*f) := z
       _ ≤ (6^H*r+Q*6^H)+Q*6^H := by omega
       _ = _ := by ring

private theorem grow {i j h k B D : ℕ} (le : h≤k) (hit : Match i j h B D) :
    Match i j k B D := by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le le
  have one:=congrArg (T^[v]) hit.1
  have two:=congrArg (T^[v]) hit.2
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at one two
  simpa only [Match,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using And.intro one two

private theorem fibers (a b u j v w m : ℕ) (ap : 0<a) (bp : 0<b) (mp : 0 < m) :
    Exhaust (fun h t=>¬Match u j h (a+(2^u*3^v*m)*t) (b+(2^j*3^w*m)*t)) := by
  rcases le_total j u with le|le
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
    have block:=WalletRoundedHorizon.pair a b k v w (2^j*m) ap bp (by positivity)
    intro ε ep
    obtain ⟨h,rate⟩:=block ε ep
    refine ⟨h,WalletFiniteHorizonDensity.mono rate ?_⟩
    intro t bad hit
    apply bad
    have A:=congrArg (T^[j]) hit.1
    have B:=congrArg (T^[j]) hit.2
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at A B
    simpa only [Match,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using And.intro A B
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
    have block:=WalletRoundedHorizon.pair b a k w v (2^u*m) bp ap (by positivity)
    intro ε ep
    obtain ⟨h,rate⟩:=block ε ep
    refine ⟨h,WalletFiniteHorizonDensity.mono rate ?_⟩
    intro t bad hit
    apply bad
    have A:=congrArg (T^[u]) hit.1
    have B:=congrArg (T^[u]) hit.2
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at A B
    simpa only [Match,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using And.intro A.symm B.symm

theorem spectrum (A B c m u j v w N : ℕ) (bp : 0<B) (cp : 0<c) (mp : 0 < m) :
    let P:=2^u*3^v
    let Q:=2^j*3^w
    Exhaust (fun h x=>¬∀i<N,Match u j h (B+x) (line c m P Q A x i)) := by
  intro P Q
  let S:=P*m
  have pos : 0<S := by dsimp [S,P];positivity
  let base (r i : ℕ):=line c m P Q A r i
  have bp' (r i : ℕ) : 0<base r i := cp.trans_le (Nat.le_add_right ..)
  have line' (r n i : ℕ) : line c m P Q A (r+S*n) i=base r i+Q*m*n := by
    unfold line base line
    rw [show A+Q*(r+S*n)=(A+Q*r)+(Q*n)*(P*m) by dsimp [S];ring,Nat.add_mul_div_right _ _ pos]
    ring
  let E (r i h t : ℕ):= ¬Match u j h (B+r+S*t) (base r i+Q*m*t)
  have down (r i : ℕ) : Down (E r i) := fun _ _ le _ no yes=>no (grow le yes)
  have single (r i : ℕ) : Exhaust (E r i) := fibers (B+r) (base r i) u j v w m (by omega) (bp' r i) mp
  let F (r h t : ℕ):=∃i∈Finset.range N,E r i h t
  have all (r : ℕ) : Exhaust (F r) := WalletFiniteHorizonDensity.all _ _ (fun i _=>down r i) (fun i _=>single r i)
  let V (r h x : ℕ):=∃t,F r h t∧x=r+S*t
  have dd (r : ℕ) : Down (V r) := by
    rintro i j le x ⟨t,⟨k,mem,hk⟩,eq⟩
    exact ⟨t,⟨k,mem,down r k i j le t hk⟩,eq⟩
  have big:=WalletFiniteHorizonDensity.all (Finset.range S) V (fun r _=>dd r)
    (fun r _=>WalletFiniteHorizonDensity.image r S pos (all r))
  intro ε ep
  obtain ⟨h,rate⟩:=big ε ep
  refine ⟨h,WalletFiniteHorizonDensity.mono rate ?_⟩
  intro x bad
  push Not at bad
  obtain ⟨i,ib,bad⟩:=bad
  refine ⟨x%S,Finset.mem_range.mpr (Nat.mod_lt _ pos),x/S,⟨i,Finset.mem_range.mpr ib,?_⟩,(Nat.mod_add_div x S).symm⟩
  have B' : B+x%S+S*(x/S)=B+x := by rw [Nat.add_assoc,Nat.mod_add_div]
  have D:=line' (x%S) (x/S) i
  rw [Nat.mod_add_div] at D
  unfold E; rwa [B',←D]
#print axioms spectrum
#print axioms cutoff
end CollatzConjecture.WalletRoundedRatio

namespace CollatzConjecture.WalletRoundedSubprogression
open WalletFiniteHorizonDensity (Rate Exhaust)
open PairedWalk (hits)
noncomputable section
open scoped Classical
theorem count (E : ℕ→Prop) (a s b N : ℕ) (sp : 0<s) :
    hits (fun i=>E (a+s*i)) b N ≤ hits E (a+s*b) (s*N) := by
  unfold hits
  apply Finset.card_le_card_of_injOn (fun i=>s*i)
  · intro i hi
    obtain ⟨ir,ev⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ir) sp),?_⟩
    rwa [show a+s*b+s*i=a+s*(b+i) by ring]
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left sp eq

theorem transfer {E : ℕ→ℕ→Prop} (all : Exhaust E) (a s : ℕ) (sp : 0<s) :
    Exhaust (fun h t=>E h (a+s*t)) := by
  intro ε ep
  have sr : (0:ℝ)<s := by exact_mod_cast sp
  obtain ⟨h,M,rate⟩:=all (ε/s) (div_pos ep sr)
  refine ⟨h,M,?_⟩
  intro N nl b
  have sn : M ≤ s*N := nl.trans (Nat.le_mul_of_pos_left _ sp)
  have cmp : (hits (fun i=>E h (a+s*i)) b N:ℝ)≤hits (E h) (a+s*b) (s*N) := by
    exact_mod_cast count (E h) a s b N sp
  apply cmp.trans
  have val:=rate (s*N) sn (a+s*b)
  push_cast at val
  convert val using 1
  field_simp
#print axioms transfer
end
end CollatzConjecture.WalletRoundedSubprogression

namespace CollatzConjecture.WalletRoundedCrossing
open private bounded gap from Collatz.Community.Ledger.WalletRoundedRough
open WalletRoundedRough (Rough coeff)
local notation "T" => shortcutStep
theorem cross {D g r i j H : ℕ} (dp : 0<D) (rough : Rough g) (ih : i≤H) (jh : j≤H)
    (hit : T^[i] (g*D+r)=T^[j] (9*D-1)) : D≤(r+3)*6^H := by
  obtain ⟨a,e,ai,left,ec⟩:=bounded (g*D+r) i
  obtain ⟨b,f,bj,right,fc⟩:=bounded (9*D-1) j
  have el : 2^j*(3^a*(g*D+r)+e)=2^i*(3^b*(9*D-1)+f) := by rw [←left,←right,hit];ring
  have plus : 9*D-1+1=9*D := by omega
  have eq : (2^j*3^a*g)*D+(2^j*3^a*r+2^j*e+2^i*3^b)=(2^i*3^(b+2))*D+2^i*f := by
    calc _ = 2^j*(3^a*(g*D+r)+e)+2^i*3^b := by ring
         _ = 2^i*(3^b*((9*D-1)+1)+f) := by rw [el];ring
         _ = _ := by rw [plus,pow_add];ring
  have le (u v : ℕ) (uH : u≤H) (vH : v≤3^H) : 2^u*v≤6^H := by
    rw [show 6^H=2^H*3^H by rw [←mul_pow];rfl]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) uH) vH
  have o:=le j (3^a) jh (Nat.pow_le_pow_right (by decide) (ai.trans ih))
  have p:=le j e jh (ec.trans (Nat.pow_le_pow_right (by decide) ih))
  have q:=le i f ih (fc.trans (Nat.pow_le_pow_right (by decide) jh))
  have b':=le i (3^b) ih (Nat.pow_le_pow_right (by decide) (bj.trans jh))
  have z:=gap (coeff rough i j a (b+2)) eq
  have w:=Nat.mul_le_mul_right r o
  calc D ≤ (2^j*3^a*r+2^j*e+2^i*3^b)+2^i*f := z
       _ ≤ (6^H*r+6^H+6^H)+6^H := by omega
       _ = _ := by ring
#print axioms cross
end CollatzConjecture.WalletRoundedCrossing

namespace CollatzConjecture.WalletRoundedPaid
open WalletRoundedBlock (Align donor)
open WalletRoundedBoundary (buyer)
open Row314CommonRank (Paid parent)
theorem covered {W : ℕ→ℕ} {K c m g N x i key h u : ℕ} (kp : 0<K)
    (cp : 0<c) (res : c%9=1) (step : m%9=0) (pos : 0<g*m) (idx : i≤N)
    (unit : ∀ t,W (c+m*t)=K*(c+m*t))
    (owner : W (buyer c m g N x)=K*buyer c m g N x)
    (atB : parent key=buyer c m g N x)
    (align : Align u h (buyer c m g N x) (donor c m g x i)) : Paid W key := by
  have p : 0<g := by by_contra! z;rw [show g=0 by omega,Nat.zero_mul] at pos;omega
  have cheap:=WalletRoundedBoundary.strict_gain kp pos idx unit owner
  have gain : W (donor c m g x i)≤g*W (donor c m g x i) := Nat.le_mul_of_pos_left _ p
  apply Or.inr;apply Or.inr;apply Or.inl
  rw [atB]
  refine ⟨donor c m g x i,cp.trans_le (Nat.le_add_right ..),?_,gain.trans_lt cheap,⟨h+u,h,align.1⟩,⟨h+u,h,align.2⟩⟩
  unfold donor
  rw [Nat.add_mod,Nat.mul_mod,step,res];simp
#print axioms covered
end CollatzConjecture.WalletRoundedPaid
