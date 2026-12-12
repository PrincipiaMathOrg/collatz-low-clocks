import Collatz.Community.Ledger.SparseReversePaid
namespace CollatzConjecture.SparseReverseClock

open Function SparseReverseBlocks Row314ReverseTernary SparseReverseObstruction
set_option maxHeartbeats 900000
set_option maxRecDepth 25000

def orbit (e : ℕ) := 2*3^(e+3)
def limit (e : ℕ) := e+2*orbit e+44
def clocks (e : ℕ) := 3*orbit e+44

theorem rotation (e : ℕ) : 2^(2*3^e) ≡ 1 [MOD 3^(e+1)] := by
  suffices h : ∃ w : ℕ, 2^(2*3^e)=1+3^(e+1)*w by
    obtain ⟨w,eq⟩:=h
    unfold Nat.ModEq;rw [eq,Nat.add_mul_mod_self_left]
  induction e with
  | zero => exact ⟨1,rfl⟩
  | succ e ih =>
    obtain ⟨w,eq⟩:=ih
    refine ⟨w+3^(e+1)*w^2+3^(2*e+1)*w^3,?_⟩
    rw [pow_succ (3:ℕ) e,←Nat.mul_assoc,pow_mul,eq,
      show 2*e+1=e+e+1 by omega,pow_succ (3:ℕ) (e+1),
      pow_succ (3:ℕ) (e+e),pow_add,pow_succ];ring

theorem turn {x : ℕ} (unit : ¬3∣x) (e : ℕ) :
    ∃ p<orbit e, 3^(e+4) ∣ 2^p*x+1 := by
  obtain ⟨t,ht⟩:=rotate unit (e+3)
  let m:=orbit e
  have mp : 0 < m := by unfold m orbit;positivity
  have red : 2^t ≡ 2^(t%m) [MOD 3^(e+4)] := by
    have h : 2^m ≡ 1 [MOD 3^(e+4)] := rotation (e+3)
    have a:= (h.pow (t/m)).mul_left (2^(t%m))
    rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at a
    exact a
  refine ⟨t%m,Nat.mod_lt _ mp,?_⟩
  exact (((red.mul_right x).add_right 1).dvd_iff (dvd_refl _)).mp ht

theorem low {N k : ℕ} (fit : Fits N k) :
    0<shortcutStep^[81] (buyer k) ∧ 196609*shortcutStep^[81] (buyer k)<buyer k := by
  have dt : 2^77 ∣ 17+243*k :=
    (Nat.pow_dvd_pow 2 (show 77≤4*N+100 by omega)).trans fit.1
  have ct : 17+243*k ≡ 17+243*133081340225067203388437 [MOD 2^77] :=
    (Nat.modEq_zero_iff_dvd.mpr dt).trans (by decide +kernel)
  have cop : Nat.Coprime (2^77) 243 := by decide +kernel
  have km : k%2^77=133081340225067203388437 :=
    Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' 17 ct)
  let j:=k/2^77
  have ks : k=133081340225067203388437+2^77*j := by
    have h:=Nat.mod_add_div k (2^77);rw [km] at h;exact h.symm
  have form : buyer k=19163712992409677287934938+2^81*(9*j) := by
    unfold buyer;rw [ks];ring
  rw [form,shortcutIterate_add_pow,
    show shortcutStep^[81] 19163712992409677287934938=96360755860673435683 by decide +kernel,
    show shortcutSlope 81 19163712992409677287934938=3^40 by decide +kernel]
  clear ct km dt ks fit;omega

def depth (p : ℕ) := 2*(p+22)

theorem margin (p : ℕ) : (9*196609)*2^(p+1)*2^depth p < 3^depth p := by
  have cap : 9*196609*2^(p+1) < 2^(p+22) := by
    rw [pow_add,pow_add,Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  calc
    _ < 2^(p+22)*2^depth p := Nat.mul_lt_mul_of_pos_right cap (by positivity)
    _ = 8^(p+22) := by unfold depth;rw [pow_mul,←mul_pow];rfl
    _ ≤ 3^depth p := by unfold depth;rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _

theorem high {k p : ℕ} (phase : 3^depth p ∣ 2^p*(9*buyer k-1)+1) :
    ∃ y, 0<y ∧ 196609*y<buyer k ∧ shortcutStep^[p+depth p] y=9*buyer k-1 := by
  let x:=9*buyer k-1
  have xp : 0<x := by unfold x buyer;omega
  obtain ⟨u,hu⟩:=phase
  have up : 0<u := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hu;omega)
  let d:=depth p
  have dp : 0<d := by unfold d depth;omega
  have great : 1 < 2^d*u :=
    (Nat.one_lt_pow dp.ne' (by decide : 1< (2:ℕ))).trans_le (Nat.le_mul_of_pos_right _ up)
  refine ⟨2^d*u-1,by omega,?_,?_⟩
  · have e : 3^d*u ≤ 2^(p+1)*x := by
      change 2^p*x+1=3^d*u at hu
      rw [←hu,pow_succ',Nat.mul_assoc]
      have pos : 0<2^p*x := by positivity
      omega
    have cash : 9*196609*(2^d*u)<x := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
      calc
        _ = 9*196609*2^d*(3^d*u) := by ring
        _ ≤ 9*196609*2^d*(2^(p+1)*x) := Nat.mul_le_mul_left _ e
        _ = 9*196609*2^(p+1)*2^d*x := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right (margin p) xp
    unfold x at cash;omega
  rw [iterate_add_apply,(Row314HeavyEscape.ascent d u up).1]
  change 2^p*(9*buyer k-1)+1=3^d*u at hu
  rw [←hu,Nat.add_sub_cancel,Row314HeavyEscape.halve]

private theorem inverse_digit (p w : ℕ) :
    ∃ r<3^depth p, ∀ z : ℕ, 3^depth p ∣ w+2^(p+4)*(r+3^depth p*z) := by
  let d:=3^depth p
  have gt : 1<d := Nat.one_lt_pow (by unfold depth;omega) (by decide)
  have cop : Nat.Coprime (2^(p+4)) d := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨u,_,hu⟩:=Nat.exists_mul_mod_eq_one_of_coprime cop gt
  let r:=u*(d-w%d)%d
  have p0 : 0<d := by omega
  refine ⟨r,Nat.mod_lt _ p0,?_⟩
  intro z
  have rel : r+d*z ≡ u*(d-w%d) [MOD d] := by
    unfold Nat.ModEq r;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have eq : 2^(p+4)*u ≡ 1 [MOD d] := by unfold Nat.ModEq;rw [hu,Nat.mod_eq_of_lt gt]
  have hit:=rel.mul_left (2^(p+4))
  rw [←Nat.mul_assoc] at hit
  have h:=(hit.trans (eq.mul_right _)).add_left w
  apply (h.dvd_iff (dvd_refl _)).mpr
  rw [one_mul]
  have t:=Nat.mod_lt w p0
  have s:=Nat.mod_add_div w d
  exact ⟨w/d+1,by rw [Nat.mul_add,Nat.mul_one];omega⟩

theorem phase {a e : ℕ} (sm : a<3^e) :
    ∃ p<orbit e, ∃ A<3^(e+depth p), ∀ j : ℕ,
      let k:=A+3^(e+depth p)*j
      (∃ n, k=a+3^e*n) ∧ 3^depth p ∣ 2^p*(9*buyer k-1)+1 := by
  obtain ⟨p,hp,w,hw⟩:=turn (x:=89+1296*a) (by omega) e
  obtain ⟨r,hr,hit⟩:=inverse_digit p w
  refine ⟨p,hp,a+3^e*r,?_,?_⟩
  · calc
      _ < 3^e*(r+1) := by rw [Nat.mul_add,Nat.mul_one];omega
      _ ≤ 3^e*3^depth p := Nat.mul_le_mul_left _ hr
      _ = _ := (pow_add ..).symm
  intro j
  let n:=r+3^depth p*j
  have eq : a+3^e*r+3^(e+depth p)*j=a+3^e*n := by unfold n;rw [pow_add];ring
  dsimp only
  rw [eq]
  refine ⟨⟨n,rfl⟩,?_⟩
  rw [show 9*buyer (a+3^e*n)-1=89+1296*(a+3^e*n) by unfold buyer;omega,
      show 2^p*(89+1296*(a+3^e*n))+1=3^(e+4)*(w+2^(p+4)*n) by
        rw [pow_add] at hw
        rw [pow_add (3:ℕ),pow_add (2:ℕ)]
        linear_combination hw]
  exact dvd_mul_of_dvd_right (hit j) _

def Short (g k : ℕ) : Prop := ∃ y, 0<y ∧ 196609*y<buyer k ∧ shortcutStep^[g] y=9*buyer k-1

theorem quantitative {H a b : ℕ} (sm : a<3^b) :
    let e:=H+b
    ∃ M g, e≤M ∧ M≤limit e ∧ g≤clocks e ∧
      ∀ N≥M, ∃ k₀, ∀ j<3^(N-M), let k:=k₀+width N*3^M*j
        Prefix H a b k ∧ Fits N k ∧ Blocked H (buyer k) ∧ Short g k ∧ H<g+3 := by
  let e:=H+b
  have sm' : 3^H*a<3^e := by unfold e;rw [pow_add];exact Nat.mul_lt_mul_of_pos_left sm (by positivity)
  obtain ⟨p,hp,A,small,all⟩:=phase sm'
  let M:=e+depth p
  refine ⟨M,p+depth p,by unfold M;omega,?_,?_,?_⟩
  · change M≤limit e;unfold M limit depth;omega
  · change p+depth p≤clocks e;unfold clocks depth;omega
  intro N hn
  obtain ⟨r,hr⟩:=impose small hn
  refine ⟨A+3^M*r,?_⟩
  intro j hj
  have eq : A+3^M*r+width N*3^M*j=A+3^M*(r+width N*j) := by ring
  dsimp only
  rw [eq]
  obtain ⟨⟨n,form⟩,div⟩:=all (r+width N*j)
  have f : A+3^M*(r+width N*j)=3^H*(a+3^b*n) := by
    change A+3^M*(r+width N*j)=3^H*a+3^e*n at form
    rw [form];unfold e;rw [pow_add];ring
  have level : H≤N := by unfold M e at hn;omega
  have bad:=blocked level (by exact ⟨_,f⟩) (hr j hj)
  obtain ⟨y,yp,yc,hit⟩:=high div
  exact ⟨⟨n,f⟩,hr j hj,bad,⟨y,yp,yc,hit⟩,delay bad (by omega) hit⟩

#print axioms low
#print axioms high
#print axioms turn
#print axioms phase
#print axioms quantitative

open SparseReversePaid (member Paid)
open OneFamilyChainEndToEnd (V label_iterate)
open OneFamilyBoundedRank (Step)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)

def Mixed (B : ℕ) : Prop := 0<shortcutStep^[81] B ∧ 196609*shortcutStep^[81] B<B ∧
  ∃ y g, 0<y ∧ 196609*y<B ∧ shortcutStep^[g] y=9*B-1

theorem mix {N g k : ℕ} (fit : Fits N k) (short : Short g k) : Mixed (buyer k) := by
  obtain ⟨y,yp,fee,hit⟩:=short
  exact ⟨(low fit).1,(low fit).2,y,g,yp,fee,hit⟩

theorem transfer {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {B : ℕ} (m : Mixed B) (small : ∀ x, 0<x → 196609*x≤B → (P x ↔ P 1)) : Q P B := by
  obtain ⟨pos,cash,y,g,yp,fee,hit⟩:=m
  have hi:=label_iterate inv g y
  rw [hit] at hi
  exact (label_iterate inv 81 B).trans ((small _ pos cash.le).trans ((small _ yp fee.le).symm.trans hi))

theorem mixed_paid {B : ℕ} (mem : S B) (m : Mixed B) : Paid B := by
  intro P inv below
  apply transfer inv m
  intro x xp cash
  have price : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse
    (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) mem
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq price.symm)

theorem priced {H a b : ℕ} (sm : a<3^b) :
    let e:=H+b
    ∃ M g, e≤M ∧ M≤limit e ∧ g≤clocks e ∧
      ∀ N≥M, ∃ k₀, ∀ j<3^(N-M), let k:=k₀+width N*3^M*j
        let B:=buyer k
        Prefix H a b k ∧ Blocked H B ∧ S B ∧ Short g k ∧ H<g+3 ∧
        Mixed B ∧ Paid B ∧ ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → Step P k := by
  obtain ⟨M,g,lb,ub,gb,all⟩:=quantitative (H:=H) sm
  refine ⟨M,g,lb,ub,gb,?_⟩
  intro N hn
  obtain ⟨k₀,hit⟩:=all N hn
  refine ⟨k₀,?_⟩
  intro j hj
  obtain ⟨pre,fit,bad,short,late⟩:=hit j hj
  have m:=mix fit short
  exact ⟨pre,bad,member bad,short,late,m,mixed_paid (member bad) m,fun _ inv _ => transfer inv m⟩

def Remaining : Prop := ∀ B, 0<B → S B → ¬PairSmall 196609 B → ¬Mixed B → Paid B

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseReversePaid.collatz_iff]
  constructor
  · exact fun h B pos mem np _ => h B pos mem np
  intro h B pos mem np
  by_cases mix : Mixed B
  · exact mixed_paid mem mix
  exact h B pos mem np mix

#print axioms mixed_paid
#print axioms priced
#print axioms collatz_iff
end CollatzConjecture.SparseReverseClock
