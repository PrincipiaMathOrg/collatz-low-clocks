import Collatz.Community.Ledger.TriplingSparseFirstContact
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyBoundedRank

namespace CollatzConjecture.SparseTernaryWallet
open Function TriplingSparseObstruction TriplingSparseWitness
open OneFamilyChainEndToEnd (V)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def Anc (D a : ℕ) := ∃ x i : ℕ, 0<x ∧ shortcutStep^[i] x=a ∧ D*x<a

theorem labels {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {B D : ℕ} (big : 196609≤D) (bp : 0<B)
    (lo : Anc D B) (hi : Anc (9*D) (9*B-1))
    (cash : ∀ x, 0<x → 196609*x≤B → (P x ↔ P 1)) : P B ↔ P (9*B-1) := by
  have run (x i : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨x,i,xp,ex,lx⟩ := lo
  obtain ⟨y,g,yp,ey,ly⟩ := hi
  have px := cash x xp ((Nat.mul_le_mul_right x big).trans lx.le)
  rw [mul_assoc] at ly
  have py := cash y yp ((Nat.mul_le_mul_right y big).trans (by omega))
  have a := run x i
  have b := run y g
  rw [ex] at a
  rw [ey] at b
  exact a.symm.trans (px.trans (py.symm.trans b))

theorem payment {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {k D : ℕ} (big : 196609≤D)
    (lo : Anc D (10+144*k)) (hi : Anc (9*D) (9*(10+144*k)-1)) :
    OneFamilyBoundedRank.Step P k ∧
    (TriplingAgreementBelowWith V P (10+144*k) →
      TriplingOneFamilySparseRequests.Q P (10+144*k)) := by
  constructor
  · intro _ cash
    exact labels inv big (by omega) lo hi cash
  intro below
  apply labels inv big (by omega) lo hi
  intro x xp le
  apply TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp
  unfold TriplingOneFamilySparseRequests.rank
  split <;> omega

theorem halves (r a : ℕ) : shortcutStep^[r] (2^r*a)=a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply,pow_succ',mul_assoc,shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega),
      Nat.mul_div_cancel_left _ (by decide)]
    exact ih

private theorem choose (a : ℕ) (unit : a%3≠0) :
    ∃ p : ℕ, 2^(p+1) ≤ 64 ∧ 2^(p+1)*a%9=4 := by
  have h : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨1,by decide,by norm_num; omega⟩
  · exact ⟨0,by decide,by norm_num; omega⟩
  · exact ⟨5,by decide,by norm_num; omega⟩
  · exact ⟨2,by decide,by norm_num; omega⟩
  · exact ⟨3,by decide,by norm_num; omega⟩
  · exact ⟨4,by decide,by norm_num; omega⟩

private theorem growth2 (n : ℕ) : (n+2)*2^n ≤ 2*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (n*2^n)]

private theorem odd_tail (D x l : ℕ) (pos : 0<x) (deep : 2*D < l) (div : 3^l ∣ x+1) :
    Anc D x := by
  obtain ⟨v,h⟩ := div
  have vp : 0<v := by by_contra! h0; rw [show v=0 by omega,mul_zero] at h; omega
  have gt : D*2^l < 3^l := by
    have z := Nat.mul_lt_mul_of_pos_right (show 2*D<l+2 by omega) (show 0<(2:ℕ)^l by positivity)
    have w := z.trans_le (growth2 l)
    rw [mul_assoc] at w
    omega
  have pay := Nat.mul_lt_mul_of_pos_right gt vp
  rw [←h,mul_assoc] at pay
  have pos2 : 1 < 2^l*v := by
    have e := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 1≤l by omega)
    exact lt_of_lt_of_le (by decide : 1<(2:ℕ)^1) (e.trans (Nat.le_mul_of_pos_right _ vp))
  refine ⟨2^l*v-1,l,by omega,(tower l v vp).trans (by omega),?_⟩
  by_cases zero : D=0
  · simp [zero,pos]
  rw [Nat.mul_sub,Nat.mul_one]
  omega

private theorem base (D p a : ℕ) (ap : 0<a) :
    ∃ r m : ℕ, ∀ z, Anc D (a+2^p*(r+3^m*z)) := by
  let m := 2*D+1
  let b := 2^p
  let q := 3^m
  have cp : Nat.Coprime b q := ((by decide : Nat.Coprime 2 3).pow_left p).pow_right m
  let y := Nat.chineseRemainder cp (a+1) 0
  have eq : y.val%b=(a+1)%b := y.property.1
  have div : q ∣ y.val := Nat.modEq_zero_iff_dvd.mp y.property.2
  let w := y.val/b+q*(a+1)
  have le : (a+1)/b ≤ w :=
    (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left _ (show 0<q by unfold q; positivity)).trans
      (Nat.le_add_left _ _))
  refine ⟨w-(a+1)/b,m,?_⟩
  intro z
  apply odd_tail D _ m (by omega) (by unfold m; omega)
  have e : a+2^p*(w-(a+1)/b+3^m*z)+1 = y.val+q*(b*(a+1+z)) := by
    change a+b*(w-(a+1)/b+q*z)+1=_
    have ay := Nat.mod_add_div y.val b
    rw [eq] at ay
    have aa := Nat.mod_add_div (a+1) b
    have ww := congrArg (fun x => b*x) (Nat.sub_add_cancel le)
    dsimp [w] at ww ⊢
    nlinarith only [ay,aa,ww]
  rw [e]
  exact dvd_add div (dvd_mul_right _ _)

theorem progression (s p a D : ℕ) (unit : a%3≠0) :
    ∃ r m : ℕ, ∀ z, Anc D (a+2^p*3^s*(r+3^m*z)) := by
  induction s generalizing p a D with
  | zero =>
    simpa only [pow_zero,mul_one] using base D p a (by omega)
  | succ s ih =>
    obtain ⟨k,small,mod9⟩ := choose a unit
    let a' := 2^(k+1)*a/3
    have mod3 : a'%3≠0 := by unfold a'; omega
    obtain ⟨r,m,h⟩ := ih (k+1+p) a' (64*D) mod3
    refine ⟨r,m,?_⟩
    intro z
    let t := r+3^m*z
    let x := a+2^p*3^(s+1)*t
    let y := a'+2^(k+1+p)*3^s*t
    have eq : 3*y+1=2^(k+1)*x := by
      have e : 3*a'+1=2^(k+1)*a := by unfold a'; omega
      unfold x y
      rw [pow_add (2:ℕ) (k+1) p,pow_succ (3:ℕ) s]
      nlinarith only [e]
    have odd : ¬Even y := by rw [Nat.even_iff]; rw [pow_succ',mul_assoc] at eq; omega
    have step : shortcutStep y=2^k*x := by
      rw [shortcutStep,ite_eq_right odd,eq,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    obtain ⟨u,i,up,hit,price⟩ := h z
    change shortcutStep^[i] u=y at hit
    change 64*D*u<y at price
    refine ⟨u,k+1+i,up,?_,?_⟩
    · rw [iterate_add_apply,hit,iterate_succ_apply,step,halves]
    · have lim := Nat.mul_le_mul_right x small
      change D*u<x
      rw [mul_assoc] at price
      omega

abbrev buyer (k : ℕ) := 10+144*k
def Pair (D k : ℕ) := Anc D (buyer k) ∧ Anc (9*D) (9*buyer k-1)

theorem joint (D a s : ℕ) :
    ∃ r m : ℕ, ∀ z, Pair D (a+3^s*(r+3^m*z)) := by
  obtain ⟨r,m,h⟩ := progression (2+s) 4 (buyer a) D (by unfold buyer; omega)
  let k := a+3^s*r
  obtain ⟨t,l,g⟩ := progression (4+(s+m)) 4 (9*buyer k-1) (9*D) (by unfold buyer; omega)
  refine ⟨r+3^m*t,m+l,?_⟩
  intro z
  rw [show r+3^m*t+3^(m+l)*z=r+3^m*(t+3^l*z) by rw [pow_add]; ring]
  constructor
  · convert h (t+3^l*z) using 1
    unfold buyer
    rw [pow_add (3:ℕ) 2 s]
    ring
  · convert g z using 1
    unfold buyer k
    rw [pow_add (3:ℕ) 4 (s+m),pow_add (3:ℕ) s m]
    have hp : 1 ≤ 9*(10+144*(a+3^s*r)) := by omega
    rw [show 9*(10+144*(a+3^s*(r+3^m*(t+3^l*z)))) =
        9*(10+144*(a+3^s*r))+2^4*(3^4*(3^s*3^m))*(t+3^l*z) by ring]
    omega

#print axioms payment
#print axioms joint

open Function TriplingSparseSignedPrefix TriplingSparseWitness TriplingSparseObstruction
open OneFamilyChainEndToEnd (V)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The literal two contact barriers from TriplingSparseObstruction.sparse_first_contact. -/
def Blocked (H k : ℕ) : Prop :=
  let B := 10+144*k
  let v := shortcutStep^[3] (9*B-1)
  oorWitness B ∧
  (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B → shortcutStep^[i] v ≠ shortcutStep^[g] y) ∧
  (∀ c y i g : ℕ, 0<c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
    i ≤ H → g ≤ H → shortcutStep^[i] v=shortcutStep^[g] y →
    c=B ∧ y=9*B-1 ∧ g=i+3)

/-- Adapt the signed prefix argument from TriplingSparseFirstContact.
The CRT scale may now be strictly larger than the contact horizon. -/
theorem blocked {H N k : ℕ} (hn : H≤N) (prefix_mem : 3^H ∣ k)
    (div : 2^(4*N+100) ∣ 17+243*k)
    (hi : 17+243*k<2*2^(4*N+100)*3^(N+5)) : Blocked H k := by
  obtain ⟨r,rfl⟩ := prefix_mem
  let L := 4*N+100
  let k := 3^H*r
  let t := 17+3^(H+5)*r
  let B := 10+144*k
  have ht : t=17+243*k := by dsimp [t,k]; rw [pow_add]; ring
  change 2^L ∣ 17+243*k at div
  change 17+243*k < 2*2^L*3^(N+5) at hi
  rw [←ht] at div hi
  have lo : 2^L ≤ t := Nat.le_of_dvd (by omega) div
  have p10 : 2^10 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  have pH : 2^(H+2) ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  rw [pow_add] at pH
  have hp : 0<(2:ℕ)^H := by positivity
  have large : 2*2^H<t := by omega
  have strong : 1024 ≤ t := by omega
  have hk : 1 ≤ k := by omega
  have hB : 27*B+2=16*t := by dsimp [B]; omega
  have hR : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast (rfl : t=17+3^(H+5)*r)
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := by
    have e := shortcutIterate_add_pow 3 89 (162*k)
    rw [show 9*B-1=89+2^3*(162*k) by dsimp [B]; omega,e,
        show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega
  have surv := survives N k t ht div hi
  have target (i g y : ℕ) (ih : i ≤ H)
      (meet : shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g] y) :
      (2:ℤ)^i*(step^[g] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    obtain ⟨u,eu⟩ := div
    have hL : i ≤ L := by dsimp [L]; omega
    have hu : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at eu; omega
    rw [early,show 6*t-1=2^L*(6*u)-1 by rw [eu]; ring_nf,
      tower_prefix _ _ _ hL (by omega)] at meet
    rw [cast_iter,←meet]
    have pos : 0<3^i*(2^(L-i)*(6*u)) := by positivity
    have eq : 2^i*(3^i*(2^(L-i)*(6*u))-1+1)=6*t*3^i := by
      rw [Nat.sub_add_cancel pos]
      calc
        _ = 6*(2^(i+(L-i))*u)*3^i := by rw [pow_add]; ring
        _ = _ := by rw [show i+(L-i)=L by omega,←eu]
    exact_mod_cast eq
  unfold Blocked
  dsimp only
  refine ⟨?_,?_,?_⟩
  · refine ⟨k-1,by omega,?_,?_⟩
    · have e := shortcutIterate_add_pow 2 39 (144*k)
      rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
        show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
    · rwa [show 615+576*(k-1)=39+576*k by omega]
  · intro y i g ih gh cheap meet
    have h := signed_contact H i g gh B 0 t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by exact_mod_cast (show (27*B:ℤ)=16*t-2 by omega))
      (Or.inl (by exact_mod_cast cheap)) (target i g y ih meet)
    dsimp [B] at h; omega
  · intro c y i g hc cb hr arm ih gh meet
    have hg : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by rcases arm with h|h <;> omega
    have h := signed_contact H i g gh B c t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by omega)
      (Or.inr ⟨by exact_mod_cast cb,by exact_mod_cast hr,hg⟩) (target i g y ih meet)
    omega



theorem extend (H a b D : ℕ) :
    ∃ M K : ℕ, H+b≤M ∧ K<3^M ∧ ∀ w,
      (∃ n, K+3^M*w=3^H*(a+3^b*n)) ∧ Pair D (K+3^M*w) := by
  obtain ⟨r,m,h⟩ := joint D (3^H*a) (H+b)
  let K := 3^H*a+3^(H+b)*r
  let M := H+b+m+K
  have bound : K<3^M := by
    have grow (n : ℕ) : n<3^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    have e := grow M
    exact lt_of_le_of_lt (by unfold M; omega) e
  refine ⟨M,K,by unfold M; omega,bound,?_⟩
  intro w
  have eq : K+3^M*w=3^H*a+3^(H+b)*(r+3^m*(3^K*w)) := by
    unfold M K
    simp only [pow_add]
    ring
  rw [eq]
  refine ⟨⟨r+3^m*(3^K*w),?_⟩,h _⟩
  rw [pow_add]
  ring

theorem block_crt {M N K : ℕ} (mn : M≤N) (small : K<3^M) :
    ∃ k0 : ℕ, ∀ j : ℕ, j<3^(N-M) →
      let k := k0+2^(4*N+100)*3^M*j
      (∃ w, k=K+3^M*w) ∧ 2^(4*N+100) ∣ 17+243*k ∧
        17+243*k < 2*2^(4*N+100)*3^(N+5) := by
  let p := 2^(4*N+100)
  let d := 3^(M+5)
  let q := 17+243*K
  have cp : Nat.Coprime p d := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let y := Nat.chineseRemainder cp 0 q
  have yp : p ∣ y.val := Nat.modEq_zero_iff_dvd.mp y.property.1
  have lt : y.val < p*d := Nat.chineseRemainder_lt_mul cp 0 q
    (by unfold p; positivity) (by unfold d; positivity)
  have de : d=243*3^M := by unfold d; rw [pow_add]; ring
  have qd : q<d := by unfold q; omega
  have ym : y.val%d=q := (show y.val%d=q%d from y.property.2).trans (Nat.mod_eq_of_lt qd)
  have ye := Nat.mod_add_div y.val d
  rw [ym] at ye
  let k0 := K+3^M*(y.val/d)
  refine ⟨k0,?_⟩
  intro j hj
  let k := k0+p*3^M*j
  have eq : 17+243*k=y.val+p*d*j := by
    have aux (Y : ℕ) (hy : 17+243*K+d*(Y/d)=Y) :
        17+243*(K+3^M*(Y/d)+p*3^M*j)=Y+p*d*j := by
      rw [de] at hy ⊢
      nlinarith only [hy]
    exact aux y.val ye
  change (∃ w, k=K+3^M*w) ∧ p ∣ 17+243*k ∧ 17+243*k<2*p*3^(N+5)
  refine ⟨⟨y.val/d+p*j,by unfold k k0; ring⟩,?_,?_⟩
  · rw [eq]
    exact dvd_add yp ⟨d*j,by ring⟩
  · rw [eq]
    have lim := Nat.mul_le_mul_left (p*d) (show j+1≤3^(N-M) by omega)
    have ee : p*d*3^(N-M)=p*3^(N+5) := by
      unfold d
      rw [mul_assoc,←pow_add,show M+5+(N-M)=N+5 by omega]
    rw [ee,mul_add,mul_one] at lim
    rw [mul_assoc (2:ℕ) p]
    omega

def Success (H D k : ℕ) : Prop :=
  Blocked H k ∧
  (∃ x y i g : ℕ, 0<x ∧ 0<y ∧ shortcutStep^[i] x=buyer k ∧
    shortcutStep^[g] y=9*buyer k-1 ∧ D*max x y<buyer k ∧ H<g+3) ∧
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    OneFamilyBoundedRank.Step P k ∧
    (TriplingAgreementBelowWith V P (buyer k) → TriplingOneFamilySparseRequests.Q P (buyer k))

theorem blocks (H a b D : ℕ) (big : 196609≤D) :
    ∃ M : ℕ, H+b≤M ∧ ∀ N≥M, ∃ k0 : ℕ, ∀ j : ℕ, j<3^(N-M) →
      let k := k0+2^(4*N+100)*3^M*j
      (∃ n, k=3^H*(a+3^b*n)) ∧ Success H D k := by
  obtain ⟨M,K,hm,small,ext⟩ := extend H a b D
  refine ⟨M,hm,?_⟩
  intro N mn
  obtain ⟨k0,h⟩ := block_crt mn small
  refine ⟨k0,?_⟩
  intro j hj
  let k := k0+2^(4*N+100)*3^M*j
  obtain ⟨⟨w,kw⟩,div,hi⟩ := h j hj
  have good : (∃ n, k=3^H*(a+3^b*n)) ∧ Pair D k := by
    change k=K+3^M*w at kw
    rw [kw]
    exact ext w
  obtain ⟨⟨n,kn⟩,lo,up⟩ := good
  have ob : Blocked H k := blocked (N:=N) (by omega) ⟨_,kn⟩ div hi
  refine ⟨⟨n,kn⟩,ob,?_,fun P inv => payment inv big lo up⟩
  obtain ⟨x,i,xp,hit,lx⟩ := lo
  obtain ⟨y,g,yp,reach,ly⟩ := up
  rw [mul_assoc] at ly
  have yy : D*y < buyer k := by omega
  refine ⟨x,y,i,g,xp,yp,hit,reach,?_,?_⟩
  · rcases le_total x y with xy|yx
    · rwa [max_eq_right xy]
    · rwa [max_eq_left yx]
  · by_contra! short
    have cheap : 6*y ≤ buyer k := (Nat.mul_le_mul_right y (by omega : 6≤D)).trans yy.le
    apply ob.2.1 y 0 (3+g) (by omega) (by omega) cheap
    rw [iterate_zero_apply,iterate_add_apply,reach] <;> rfl

#print axioms blocks
end CollatzConjecture.SparseTernaryWallet
