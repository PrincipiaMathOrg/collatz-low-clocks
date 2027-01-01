import Collatz.Community.Ledger.TriplingBareNegativeOne48
import Collatz.Community.Ledger.TowerPurchaseRows4
import Collatz.Community.Ledger.OneFamilyStepBridge
/-! Root-authored original-rank instance payment, not full-family closure.
The scalar ordinary-ancestor idea follows Matthew Hart's canonical
OriginalPositiveCenterTwoBlock / OriginalTwoDonorInterval and finding
n-64a69a948c. The new application is the literal row773/request18334
opposite branch: simultaneous ternary refinement and a longer binary odd
block preserve the original inclusive source survival horizon.

For every cutoff we produce a genuine sparse parent and an affordable
ordinary ancestor of its upper tower component, at an unbounded clock.
The lower component and ancestor are paid by the same original196609
interval. No raw scaling law, Earlier premise or changed rank is used.
This is a cofinal subset, not every parameter and not a proved share of S.
Both global Collatz obligations and the universal retained callback remain
open. The retired factor branch from OriginalPurchaseRecontraction is not
revived. All helper declarations are private. -/
namespace CollatzConjecture.OriginalLiveDonorPurchase
open private B same_trit iterate_label from Collatz.Community.Ledger.TriplingBareNegativeOne48

private def auditDrops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0<x ∧ x<n)
  | f+1, x => decide (0<x ∧ x<n) || auditDrops n f (shortcutStep x)

private theorem first_clock (l : ℕ) :
    shortcutStep^[23] (8090689471+18345885696*l)=13839310505+31381059609*l := by
  have h := shortcutIterate_add_pow 23 8090689471 (2187*l)
  rw [show shortcutStep^[23] 8090689471=13839310505 by decide,
    show shortcutSlope 23 8090689471=14348907 by decide] at h
  rw [show 8090689471+18345885696*l=8090689471+2^23*(2187*l) by omega,h]
  omega

private theorem first_prefix (l i : ℕ) (hi : i ≤ 23) :
    8090689471+18345885696*l ≤ shortcutStep^[i] (8090689471+18345885696*l) := by
  have cert : ∀ i : Fin 24,
      2^i.val*(18345885696/2^i.val)=18345885696 ∧
      8090689471 ≤ shortcutStep^[i.val] 8090689471 ∧
      18345885696 ≤ shortcutSlope i.val 8090689471*(18345885696/2^i.val) := by decide
  have c := cert ⟨i,by omega⟩
  have h := shortcutIterate_add_pow i 8090689471 ((18345885696/2^i)*l)
  have form : 8090689471+18345885696*l=8090689471+2^i*((18345885696/2^i)*l) := by
    rw [←Nat.mul_assoc,c.1]
  conv_rhs => rw [form,h]
  have bound := Nat.mul_le_mul_right l c.2.2
  nlinarith only [bound,c.2.1]

-- The accepted arbitrary-length odd-run proof, reproduced as a private helper.

private theorem odd_run (a v : ℕ) (hv : 0<v) :
    shortcutStep^[a] (2^a*v-1)=3^a*v-1 := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    have pos : 0<2^a*v := Nat.mul_pos (pow_pos (by decide) _) hv
    have first : shortcutStep (2*(2^a*v)-1)=3*(2^a*v)-1 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
      omega
    rw [Function.iterate_succ_apply,
      show 2^(a+1)*v=2*(2^a*v) by rw [pow_succ];ring,
      first,show 3*(2^a*v)=2^a*(3*v) by ring,ih (3*v) (by omega),
      show 3^a*(3*v)=3^(a+1)*v by rw [pow_succ];ring]

private theorem odd_prefix (M i q U : ℕ) (qp : 0<q) (hi : i ≤ M)
    (factor : U+1=2^M*q) : U ≤ shortcutStep^[i] U := by
  have form : U=2^i*(2^(M-i)*q)-1 := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hi]
    omega
  rw [form,odd_run i _ (by positivity)]
  apply Nat.sub_le_sub_right
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)

private theorem step_floor (n : ℕ) : n ≤ 2*shortcutStep n := by
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

private theorem iterate_floor (k n : ℕ) : n ≤ 2^k*shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,pow_succ]
    have a := step_floor n
    have b := ih (shortcutStep n)
    nlinarith only [a,b]

private theorem drops_false_of_ge (n : ℕ) : ∀ f x,
    (∀ i,i ≤ f → n ≤ shortcutStep^[i] x) → auditDrops n f x=false
  | 0,x,h => by
    have v := h 0 (by omega)
    simp only [Function.iterate_zero_apply] at v
    simp [auditDrops,show ¬x<n by omega]
  | f+1,x,h => by
    have v := h 0 (by omega)
    simp only [Function.iterate_zero_apply] at v
    have head : decide (0<x ∧ x<n)=false := by simp [show ¬x<n by omega]
    simp only [auditDrops,head,Bool.false_or]
    apply drops_false_of_ge n f (shortcutStep x)
    intro i hi
    simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)

private theorem refined_growth (n : ℕ) : 2^(6*n+46) ≤ 3^(4*n+32) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 6*(n+1)+46=(6*n+46)+6 by omega,
      show 4*(n+1)+32=(4*n+32)+4 by omega,
      pow_add (2:ℕ) (6*n+46) 6,pow_add (3:ℕ) (4*n+32) 4]
    norm_num
    omega

private theorem live_with_ternary_refinement (n l q : ℕ) (hl : l<2^(6*n+33))
    (factor : 13839310505+31381059609*l+1=2^(4*n+32)*q) :
    auditDrops (8090689471+18345885696*l)
      (Nat.size (8090689471+18345885696*l)) (8090689471+18345885696*l)=false := by
  let M := 4*n+32
  have factor : 13839310505+31381059609*l+1=2^M*q := factor
  have hl : l<2^(M+2*n+1) := by
    rw [show M+2*n+1=6*n+33 by dsimp [M];omega]
    exact hl
  let X := 8090689471+18345885696*l
  let U := 13839310505+31381059609*l
  have qp : 0<q := by
    by_contra bad
    have hq : q=0 := by omega
    rw [hq,Nat.mul_zero] at factor
    omega
  have ux : X ≤ U := by dsimp [X,U];omega
  have form : U=2^M*q-1 := by dsimp [U];omega
  have clock := first_clock l
  change shortcutStep^[23] X=U at clock
  have run : shortcutStep^[M] U=3^M*q-1 := by rw [form,odd_run M q qp]
  have growth : 2^(M+2*n+14) ≤ 3^M := by
    change 2^(4*n+32+2*n+14) ≤ 3^(4*n+32)
    rw [show 4*n+32+2*n+14=6*n+46 by omega]
    exact refined_growth n
  have scale : 2^(2*n+14)*(U+1) ≤ 3^M*q := by
    have g := Nat.mul_le_mul_right q growth
    rw [show M+2*n+14=M+(2*n+14) by omega,
      pow_add (2:ℕ) M (2*n+14)] at g
    change U+1=2^M*q at factor
    rw [factor]
    nlinarith only [g]
  have reserve : 2^(2*n+13)*X ≤ shortcutStep^[M] U := by
    rw [run]
    have step : 2^(2*n+14)=2*2^(2*n+13) := by
      rw [show 2*n+14=(2*n+13)+1 by omega,pow_succ];ring
    rw [step] at scale
    have pp : 0<(2:ℕ)^(2*n+13) := by positivity
    have mul := Nat.mul_le_mul_left (2^(2*n+13)) ux
    have strict : 2^(2*n+13)*X < 3^M*q := by
      nlinarith only [scale,mul,pp]
    omega
  have horizon : Nat.size X ≤ M+2*n+36 := by
    apply Nat.size_le.mpr
    have powpos : 0<2^(M+2*n) := by positivity
    rw [pow_succ] at hl
    rw [pow_add]
    norm_num
    dsimp [X]
    omega
  change auditDrops X (Nat.size X) X=false
  apply drops_false_of_ge
  intro i hi
  by_cases early : i ≤ 23
  · exact first_prefix l i early
  by_cases middle : i ≤ 23+M
  · have e : i=(i-23)+23 := by omega
    rw [e,Function.iterate_add_apply,clock]
    exact ux.trans (odd_prefix M (i-23) q U qp (by omega) factor)
  · let k := i-(23+M)
    have hk : k ≤ 2*n+13 := by dsimp [k];omega
    have e : i=k+(M+23) := by dsimp [k];omega
    rw [e,Function.iterate_add_apply,Function.iterate_add_apply,clock]
    have lower := iterate_floor k (shortcutStep^[M] U)
    have cap : 2^k ≤ 2^(2*n+13) := Nat.pow_le_pow_right (by decide) hk
    have paid := (Nat.mul_le_mul_right X cap).trans (reserve.trans lower)
    exact Nat.le_of_mul_le_mul_left paid (by positivity)

private theorem fixed_even_clock : ∃ m a : ℕ, 2^m*13839310505+1=3^22*a := by
  obtain ⟨i,b,h⟩ := same_trit 21 13839310505 (3^22-1) (by decide) (by decide)
  refine ⟨62*i,b+1,?_⟩
  change ((2:ℕ)^62)^i*13839310505=(3^22-1)+3^22*b at h
  rw [←pow_mul] at h
  generalize (2:ℕ)^(62*i)=x at h ⊢
  calc
    x*13839310505+1=((3^22-1)+3^22*b)+1 := congrArg (fun z : ℕ => z+1) h
    _ =3^22*(b+1) := by norm_num;ring

private theorem solve_residue (a b p : ℕ) (pp : 1<p) (cop : Nat.Coprime b p) :
    ∃ r : ℕ, r<p ∧ p∣a+b*r := by
  obtain ⟨i,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop pp
  let n := p-a%p
  let r := (n*i)%p
  have rem : a%p<p := Nat.mod_lt a (by omega)
  have rp : r<p := Nat.mod_lt _ (by omega)
  have il : Nat.ModEq p (b*i) 1 := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt pp] using hi
  have residue : Nat.ModEq p r (n*i) := Nat.mod_modEq _ _
  have prod : Nat.ModEq p (b*r) n := by
    apply (residue.mul_left b).trans
    rw [show b*(n*i)=n*(b*i) by ring]
    simpa using il.mul_left n
  have total : (a+n)%p=0 := by
    have div := Nat.mod_add_div a p
    have cancel : a%p+n=p := by dsimp [n];omega
    have eq : a+n=p*(a/p+1) := by nlinarith only [div,cancel]
    rw [eq]
    simp
  have eqmod : (a+b*r)%p=0 := by
    have h := prod.add_left a
    change (a+b*r)%p=(a+n)%p at h
    exact h.trans total
  exact ⟨r,rp,Nat.dvd_of_mod_eq_zero eqmod⟩

private theorem simultaneous_addresses (m a n M : ℕ)
    (base : 2^m*13839310505+1=3^22*a) (hn : 32 ≤ n) (hM : 1 ≤ M) :
    ∃ l q v : ℕ, 2^M ≤ l ∧ l<2^(M+2*n+1) ∧
      13839310505+31381059609*l+1=2^M*q ∧
      2^m*(13839310505+31381059609*l)+1=3^n*v := by
  let p := 2^M
  let t := 3^(n-22)
  have pp : 1<p := Nat.one_lt_pow (by omega) (by decide)
  have tp : 1<t := Nat.one_lt_pow (by omega) (by decide)
  have firstcop : Nat.Coprime 31381059609 p :=
    (show Nat.Coprime 31381059609 2 by decide).pow_right M
  obtain ⟨l0,l0p,q,hq⟩ := solve_residue 13839310506 31381059609 p pp firstcop
  have secondcop : Nat.Coprime (2^m*p) t := by
    dsimp [p,t]
    rw [←pow_add]
    exact ((show Nat.Coprime 2 3 by decide).pow_left (m+M)).pow_right (n-22)
  obtain ⟨r,rt,v,hv⟩ := solve_residue (a+2^m*l0) (2^m*p) t tp secondcop
  let l := p*t+l0+p*r
  have lp : p ≤ l := by dsimp [l];nlinarith only [tp]
  have bound : l<2*p*t := by
    dsimp [l]
    have mul := Nat.mul_le_mul_left p (show r+1 ≤ t by omega)
    nlinarith only [mul,l0p]
  have tbound : t ≤ 2^(2*n) := by
    calc
      t ≤ 4^(n-22) := Nat.pow_le_pow_left (by decide) _
      _ ≤ 4^n := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^(2*n) := by rw [pow_mul];norm_num
  have upper : l<2^(M+2*n+1) := by
    have mul := Nat.mul_le_mul_left (2*p) tbound
    have eq : 2*p*2^(2*n)=2^(M+2*n+1) := by
      dsimp [p]
      rw [pow_succ,pow_add (2:ℕ) M (2*n)]
      ring
    exact bound.trans_le (mul.trans_eq eq)
  have lower_factor : 13839310505+31381059609*l+1=
      p*(q+31381059609*(t+r)) := by
    dsimp [l]
    nlinarith only [hq]
  have total : a+2^m*l=t*(v+2^m*p) := by
    dsimp [l]
    nlinarith only [hv]
  have powers : 3^22*t=(3:ℕ)^n := by
    change (3:ℕ)^22*3^(n-22)=3^n
    rw [←pow_add,show 22+(n-22)=n by omega]
  have numerator : 2^m*(13839310505+31381059609*l)+1=
      3^22*(a+2^m*l) := by
    norm_num at base ⊢
    nlinarith only [base]
  refine ⟨l,q+31381059609*(t+r),v+2^m*p,lp,upper,lower_factor,?_⟩
  rw [numerator,total,←Nat.mul_assoc,powers]

private theorem donor_growth (m k : ℕ) : 2^(3*m+k+40) ≤ 3^(2*m+k+32) := by
  have start : ∀ m : ℕ,2^(3*m+40) ≤ 3^(2*m+32) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 3*(m+1)+40=(3*m+40)+3 by omega,
        show 2*(m+1)+32=(2*m+32)+2 by omega,
        pow_add (2:ℕ) (3*m+40) 3,pow_add (3:ℕ) (2*m+32) 2]
      norm_num
      omega
  induction k with
  | zero => simpa using start m
  | succ k ih =>
    rw [show 3*m+(k+1)+40=(3*m+k+40)+1 by omega,
      show 2*m+(k+1)+32=(2*m+k+32)+1 by omega,
      pow_succ (2:ℕ) (3*m+k+40),pow_succ (3:ℕ) (2*m+k+32)]
    omega

private theorem halving_run (m x : ℕ) : shortcutStep^[m] (2^m*x)=x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : shortcutStep (2*(2^m*x))=2^m*x := by
      rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
      omega
    rw [Function.iterate_succ_apply,
      show 2^(m+1)*x=2*(2^m*x) by rw [pow_succ];ring,step,ih]

private theorem ordinary_donor (m n v U : ℕ) (vp : 0<v)
    (factor : 2^m*U+1=3^n*v) :
    shortcutStep^[m+n] (2^n*v-1)=U := by
  rw [Function.iterate_add_apply,odd_run n v vp,
    show 3^n*v-1=2^m*U by omega,halving_run]

private theorem donor_fits_original (m n l v : ℕ) (hn : 1 ≤ n)
    (growth : 2^(n+m+8) ≤ 3^n)
    (factor : 2^m*(13839310505+31381059609*l)+1=3^n*v) :
    0<2^n*v-1 ∧
      196609*(2^n*v-1) ≤ 139649428849546+316659348799488*l := by
  let U := 13839310505+31381059609*l
  let A := 2^n*v-1
  have vp : 0<v := by
    by_contra bad
    have ev : v=0 := by omega
    rw [ev,Nat.mul_zero] at factor
    omega
  have two : 2 ≤ (2:ℕ)^n := by
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
    simpa using h
  have product : 2 ≤ 2^n*v := two.trans (Nat.le_mul_of_pos_right _ vp)
  have pos : 0<A := by dsimp [A];omega
  have add : A+1=2^n*v := by dsimp [A];omega
  have rate : 2^m*(256*(A+1)) ≤ 2^m*U+1 := by
    have h := Nat.mul_le_mul_right v growth
    rw [show n+m+8=n+(m+8) by omega,pow_add (2:ℕ) n (m+8),
      pow_add (2:ℕ) m 8] at h
    norm_num at h
    change 2^m*U+1=3^n*v at factor
    rw [add]
    nlinarith only [h,factor]
  have powpos : 0<(2:ℕ)^m := by positivity
  have small : 256*A ≤ U := by
    by_contra bad
    have h : U+1 ≤ 256*A := by omega
    have hh := Nat.mul_le_mul_left (2^m) h
    nlinarith only [hh,rate,powpos]
  have full : 196609*U < 256*(139649428849546+316659348799488*l) := by
    dsimp [U];omega
  refine ⟨pos,?_⟩
  change 196609*A ≤ _
  nlinarith only [small,full]

private theorem self_le_pow (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have pp : 0<(2:ℕ)^k := by positivity
    omega

private theorem cofinal_live_paid_donor (L : ℕ) :
    ∃ m n l A : ℕ, L ≤ n ∧ L ≤ l ∧ 0<A ∧
      auditDrops (8090689471+18345885696*l)
        (Nat.size (8090689471+18345885696*l)) (8090689471+18345885696*l)=false ∧
      196609*A ≤ 139649428849546+316659348799488*l ∧
      shortcutStep^[m+n] A=13839310505+31381059609*l := by
  obtain ⟨m,a,base⟩ := fixed_even_clock
  let n := 2*m+32+L
  have nL : L ≤ n := Nat.le_add_left L (2*m+32)
  have nn : n ≤ 4*n+32 := by omega
  have hn : 32 ≤ n := by dsimp [n];omega
  obtain ⟨l,q,v,lower,upper,first,second⟩ :=
    simultaneous_addresses m a n (4*n+32) base hn (by omega)
  have live := live_with_ternary_refinement n l q
    (by rwa [show 4*n+32+2*n+1=6*n+33 by omega] at upper) first
  have growth : 2^(n+m+8) ≤ 3^n := by
    change 2^((2*m+32+L)+m+8) ≤ 3^(2*m+32+L)
    rw [show 2*m+32+L+m+8=3*m+L+40 by omega,
      show 2*m+32+L=2*m+L+32 by omega]
    exact donor_growth m L
  have prices := donor_fits_original m n l v (by omega) growth second
  have vp : 0<v := by
    by_contra bad
    have ev : v=0 := by omega
    rw [ev,Nat.mul_zero] at second
    omega
  have lbound := (self_le_pow (4*n+32)).trans lower
  exact ⟨m,n,l,2^n*v-1,nL,nL.trans (nn.trans lbound),prices.1,live,
    prices.2,ordinary_donor m n v _ vp second⟩

private theorem lower_row_clock (l : ℕ) :
    shortcutStep^[8] (6479860061+14693280768*l)=683422741+1549681956*l := by
  have h := shortcutIterate_add_pow 8 6479860061 (57395628*l)
  rw [show shortcutStep^[8] 6479860061=683422741 by decide,
    show shortcutSlope 8 6479860061=27 by decide] at h
  rw [show 6479860061+14693280768*l=6479860061+2^8*(57395628*l) by omega,h]
  omega

private theorem upper_row_clock (l : ℕ) :
    shortcutStep^[10] (58318740557+132239526912*l)=13839310505+31381059609*l := by
  have h := shortcutIterate_add_pow 10 58318740557 (129140163*l)
  rw [show shortcutStep^[10] 58318740557=13839310505 by decide,
    show shortcutSlope 10 58318740557=243 by decide] at h
  rw [show 58318740557+132239526912*l=58318740557+2^10*(129140163*l) by omega,h]
  omega

private theorem paid_row_pair {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (l A k : ℕ) (clock : shortcutStep^[k] A=13839310505+31381059609*l)
    (lower : P (683422741+1549681956*l) ↔ P 1)
    (paid : P A ↔ P 1) :
    P (6479860061+14693280768*l) ↔ P (58318740557+132239526912*l) := by
  have low := iterate_label hp 8 (6479860061+14693280768*l)
  rw [lower_row_clock] at low
  have high := iterate_label hp 10 (58318740557+132239526912*l)
  rw [upper_row_clock] at high
  have donor := iterate_label hp k A
  rw [clock] at donor
  exact (low.trans lower).trans (high.trans (donor.symm.trans paid)).symm

private def chosen : TowerPurchaseCore.Row :=
  ⟨2654191,4478976,43682556508896756857192994,[],true,18334,
    492488459146,309237645312,
    738693036740137775456950302145079499982803907347,[18335],
    13,1,9,22851911,14348907⟩

private theorem chosen_checked : TowerPurchaseCore.rowOK chosen=true := by
  have member : chosen ∈ TowerPurchaseRows4.rows := by
    change chosen ∈ (TowerPurchaseRows4.rows0 ++ TowerPurchaseRows4.rows1) ++ TowerPurchaseRows4.rows2
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_of_getElem? (show TowerPurchaseRows4.rows0[73]?=some chosen from rfl)
  exact List.all_eq_true.mp TowerPurchaseRows4.rows_ok chosen member

private theorem auditDrops_eq (n f x : ℕ) :
    auditDrops n f x=TriplingOneFamilySparseRequests.drops n f x := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih => simp only [auditDrops,TriplingOneFamilySparseRequests.drops,ih]

private theorem existing_row (l : ℕ)
    (live : auditDrops (8090689471+18345885696*l)
      (Nat.size (8090689471+18345885696*l)) (8090689471+18345885696*l)=false) :
    TriplingMersenneSupport.S (139649428849546+316659348799488*l) ∧
      ∀ (P : ℕ → Prop), (∀ n,P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (139649428849546+316659348799488*l) →
        ((P (139649428849546+316659348799488*l) ↔
          P (9*(139649428849546+316659348799488*l)-1)) ↔
          (P (6479860061+14693280768*l) ↔ P (58318740557+132239526912*l))) := by
  have source : chosen.sA+chosen.sS*(450+1024*l)=8090689471+18345885696*l := by
    change 4*(2654191+4478976)+3+(4*4478976)*(450+1024*l)=_
    ring
  have parent : chosen.Ba+chosen.Bs*(450+1024*l)=139649428849546+316659348799488*l := by
    change 492488459146+309237645312*(450+1024*l)=_
    ring
  have lv : TowerPurchaseCore.Live (chosen.sA+chosen.sS*(450+1024*l)) := by
    unfold TowerPurchaseCore.Live
    rw [source,←auditDrops_eq]
    exact live
  have checked := chosen_checked
  unfold TowerPurchaseCore.rowOK at checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨cB,hBs⟩,hBm⟩,hBs144⟩,_⟩,_⟩,_⟩ := checked
  have sparse := (TowerPurchaseCore.S_of_canon cB hBs hBm hBs144 lv).2
  rw [parent] at sparse
  refine ⟨sparse,?_⟩
  intro P hp below
  have localBelow : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P
      (chosen.Ba+chosen.Bs*(450+1024*l)) := by rwa [parent]
  have pair := TowerPurchaseCore.row_sound hp chosen_checked (450+1024*l) lv localBelow
  have low : (chosen.za+chosen.zs*(450+1024*l)+1)-1=6479860061+14693280768*l := by
    change (22851911+14348907*(450+1024*l)+1)-1=_
    omega
  have high : chosen.m*(chosen.za+chosen.zs*(450+1024*l)+1)-1=
      58318740557+132239526912*l := by
    change 9*(22851911+14348907*(450+1024*l)+1)-1=_
    omega
  rw [parent,low,high] at pair
  exact pair

theorem cofinal_original_payments (L : ℕ) :
    ∃ l m n A : ℕ, L ≤ l ∧ L ≤ n ∧ 0<A ∧
      TriplingMersenneSupport.S (139649428849546+316659348799488*l) ∧
      196609*A ≤ 139649428849546+316659348799488*l ∧
      shortcutStep^[m+n] A=13839310505+31381059609*l ∧
      ∀ (P : ℕ → Prop), (∀ x,P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (139649428849546+316659348799488*l) →
        (P (139649428849546+316659348799488*l) ↔
          P (9*(139649428849546+316659348799488*l)-1)) := by
  obtain ⟨m,n,l,A,nL,lL,pos,live,price,clock⟩ := cofinal_live_paid_donor L
  obtain ⟨sparse,reduce⟩ := existing_row l live
  refine ⟨l,m,n,A,lL,nL,pos,sparse,price,clock,?_⟩
  intro P hp below
  have lower := OneFamilyStepBridge.labels_of_sparse_below hp sparse below
    (by omega : 0<683422741+1549681956*l) (by omega)
  have donor := OneFamilyStepBridge.labels_of_sparse_below hp sparse below pos price
  exact (reduce P hp below).mpr (paid_row_pair hp l A (m+n) clock lower donor)

#print axioms cofinal_original_payments

end CollatzConjecture.OriginalLiveDonorPurchase
