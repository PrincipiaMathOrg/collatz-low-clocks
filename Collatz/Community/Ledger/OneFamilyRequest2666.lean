import Collatz.Community.Ledger.LowerArmSparseMembership
import Collatz.Community.Ledger.OneFamilyVisitorRowSourceBypass
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilyRequest2666.TernaryLog

/-- The first nonzero ternary digit in the standard period is always one. -/
private theorem period_form (n : ℕ) : ∃ w : ℕ, 2^(2*3^n)=1+3^(n+1)*(1+3*w) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let q := 3^n
    let v := 1+3*w
    refine ⟨w+q*v^2+q^2*v^3,?_⟩
    rw [pow_succ (3:ℕ) n,←Nat.mul_assoc,pow_mul,hw,pow_succ (3:ℕ) (n+1),pow_succ (3:ℕ) n]
    dsimp [v,q]
    ring

private theorem periods (n j : ℕ) :
    2^((2*3^n)*j) ≡ 1+3^(n+1)*j [MOD 3*3^(n+1)] := by
  let b := 3^(n+1)
  obtain ⟨w,hw⟩ := period_form n
  have gen : 2^(2*3^n) ≡ 1+b [MOD 3*b] := by
    have id : 2^(2*3^n)=(1+b)+(3*b)*w := by rw [hw]; dsimp [b]; ring
    rw [id]
    simp [Nat.ModEq]
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    change 2^((2*3^n)*(j+1)) ≡ 1+b*(j+1) [MOD 3*b]
    rw [Nat.mul_succ,pow_add]
    apply (ih.mul gen).trans
    have id : (1+b*j)*(1+b)=(1+b*(j+1))+(3*b)*(3^n*j) := by
      dsimp [b]
      rw [pow_succ]
      ring
    change (1+b*j)*(1+b) ≡ 1+b*(j+1) [MOD 3*b]
    rw [id]
    simp [Nat.ModEq]

private theorem digit (x z : ℤ) (unit : x%3≠0) :
    ∃ j : ℕ, ∃ w : ℤ, z-x*(j:ℤ)=3*w := by
  by_cases zero : z%3=0
  · exact ⟨0,z/3,by simp; omega⟩
  · by_cases eq : z%3=x%3
    · exact ⟨1,z/3-x/3,by simp; omega⟩
    · by_cases xu : x%3=1
      · have zu : z%3=2 := by omega
        exact ⟨2,z/3-2*(x/3),by push_cast; omega⟩
      · have xx : x%3=2 := by omega
        have zz : z%3=1 := by omega
        exact ⟨2,z/3-2*(x/3)-1,by push_cast; omega⟩

/-- Every ternary unit has a base-two discrete logarithm at every positive ternary precision. -/
private theorem exists_log (a n : ℕ) (unit : a%3≠0) :
    ∃ h : ℕ, 2^h ≡ a [MOD 3^(n+1)] := by
  induction n with
  | zero =>
    by_cases one : a%3=1
    · exact ⟨0,by change 1=a%3; omega⟩
    · exact ⟨1,by change 2=a%3; omega⟩
  | succ n ih =>
    obtain ⟨h,pre⟩ := ih
    let b := 3^(n+1)
    let x := 2^h
    change x ≡ a [MOD b] at pre
    have divides : 3 ∣ b := ⟨3^n,by dsimp [b]; rw [pow_succ]; ac_rfl⟩
    have xunit := pre.of_dvd divides
    change x%3=a%3 at xunit
    have iz : (x:ℤ)%3≠0 := by omega
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp pre
    obtain ⟨j,w,hw⟩ := digit (x:ℤ) z iz
    refine ⟨h+(2*3^n)*j,?_⟩
    rw [show 3^(n+1+1)=3*b by dsimp [b]; rw [pow_succ (3:ℕ) (n+1)]; ac_rfl,pow_add]
    apply ((periods n j).mul_left x).trans
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨w,?_⟩
    change (a:ℤ)-↑(x*(1+b*j))=↑(3*b)*w
    push_cast
    calc (a:ℤ)-(x:ℤ)*(1+(b:ℤ)*(j:ℤ))=((a:ℤ)-(x:ℤ))-(b:ℤ)*((x:ℤ)*(j:ℤ)) := by ring
         _ = (b:ℤ)*(z-(x:ℤ)*(j:ℤ)) := by rw [hz]; ring
         _ = _ := by rw [hw]; ring

/-- Add multiples of a certified period to obtain arbitrarily large exponents. -/
theorem cofinal_exponents (a n bound : ℕ) (unit : a%3≠0) :
    ∃ h : ℕ, bound≤h ∧ 2^h ≡ a [MOD 3^(n+1)] := by
  obtain ⟨h,hit⟩ := exists_log a n unit
  obtain ⟨w,hw⟩ := period_form n
  have per : 2^(2*3^n) ≡ 1 [MOD 3^(n+1)] := by rw [hw]; simp [Nat.ModEq]
  have shift := hit.mul (per.pow bound)
  refine ⟨h+(2*3^n)*bound,?_,?_⟩
  · have enough : bound ≤ (2*3^n)*bound := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · simpa only [pow_add,pow_mul,one_pow,mul_one] using shift


end CollatzConjecture.OneFamilyRequest2666.TernaryLog

namespace CollatzConjecture.OneFamilyRequest2666

/-- A ternary-unit affine endpoint takes values cofinally among the doublings of
any prescribed ternary unit. This allows ternary precision zero. -/
private theorem place (A y v R : ℕ) (hA : A % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    ∃ s k : ℕ, R < k ∧ R ≤ s ∧ A + 3^v * k = 2^s * y := by
  obtain ⟨h, _, ehy⟩ := TernaryLog.cofinal_exponents y v 0 hy
  obtain ⟨l, hl, ehA⟩ :=
    TernaryLog.cofinal_exponents A v (h + (A + 3^v * R)) hA
  let s := l - h
  have hsum : s + h = l := by dsimp [s]; omega
  have hmod : 2^s * y ≡ A [MOD 3^(v+1)] := by
    apply (ehy.symm.mul_left (2^s)).trans
    rwa [← pow_add, hsum]
  have hpow : 3^v ∣ 3^(v+1) := ⟨3, pow_succ 3 v⟩
  have hp : 0 < y := by omega
  have hlen : A + 3^v * R ≤ s := by dsimp [s]; omega
  have hgt : A + 3^v * R < 2^s * y :=
    lt_of_le_of_lt hlen ((Nat.lt_two_pow_self (n := s)).trans_le
      (Nat.le_mul_of_pos_right _ hp))
  have hle : A ≤ 2^s * y := by omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp (hmod.symm.of_dvd hpow)
  have rle : R ≤ s := by
    have := Nat.le_mul_of_pos_left R (by positivity : 0<3^v)
    omega
  refine ⟨s, k, ?_, rle, hk.symm⟩
  by_contra! hsmall
  have hmult := Nat.mul_le_mul_left (3^v) hsmall
  omega

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (chunks paperRequests initialRequests)
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

abbrev request : RequestRay := ⟨753991,497664,61073290,40310784⟩
abbrev sourceAt (v : ℕ) : ℕ := 16181575+63700992*v
abbrev buyer (v : ℕ) : ℕ := 1310707594+5159780352*v
abbrev center (v : ℕ) : ℕ := 3644966+14348907*v

private def page : ℕ × ℕ × String := (64,950299,"oRegrjX64hxgKaklwsYjojHML24spxRHMQtg6y6dImRvDxM6dImleHiZ07QMjeHi5IML2IYWsRwsYjvNJFEaRo2B19Hqwr0BV4VOzACJCgQirRNHSmo5QyENHSm9RzhkJaOkMRzhk5A0xImRHjYGdMiZrOG")

theorem request_mem : request ∈ paperRequests := by
  have hpage : page ∈ chunks :=
    List.mem_of_getElem? (show chunks[41]? = some page by decide +kernel)
  have hrow : request ∈ OneFamilyPaperRequestBounds.decodeChunk page :=
    List.mem_of_getElem? (show (OneFamilyPaperRequestBounds.decodeChunk page)[40]? = some request by decide +kernel)
  change request ∈ initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨page,hpage,hrow⟩)

theorem coordinates (v : ℕ) :
    source request (31+128*v)=sourceAt v ∧ parent request (31+128*v)=buyer v := by
  unfold source parent request sourceAt buyer
  constructor <;> dsimp <;> omega

private theorem liftAt (a d h v : ℕ) (hd : 2^h ∣ d) :
    shortcutStep^[h] (a+d*v) = shortcutStep^[h] a+(shortcutSlope h a*(d/2^h))*v := by
  have fact := Nat.mul_div_cancel' hd
  rw [show a+d*v=a+2^h*((d/2^h)*v) by rw [← Nat.mul_assoc,fact],
    shortcutIterate_add_pow, Nat.mul_assoc]

private theorem run (a d h b c v : ℕ)
    (checked : 2^h∣d ∧ shortcutStep^[h] a=b ∧ shortcutSlope h a*(d/2^h)=c) :
    shortcutStep^[h] (a+d*v)=b+c*v := by
  rw [liftAt a d h v checked.1,checked.2.1,checked.2.2]

theorem aligned (v : ℕ) :
    shortcutStep^[18] (buyer v)=center v ∧
    shortcutStep^[18] (9*buyer v-1)=center v ∧
    shortcutStep^[17] (sourceAt v)=6*center v-1 := by
  have low := run 1310707594 5159780352 18 3644966 14348907 v (by decide +kernel)
  have high := run 11796368345 46438023168 18 3644966 14348907 v (by decide +kernel)
  have src := run 16181575 63700992 17 21869795 86093442 v (by decide +kernel)
  have b : 9*buyer v-1=11796368345+46438023168*v := by unfold buyer; omega
  have c : 6*center v-1=21869795+86093442*v := by unfold center; omega
  exact ⟨low,by simpa only [b] using high,by simpa only [c] using src⟩

private theorem safePrefix (v i : ℕ) (h : i≤17) : sourceAt v ≤ shortcutStep^[i] (sourceAt v) := by
  have allOk : ∀ z : Fin 18,
      2^(z:ℕ) ∣ 63700992 ∧ 16181575 ≤ shortcutStep^[(z:ℕ)] 16181575 ∧
      63700992 ≤ shortcutSlope (z:ℕ) 16181575*(63700992/2^(z:ℕ)) := by decide +kernel
  obtain ⟨hd,ha,hs⟩ := allOk ⟨i,by omega⟩
  change 16181575+63700992*v≤ shortcutStep^[i] (16181575+63700992*v)
  rw [liftAt _ _ _ _ hd]
  exact Nat.add_le_add ha (Nat.mul_le_mul_right v hs)

private theorem drop_iff (n f x : ℕ) : drops n f x=true ↔
    ∃ i≤f, 0<shortcutStep^[i] x ∧ shortcutStep^[i] x<n := by
  induction f generalizing x with
  | zero =>
    change decide (0<x ∧ x<n)=true ↔ _
    simp
  | succ f ih =>
    change (decide (0<x ∧ x<n) || drops n f (shortcutStep x))=true ↔ _
    rw [Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨p,l⟩|⟨i,h,p,l⟩)
      · exact ⟨0,by omega,p,l⟩
      · exact ⟨i+1,by omega,by simpa [Function.iterate_succ_apply] using p,
          by simpa [Function.iterate_succ_apply] using l⟩
    · rintro ⟨i,h,p,l⟩
      cases i with
      | zero => exact Or.inl ⟨p,l⟩
      | succ i => exact Or.inr ⟨i,by omega,by simpa [Function.iterate_succ_apply] using p,
          by simpa [Function.iterate_succ_apply] using l⟩

theorem source_live (v s y : ℕ) (addr : center v=2^s*y)
    (reserve : 4*(y.size+2)≤ s) (pos : 0<y) : OneFamilyRetainedSource.live (sourceAt v) := by
  let e := 6*center v-1
  have hh : shortcutStep^[17] (sourceAt v)=e := (aligned v).2.2
  have start : sourceAt v ≤ e := by simpa only [hh] using safePrefix v 17 (by decide)
  have eq : e=2^(s+1)*(3*y)-1 := by dsimp [e]; rw [addr,pow_succ]; ring_nf
  have bound : 3*y<3^(y.size+2) := by
    have a := Nat.lt_size_self y
    have b := Nat.pow_le_pow_left (by decide : 2≤3) y.size
    rw [pow_add]
    norm_num
    omega
  have endok := LowerArmSparseMembership.source_survives (y.size+2) s (3*y) reserve (by omega) bound
  rw [←eq] at endok
  change drops (sourceAt v) (sourceAt v).size (sourceAt v)=false
  by_contra! h
  have flag : drops (sourceAt v) (sourceAt v).size (sourceAt v)=true := by
    cases htest : drops (sourceAt v) (sourceAt v).size (sourceAt v) <;> simp_all
  obtain ⟨i,le,positive,bad⟩ := (drop_iff ..).mp flag
  by_cases short : i≤17
  · exact (Nat.not_lt_of_ge (safePrefix v i short)) bad
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 17 ≤ i by omega)
    have hsum : i=j+17 := by omega
    rw [hsum,Function.iterate_add_apply,hh] at positive bad
    have enough : (sourceAt v).size ≤ e.size := Nat.size_le.mpr (start.trans_lt (Nat.lt_size_self e))
    have fail := (drop_iff e e.size e).mpr ⟨j,by omega,positive,bad.trans_le start⟩
    simp [endok] at fail

theorem selected (v s y : ℕ) (addr : center v=2^s*y)
    (reserve : 4*(y.size+2)≤ s) (pos : 0<y) :
    OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows (buyer v) := by
  obtain ⟨sn,bn⟩ := coordinates v
  refine ⟨request,request_mem,31+128*v,by decide,bn,by unfold buyer; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sn]; exact source_live v s y addr reserve pos
  · rw [sn]; exact Or.inr (Or.inl (by unfold sourceAt; omega))
  · rw [sn]; rintro ⟨j,hj⟩; unfold sourceAt at hj; omega
  · rw [sn]; rintro ⟨m,_,hm⟩; unfold sourceAt SparseOwnerReturns.source at hm; omega
  · rw [sn]; rintro ⟨j,_,hj⟩; unfold sourceAt SparseOwnerReturns.source at hj; omega
  · rw [sn]; rintro ⟨j,hj⟩; unfold sourceAt SparseOwnerReturns.source at hj; omega
  · rw [sn]; rintro ⟨a,b,j,_,hj⟩; unfold sourceAt SparseOwnerReturns.source at hj; omega

private theorem halve (s y : ℕ) : shortcutStep^[s] (2^s*y)=y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ, show 2^s*2*y=2*(2^s*y) by ring]
    simpa [shortcutStep,even_two_mul] using ih

theorem forward (v s y : ℕ) (addr : center v=2^s*y) (hy : 365≤y) (hs : 10≤ s) :
    s+18≤(buyer v).log2+1 ∧ 196609*y<buyer v ∧
    shortcutStep^[s+18] (buyer v)=y ∧ shortcutStep^[s+18] (9*buyer v-1)=y ∧
    ResistantTwoBlockNative.forwardCheck (buyer v) (buyer v)=true ∧
    ResistantTwoBlockNative.forwardCheck (buyer v) (9*buyer v-1)=true := by
  have physical : 729*buyer v+131078=262144*center v := by unfold buyer center; omega
  rw [addr] at physical
  have big : 1024≤2^s := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  have mult := Nat.mul_le_mul_left (2^s) hy
  have price := Nat.mul_le_mul_right y big
  have high : 2^(s+17)≤buyer v := by rw [pow_add]; norm_num; omega
  have clk := (Nat.le_log2 (show buyer v≠0 by unfold buyer; omega)).mpr high
  have paid : 196609*y<buyer v := by omega
  obtain ⟨lo,hi,_⟩ := aligned v
  rw [addr] at lo hi
  have h1 : shortcutStep^[s+18] (buyer v)=y := by rw [Function.iterate_add_apply,lo,halve]
  have h2 : shortcutStep^[s+18] (9*buyer v-1)=y := by rw [Function.iterate_add_apply,hi,halve]
  exact ⟨by omega,paid,h1,h2,
    (ResistantTwoBlockNative.forwardCheck_true ..).mpr ⟨s+18,by omega,by rw [h1]; omega,by rw [h1]; exact paid.le⟩,
    (ResistantTwoBlockNative.forwardCheck_true ..).mpr ⟨s+18,by omega,by rw [h2]; omega,by rw [h2]; exact paid.le⟩⟩

/-- The original retained source and the two affordable clock witnesses use one physical buyer. -/
theorem cofinal (y R : ℕ) (hy : 365≤y) (unit : y%3≠0) :
    ∃ v s : ℕ, R<v ∧ R<buyer v ∧ center v=2^s*y ∧
      OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows (buyer v) ∧
      s+18≤(buyer v).log2+1 ∧ 196609*y<buyer v ∧
      shortcutStep^[s+18] (buyer v)=y ∧ shortcutStep^[s+18] (9*buyer v-1)=y ∧
      ResistantTwoBlockNative.forwardCheck (buyer v) (buyer v)=true ∧
      ResistantTwoBlockNative.forwardCheck (buyer v) (9*buyer v-1)=true := by
  obtain ⟨s,v,large,reserve,address⟩ := place 3644966 y 15 (R+10+4*(y.size+2)) (by decide) unit
  change center v=2^s*y at address
  exact ⟨v,s,by omega,by unfold buyer; omega,address,selected v s y address (by omega) (by omega),
    forward v s y address hy (by omega)⟩

/-- At each cofinal buyer both original predicates apply to the same physical witnesses. -/
theorem paid_outside (y R : ℕ) (hy : 365≤y) (unit : y%3≠0) :
    ∃ v j : ℕ, R<buyer v ∧ OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows (buyer v) ∧
      j≤(buyer v).log2+1 ∧ 196609*y<buyer v ∧
      shortcutStep^[j] (buyer v)=y ∧ shortcutStep^[j] (9*buyer v-1)=y ∧
      OneFamilyRetainedSource.ForwardPaid (buyer v) ∧ ¬ TriplingFullHorizonResidual.Residual4 (buyer v) := by
  obtain ⟨v,s,_,large,_,kept,clk,price,lo,hi,fl,fu⟩ := cofinal y R hy unit
  refine ⟨v,s+18,large,kept,clk,price,lo,hi,?_,?_⟩
  · exact ⟨s+18,s+18,by rw [lo]; omega,by rw [lo]; omega,by rw [hi]; omega,by rw [hi]; omega⟩
  · have profile : 10+144*(buyer v/144)=buyer v := by unfold buyer; omega
    have bought : TriplingExactWordDecision.improved (buyer v/144)=true := by
      delta TriplingExactWordDecision.improved
      simp only [profile,fl,fu,Bool.true_or,Bool.and_self]
    have cover : TriplingFullHorizonResidual.test4 (buyer v/144)=true := by
      delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
        TriplingShortAncestorResidual.extended
      simp only [bought,Bool.true_or]
    intro no
    change TriplingFullHorizonResidual.test4 (buyer v/144)=false at no
    exact Bool.noConfusion (cover.symm.trans no)

private theorem reaches_unit (x : ℕ) (positive : 0<x) :
    ∃ i u : ℕ, shortcutStep^[i] x=u ∧ 0<u ∧ u%3≠0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases even : x%2=0
    · have hstep : shortcutStep x=x/2 := by simp [shortcutStep,Nat.even_iff,even]
      obtain ⟨i,u,eq,pu,hu⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨i+1,u,by rw [Function.iterate_succ_apply,hstep,eq],pu,hu⟩
    · have hstep : shortcutStep x=(3*x+1)/2 := by simp [shortcutStep,Nat.even_iff,even]
      exact ⟨1,shortcutStep x,rfl,by rw [hstep]; omega,by rw [hstep]; omega⟩

/-- Each positive ordinary component contains arbitrarily large retained original buyers.
The affordable unit is attained on both arms within the buyer's own clock. -/
theorem component (x R : ℕ) (positive : 0<x) :
    ∃ v j i u y : ℕ, R<buyer v ∧ OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows (buyer v) ∧
      OneFamilyRetainedSource.ForwardPaid (buyer v) ∧ ¬ TriplingFullHorizonResidual.Residual4 (buyer v) ∧
      365≤y ∧ y%3≠0 ∧ 196609*y<buyer v ∧ j≤(buyer v).log2+1 ∧
      shortcutStep^[j] (buyer v)=y ∧ shortcutStep^[j] (9*buyer v-1)=y ∧
      shortcutStep^[9] y=u ∧ shortcutStep^[i] x=u := by
  obtain ⟨i,u,hx,pu,unit⟩ := reaches_unit x positive
  have priceStart : 365≤512*u := by omega
  have un : (512*u)%3≠0 := by omega
  obtain ⟨v,j,large,keep,clk,price,lo,hi,fee,out⟩ := paid_outside (512*u) R priceStart un
  exact ⟨v,j,i,u,512*u,large,keep,fee,out,priceStart,un,price,clk,lo,hi,halve 9 u,hx⟩

#print axioms component
end CollatzConjecture.OneFamilyRequest2666
