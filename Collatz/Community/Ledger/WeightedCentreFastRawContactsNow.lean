import Collatz.Community.Ledger.WeightedCentreFixedWordBatchNow

namespace CollatzConjecture.WeightedCentreFastRawContactsNow
open Function
open WeightedCentreFixedWordBatchNow (batch)
open PreparedDebtConstructiveNow (S)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- The literal negative fixed point -1, transported through positive
integer inputs. This is not an assertion about negative orbit convergence. -/
theorem fixed_batch (n v : ℕ) (hv : 0<v) :
    shortcutStep^[n] (2^n*v-1)=3^n*v-1 ∧
    shortcutOddCount n (2^n*v-1)=n := by
  have hb : (1:ℕ)<2^([true] : List Bool).length := by decide
  have hs : S [true]+2^([true] : List Bool).length*1=3^([true] : List Bool).count true*1 := by decide
  have hle : (2:ℕ)^([true] : List Bool).length≤3^([true] : List Bool).count true := by decide
  simpa using batch [true] 1 hb hs hle n v hv

private theorem short_batch (n v : ℕ) (hv : 0<v) :
    shortcutStep^[3*n] (2^(3*n)*v-7)=3^(2*n)*v-7 ∧
    shortcutOddCount (3*n) (2^(3*n)*v-7)=2*n := by
  let w : List Bool := [true,false,true]
  have hb : (7:ℕ)<2^w.length := by decide
  have hs : S w+2^w.length*7=3^w.count true*7 := by decide
  have hle : (2:ℕ)^w.length≤3^w.count true := by decide
  simpa [w] using batch w 7 hb hs hle n v hv

private theorem half_two (x : ℕ) : shortcutStep (2*x)=x := by
  have hm : (2*x)%2=0 := by omega
  have he := two_mul_shortcutStep_of_mod_two_eq_zero hm
  omega

private theorem split_pow (R h v : ℕ) (hh : h≤R) :
    (3:ℕ)^h*(3^(R-h)*v)=3^R*v := by
  rw [←mul_assoc,←pow_add,show h+(R-h)=R by omega]

private theorem large_odd (h v b : ℕ) (hh : 0<h) (hv : 0<v)
    (hb : b%2=1) (hbsize : 2*b+1≤(2:ℕ)^h) (hbpos : 0<b) :
    let X := (2:ℕ)^h*v-b
    X+b=2^h*v ∧ b<X ∧ 1<X ∧ X%2=1 := by
  dsimp only
  have hle : 2^h≤(2:ℕ)^h*v := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^h) (by omega : 1≤v)
  have he : (2:ℕ)∣2^h*v := by
    rw [show h=(h-1)+1 by omega,pow_succ]
    exact ⟨2^(h-1)*v,by ring⟩
  have hm := Nat.mod_eq_zero_of_dvd he
  have hsum : 2^h*v-b+b=2^h*v := by omega
  rw [←hsum] at hm
  exact ⟨hsum,by omega,by omega,by omega⟩

/-- First live child: exact common centre 7/2-1/2=3, lower three-tick
negative rotation and upper one-tick fixed point; only raw valuation. -/
theorem short_fixed (x n u R v J p B : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hRn : 2*n≤R) (hRu : u≤R)
    (hv : 0<v) (phase : 2*x+7=3^R*v)
    (hl : shortcutStep^[J] x=B) (hc : shortcutOddCount J x=p)
    (hr : shortcutStep^[J] (x+3)=9*B-1)
    (hcr : shortcutOddCount J (x+3)=p+2) :
    ∃ XL XU : ℕ,
      XL+7=2^(3*n)*3^(R-2*n)*v ∧ XU+1=2^u*3^(R-u)*v ∧
      7<XL ∧ 1<XL ∧ 1<XU ∧ XL%2=1 ∧ XU%2=1 ∧
      shortcutStep^[J+1+3*n] XL=B ∧ shortcutOddCount (J+1+3*n) XL=p+2*n ∧
      shortcutStep^[J+1+u] XU=9*B-1 ∧ shortcutOddCount (J+1+u) XU=p+2+u := by
  let vl := 3^(R-2*n)*v
  let vu := 3^(R-u)*v
  have vlp : 0<vl := by dsimp [vl];positivity
  have vup : 0<vu := by dsimp [vu];positivity
  let XL := 2^(3*n)*vl-7
  let XU := 2^u*vu-1
  obtain ⟨hlap,lcount⟩ := short_batch n vl vlp
  obtain ⟨ulap,ucount⟩ := fixed_batch u vu vup
  change shortcutStep^[3*n] XL=3^(2*n)*vl-7 at hlap
  change shortcutOddCount (3*n) XL=2*n at lcount
  change shortcutStep^[u] XU=3^u*vu-1 at ulap
  change shortcutOddCount u XU=u at ucount
  have eL : 3^(2*n)*vl=3^R*v := split_pow R (2*n) v hRn
  have eU : 3^u*vu=3^R*v := split_pow R u v hRu
  have e : 2*x+7=2*(x+3)+1 := by ring
  rw [eL,←phase,Nat.add_sub_cancel] at hlap
  rw [eU,←phase,e,Nat.add_sub_cancel] at ulap
  have hpowL : (2:ℕ)^6≤2^(3*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowU : (2:ℕ)^2≤2^u := Nat.pow_le_pow_right (by decide) hu
  norm_num at hpowL hpowU
  obtain ⟨el,bl,xlp,ol⟩ := large_odd (3*n) vl 7 (by omega) vlp (by decide) (by omega) (by decide)
  obtain ⟨eu,_,xup,ou⟩ := large_odd u vu 1 (by omega) vup (by decide) (by omega) (by decide)
  change XL+7=2^(3*n)*vl at el
  change XU+1=2^u*vu at eu
  have ll : shortcutStep^[J+1+3*n] XL=B := by
    rw [iterate_add_apply,hlap,iterate_add_apply]
    change shortcutStep^[J] (shortcutStep (2*x))=B
    rw [half_two,hl]
  have uu : shortcutStep^[J+1+u] XU=9*B-1 := by
    rw [iterate_add_apply,ulap,iterate_add_apply]
    change shortcutStep^[J] (shortcutStep (2*(x+3)))=9*B-1
    rw [half_two,hr]
  have lcnt : shortcutOddCount (J+1+3*n) XL=p+2*n := by
    rw [show J+1+3*n=3*n+(1+J) by omega,shortcutOddCount_iterate_add,lcount,hlap,
      shortcutOddCount_iterate_add]
    have h0 : shortcutOddCount 1 (2*x)=0 := by
      simpa only [pow_one] using shortcutOddCount_two_pow_mul 1 x
    rw [h0]
    change 2*n+(0+shortcutOddCount J (shortcutStep (2*x)))=_
    rw [half_two,hc]
    omega
  have ucnt : shortcutOddCount (J+1+u) XU=p+2+u := by
    rw [show J+1+u=u+(1+J) by omega,shortcutOddCount_iterate_add,ucount,ulap,
      shortcutOddCount_iterate_add]
    have h0 : shortcutOddCount 1 (2*(x+3))=0 := by
      simpa only [pow_one] using shortcutOddCount_two_pow_mul 1 (x+3)
    rw [h0]
    change u+(0+shortcutOddCount J (shortcutStep (2*(x+3))))=_
    rw [half_two,hcr]
    omega
  exact ⟨XL,XU,by simpa only [vl,mul_assoc] using el,by simpa only [vu,mul_assoc] using eu,
    bl,xlp,xup,ol,ou,ll,lcnt,uu,ucnt⟩

/-- Second live child: z+1=(x+4)/4 and y+1=4(z+1).
The literal lower two-even prefix is removed, then both arms use
only positive instances of the -1 fixed point. -/
theorem fixed_fixed (z n u R v J p B : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hRn : n≤R) (hRu : u≤R)
    (hv : 0<v) (phase : z+1=3^R*v)
    (hl : shortcutStep^[J] z=B) (hc : shortcutOddCount J z=p)
    (hr : shortcutStep^[J+2] (4*z+3)=9*B-1)
    (hcr : shortcutOddCount (J+2) (4*z+3)=p+2) :
    ∃ XL XU : ℕ,
      XL+1=2^n*3^(R-n)*v ∧ XU+1=4*2^u*3^(R-u)*v ∧
      1<XL ∧ 1<XU ∧ XL%2=1 ∧ XU%2=1 ∧
      shortcutStep^[J+n] XL=B ∧ shortcutOddCount (J+n) XL=p+n ∧
      shortcutStep^[J+2+u] XU=9*B-1 ∧ shortcutOddCount (J+2+u) XU=p+2+u := by
  let vl := 3^(R-n)*v
  let vu := 3^(R-u)*(4*v)
  have vlp : 0<vl := by dsimp [vl];positivity
  have vup : 0<vu := by dsimp [vu];positivity
  let XL := 2^n*vl-1
  let XU := 2^u*vu-1
  obtain ⟨lhit,lcnt⟩ := fixed_batch n vl vlp
  obtain ⟨uhit,ucnt⟩ := fixed_batch u vu vup
  change shortcutStep^[n] XL=3^n*vl-1 at lhit
  change shortcutOddCount n XL=n at lcnt
  change shortcutStep^[u] XU=3^u*vu-1 at uhit
  change shortcutOddCount u XU=u at ucnt
  have eL : 3^n*vl=3^R*v := split_pow R n v hRn
  have eU : 3^u*vu=3^R*(4*v) := split_pow R u (4*v) hRu
  have eU' : 3^R*(4*v)=4*z+3+1 := by
    calc
      _ = 4*(3^R*v) := by ring
      _ = _ := by rw [←phase];ring
  rw [eL,←phase,Nat.add_sub_cancel] at lhit
  rw [eU,eU',Nat.add_sub_cancel] at uhit
  have hpowL : (2:ℕ)^2≤2^n := Nat.pow_le_pow_right (by decide) hn
  have hpowU : (2:ℕ)^2≤2^u := Nat.pow_le_pow_right (by decide) hu
  norm_num at hpowL hpowU
  obtain ⟨el,bl,xlp,ol⟩ := large_odd n vl 1 (by omega) vlp (by decide) (by omega) (by decide)
  obtain ⟨eu,bu,xup,ou⟩ := large_odd u vu 1 (by omega) vup (by decide) (by omega) (by decide)
  change XL+1=2^n*vl at el
  change XU+1=2^u*vu at eu
  have ll : shortcutStep^[J+n] XL=B := by rw [iterate_add_apply,lhit,hl]
  have uu : shortcutStep^[J+2+u] XU=9*B-1 := by rw [iterate_add_apply,uhit,hr]
  have lc : shortcutOddCount (J+n) XL=p+n := by
    rw [Nat.add_comm J n,shortcutOddCount_iterate_add,lcnt,lhit,hc];omega
  have uc : shortcutOddCount (J+2+u) XU=p+2+u := by
    rw [Nat.add_comm (J+2) u,shortcutOddCount_iterate_add,ucnt,uhit,hcr];omega
  refine ⟨XL,XU,by simpa only [vl,mul_assoc] using el,?_,xlp,xup,ol,ou,ll,lc,uu,uc⟩
  rw [eu]
  dsimp [vu]
  ring

#print axioms fixed_batch
#print axioms short_fixed
#print axioms fixed_fixed
end CollatzConjecture.WeightedCentreFastRawContactsNow
