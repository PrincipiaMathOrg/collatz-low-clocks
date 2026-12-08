import Collatz.Community.Ledger.TriplingLowerFirstEvenFour
import Collatz.Community.Ledger.ClockTwo4510LastExit

namespace CollatzConjecture.TriplingLowerFirstSignedGaps
open Function
set_option maxHeartbeats 1000000

private theorem stable {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply]; exact (hp n).trans (ih _)

private theorem signedArm {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (tr : C%729=1) (d : 16∣C) (parent : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P (9*C-1) ↔ P (108*C-19) := by
  obtain ⟨t,ht⟩ : ∃ t, C=5104+11664*t := ⟨C/11664, by omega⟩
  let H := 61246+139968*t
  have wt : W H≤H := TriplingAffineRoute.light_sound hw (c:=(61246,139968)) (by decide) t
  have fee : H<B := by dsimp [H]; omega
  have paid := below H (by dsimp [H];omega) (by dsimp [H];omega)
    (wt.trans_lt (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have vis : shortcutStep^[2] H=9*C-1 := by
    rw [show H=61246+2^2*(34992*t) by dsimp [H];ring,shortcutIterate_add_pow,
      show shortcutStep^[2] 61246=45935 by decide,show shortcutSlope 2 61246=3 by decide]
    omega
  have l := stable hp 2 H
  rw [vis] at l
  have ri : 9*H-1=108*C-19 := by dsimp [H];omega
  rw [ri] at paid
  exact l.symm.trans paid

private theorem short (a p j b s k : ℕ) (eb : shortcutStep^[j] a=b)
    (es : shortcutSlope j a=p) : shortcutStep^[j] (a+2^j*(s*k))=b+p*(s*k) := by
  rw [shortcutIterate_add_pow,eb,es]

private theorem endings (l R : ℕ) (ll : l=1 ∨ l=2 ∨ l=3) (pos : 10≤R) :
    shortcutStep^[l] (2^l*R-10)=3^(l-1)*R-(if l=1 then 5 else if l=2 then 7 else 10) := by
  rcases ll with rfl|rfl|rfl
  · have h:=short 0 1 1 0 1 (R-5) (by decide) (by decide)
    norm_num at h ⊢
    rw [show 2*R-10=2*(R-5) by omega]; exact h
  · have h:=short 2 3 2 2 1 (R-3) (by decide) (by decide)
    norm_num at h ⊢
    rw [show 4*R-10=2+4*(R-3) by omega,h]; omega
  · have h:=short 6 9 3 8 1 (R-2) (by decide) (by decide)
    norm_num at h ⊢
    rw [show 8*R-10=6+8*(R-2) by omega,h]; omega

/-- All three residues of the binary height transfer to additive gaps
4, 6 and 9. In every case the larger endpoint has an original-budget donor. -/
theorem comparison_iff_fixed_gap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B i l v : ℕ} (tr : C%729=1) (parent : 2048*C=81*B+509)
    (shape : C=2^(3*i+l+2)*v) (pos : 0<v) (ii : 4 ≤ i) (ll : l=1 ∨ l=2 ∨ l=3)
    (below : TriplingAgreementBelowWith W P B) :
    let Y := 3^(2*i+l+4)*v
    let d := if l=1 then 5 else if l=2 then 7 else 10
    (P (Y-1) ↔ P 1) ∧ ((P (9*C-1) ↔ P 1) ↔ (P (Y-d) ↔ P (Y-1))) := by
  dsimp only
  let A:=2^(3*i+l)*(3*v)
  let R:=3^(2*i+5)*v
  let e:=2*i+l+4
  have AC : 4*A=3*C := by dsimp [A];rw [shape,pow_add];ring
  have av : 0<A := by dsimp [A];positivity
  have dv : 16∣C := by
    rw [shape]
    exact (Nat.pow_dvd_pow 2 (by omega : 4≤3*i+l+2)).trans (dvd_mul_right _ _)
  have l₀ := signedArm hp hw tr dv parent below
  have f₀ := short 125 9 4 71 9 (A-1) (by decide) (by decide)
  have f : shortcutStep^[4] (108*C-19)=81*A-10 := by
    clear * -f₀ AC av
    change shortcutStep^[4] (125+16*(9*(A-1)))=71+9*(9*(A-1)) at f₀
    rw [show 108*C-19=125+16*(9*(A-1)) by omega,f₀];omega
  have l₁ := stable hp 4 (108*C-19)
  rw [f] at l₁
  have lift : 81*A=8^i*(81*2^l*(3*v)) := by
    dsimp [A];rw [pow_add,pow_mul];ring
  have scale : 2^l*R=9^i*(81*2^l*(3*v)) := by
    dsimp [R];rw [pow_add,pow_mul];ring
  have rawpos : 2≤81*2^l*(3*v) := by
    clear * -pos l
    have p : 0<2^l := pow_pos (by decide) _
    nlinarith only [Nat.mul_pos p pos]
  have lap := ClockTwo4510LastExit.lowLadderThreeStepIterate i _ rawpos
  rw [←lift,←scale] at lap
  have l₂ := stable hp (3*i) (81*A-10)
  rw [lap] at l₂
  have rp : 10≤R := by
    clear * -pos R
    dsimp [R];rw [pow_add]
    have p : 0<3^(2*i) := pow_pos (by decide) _
    nlinarith only [Nat.mul_pos p pos]
  have l₃ := stable hp l (2^l*R-10)
  rw [endings l R ll rp] at l₃
  have rate : 3^(l-1)*R=3^e*v := by
    dsimp [e,R]
    rw [← Nat.mul_assoc,←pow_add,show l-1+(2*i+5)=2*i+l+4 by rcases ll with rfl|rfl|rfl <;> omega]
  rw [rate] at l₃
  have mult : 4*(2^e*v)≤C := by
    have bounds:=Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [e];omega : e+2≤3*i+l+2)
    have up:=Nat.mul_le_mul_right v bounds
    rw [pow_add] at up
    rw [shape]; nlinarith only [up]
  have pp : 1≤e := by dsimp [e];omega
  have price : 38*(2^e*v-1)<B := by clear * -mult parent;omega
  have two : 2≤2^e*v := (Nat.pow_le_pow_right (by decide) pp : 2^1≤2^e).trans (Nat.le_mul_of_pos_right _ pos)
  have l₄ := stable hp e (2^e*v-1)
  rw [adaptive_odd_shift e v pos] at l₄
  have base := l₄.symm.trans (TriplingInitialInterval38.initial_interval hp hw below (by clear * -two;omega)
    (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  exact ⟨base,iff_congr (l₀.trans (l₁.trans (l₂.trans l₃))) base.symm⟩

#print axioms comparison_iff_fixed_gap
end CollatzConjecture.TriplingLowerFirstSignedGaps

namespace CollatzConjecture.ExceptionalLadderMergers
open Function

/-- Each entry records the multiplier, subtraction, clock and residue of R. -/
def cylinders : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,5,5,21), (1,5,8,103), (3,7,7,9), (3,7,8,187),
   (9,10,11,5), (9,10,9,415),
   (1,5,12,401), (1,5,12,179), (1,5,12,21), (1,5,12,103),
   (1,5,12,25), (1,5,12,203), (1,5,12,13), (1,5,12,783),
   (3,7,12,273), (3,7,12,163), (3,7,12,261), (3,7,12,2151),
   (3,7,12,9), (3,7,12,123), (3,7,12,493), (3,7,12,239),
   (9,10,16,22161), (9,10,16,35), (9,10,16,5), (9,10,16,87),
   (9,10,16,473), (9,10,16,1355), (9,10,16,237), (9,10,16,111)]

private def valid (z : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a,s,h,r) := z
  decide (1 ≤ s ∧ s ≤ a*r ∧
    shortcutStep^[h] (a*r-s) = shortcutStep^[h] (a*r-1) ∧
    shortcutSlope h (a*r-s) = shortcutSlope h (a*r-1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked : cylinders.all valid = true := by decide

/-- Every representative of each listed cylinder has an actual equal-clock merger. -/
theorem merge {a s h r R : ℕ} (cert : (a,s,h,r) ∈ cylinders) (cong : R % 2^h = r) :
    shortcutStep^[h] (a*R-s) = shortcutStep^[h] (a*R-1) := by
  have ok:=List.all_eq_true.mp checked (a,s,h,r) cert
  change decide (1 ≤ s ∧ s ≤ a*r ∧
    shortcutStep^[h] (a*r-s) = shortcutStep^[h] (a*r-1) ∧
    shortcutSlope h (a*r-s) = shortcutSlope h (a*r-1)) = true at ok
  obtain ⟨hs,hr,meet,slope⟩:=of_decide_eq_true ok
  let t:=R/2^h
  have splitR : R=r+2^h*t := by simpa [t,cong] using (Nat.mod_add_div R (2^h)).symm
  have size : a*R=a*r+2^h*(a*t) := by rw [splitR];ring
  rw [show a*R-s=(a*r-s)+2^h*(a*t) by omega,
      show a*R-1=(a*r-1)+2^h*(a*t) by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,meet,slope]

#print axioms merge
end CollatzConjecture.ExceptionalLadderMergers

namespace CollatzConjecture.TriplingLowerFirstSignedGaps
open ExceptionalLadderMergers

/-- On every checked merger cylinder, the comparison at the original budget pays the upper arm. -/
theorem paid_of_merger {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B i l v H r : ℕ} (tr : C%729=1) (parent : 2048*C=81*B+509)
    (shape : C=2^(3*i+l+2)*v) (pos : 0<v) (ii : 4 ≤ i) (ll : l=1 ∨ l=2 ∨ l=3)
    (row : (3^(l-1), if l=1 then 5 else if l=2 then 7 else 10, H,r) ∈ cylinders)
    (residue : (3^(2*i+5)*v)%2^H=r)
    (below : TriplingAgreementBelowWith W P B) : P (9*C-1) ↔ P 1 := by
  apply (comparison_iff_fixed_gap hp hw tr parent shape pos ii ll below).2.mpr
  have visit := merge row residue
  have eq : 3^(l-1)*(3^(2*i+5)*v)=3^(2*i+l+4)*v := by
    rw [←Nat.mul_assoc,←pow_add,show l-1+(2*i+5)=2*i+l+4 by rcases ll with rfl|rfl|rfl <;> omega]
  rw [eq] at visit
  exact (stable hp H _).trans (visit ▸ (stable hp H _).symm)

private theorem selectShort {l R : ℕ} (ll : l=1 ∨ l=2 ∨ l=3) (odd : Odd R) :
    ∃ H r : ℕ, (3^(l-1), if l=1 then 5 else if l=2 then 7 else 10,H,r) ∈ cylinders ∧
      r%4=R%4 ∧ r<2^H ∧ 2^H∣2048 ∧ r<2048 := by
  have phase : R%4=1 ∨ R%4=3 := by obtain ⟨z,hz⟩:=odd;omega
  rcases ll with rfl|rfl|rfl <;> rcases phase with p|p
  · exact ⟨5,21,by decide,by omega,by decide,by decide,by decide⟩
  · exact ⟨8,103,by decide,by omega,by decide,by decide,by decide⟩
  · exact ⟨7,9,by decide,by omega,by decide,by decide,by decide⟩
  · exact ⟨8,187,by decide,by omega,by decide,by decide,by decide⟩
  · exact ⟨11,5,by decide,by omega,by decide,by decide,by decide⟩
  · exact ⟨9,415,by decide,by omega,by decide,by decide,by decide⟩

private theorem hit2048 (R d r : ℕ) (odd : Odd d) (same : r%4=R%4) (bound : r<2048) :
    ∃ j<512, (R+4*(d*j))%2048=r := by
  have co : Nat.Coprime d 512 := (Nat.coprime_two_right.mpr odd).pow_right 9
  obtain ⟨j,hj,eq⟩ := Nat.exists_mul_mod_eq_of_coprime (r/4+512-(R/4)%512) co (by decide)
  exact ⟨j,hj,by omega⟩

/-- Every block of 512 eligible cofactors at a fixed exceptional height contains
a certificate. The same index works for every label, every compatible weight, and
the induction assumption at its own original parent. -/
theorem certified_in_cofactor_block (i l v : ℕ)
    (ll : l=1 ∨ l=2 ∨ l=3) (height : 40 ≤ 3*i+l+2) (odd : Odd v)
    (crt : (2^(3*i+l+2)*v)%387420489=309860722)
    (phase : (3^(3*i+l+2)*v)%4=3) :
    ∃ j<512, let u := v+4*387420489*j
             let C := 2^(3*i+l+2)*u
             let B := (2048*C-509)/81
             Odd u ∧ C%387420489=309860722 ∧ (3^(3*i+l+2)*u)%4=3 ∧
               ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ x, P x ↔ P (shortcutStep x)) →
                 TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P B →
                 (P (9*C-1) ↔ P 1) := by
  let a := 3^(2*i+5)
  have ao : Odd a := (by decide : Odd (3:ℕ)).pow
  obtain ⟨H,r,row,same,bound,div,small⟩:=selectShort ll (ao.mul odd)
  obtain ⟨j,hj,hit⟩:=hit2048 (a*v) (a*387420489) r (ao.mul (by decide)) same small
  refine ⟨j,hj,?_⟩
  dsimp only
  let u:=v+4*387420489*j
  let C:=2^(3*i+l+2)*u
  let B:=(2048*C-509)/81
  have uo : Odd u := by obtain ⟨k,hk⟩:=odd; exact ⟨k+2*387420489*j, by dsimp [u];omega⟩
  have ct : C%387420489=309860722 := by
    rw [show C=2^(3*i+l+2)*v+387420489*(4*2^(3*i+l+2)*j) by dsimp [C,u];ring]
    omega
  have ph : (3^(3*i+l+2)*u)%4=3 := by
    rw [show 3^(3*i+l+2)*u=3^(3*i+l+2)*v+4*(3^(3*i+l+2)*387420489*j) by dsimp [u];ring]
    omega
  refine ⟨uo,ct,ph,?_⟩
  intro P W hp hw below
  have tr : C%729=1 := by omega
  have eq : 2048*C=81*B+509 := by dsimp [B];omega
  have res : (a*u)%2^H=r := by
    have ares : (a*u)%2048=r := by
      rw [show a*u=a*v+4*((a*387420489)*j) by dsimp [u];ring]
      exact hit
    rw [← Nat.mod_mod_of_dvd (a*u) div,ares,Nat.mod_eq_of_lt bound]
  exact paid_of_merger hp hw tr eq (rfl : C=2^(3*i+l+2)*u) uo.pos
    (by rcases ll with rfl|rfl|rfl <;> omega) ll row res below

#print axioms paid_of_merger
#print axioms certified_in_cofactor_block
end CollatzConjecture.TriplingLowerFirstSignedGaps
