import Collatz.Community.Ledger.TriplingLowerFirstShortTwo
import Collatz.Community.Ledger.TriplingLowerFirstShortOddDoubling
import Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

/-! On the four residual height-forty-two classes, the lower member of a
signed doubling pair is funded, and the upper member represents the parent. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyTwoDoubling
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private avoid from Collatz.Community.Ledger.TriplingLowerFirstShortOddDoubling

set_option maxRecDepth 4000

private theorem toSibling {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (77024278727558556777424355327,79228162514264337593543950336) n) ↔ P (value (270391713132322680104366241235127,278128389443693511257285776231761) n) :=
  join hp (77024278727558556777424355327,79228162514264337593543950336) (270391713132322680104366241235127,278128389443693511257285776231761) 96 0 (by decide) n

private theorem toUpper {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (1597175443694654233336671432081391,1642875177895785304339727354167296) n) ↔ P (value (961392757803813973704413302169339,988900940244243595581460537712928) n) :=
  join hp (1597175443694654233336671432081391,1642875177895785304339727354167296) (961392757803813973704413302169339,988900940244243595581460537712928) 99 0 (by decide) n

private theorem fromGate {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (3,4) n) ↔ P (value (8,9) n) :=
  join hp (3,4) (8,9) 2 0 (by decide) n

private theorem aboveGate {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (11,16) n) ↔ P (value (26,36) n) :=
  join hp (11,16) (26,36) 3 1 (by decide) n

private theorem escape0 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {z B : ℕ} (res : z%2048=508) (fee : 16*z<B)
    (interval : ∀ n,0<n → 38*n<B → (P n↔P 1)) : P (16*z-5)↔P 1 := by
  let n:=z/2048
  have e : z=508+2048*n := by rw [←res];exact (Nat.mod_add_div _ _).symm
  have walk:=join hp (8123,32768) (181,729) 15 0 (by decide) n
  change P (8123+32768*n) ↔ P (181+729*n) at walk
  rw [show 16*z-5=8123+32768*n by clear * -e;omega]
  exact walk.trans (interval _ (by positivity) (by clear * -e fee;omega))

private theorem escape1 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {z B : ℕ} (res : z%65536=48636) (fee : 16*z<B)
    (interval : ∀ n,0<n → 38*n<B → (P n↔P 1)) : P (16*z-5)↔P 1 := by
  let n:=z/65536
  have e : z=48636+65536*n := by rw [←res];exact (Nat.mod_add_div _ _).symm
  have walk:=join hp (778171,1048576) (14608,19683) 20 0 (by decide) n
  change P (778171+1048576*n) ↔ P (14608+19683*n) at walk
  rw [show 16*z-5=778171+1048576*n by clear * -e;omega]
  exact walk.trans (interval _ (by positivity) (by clear * -e fee;omega))

private theorem escape2 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {z B : ℕ} (res : z%1024=1020) (fee : 16*z<B)
    (interval : ∀ n,0<n → 38*n<B → (P n↔P 1)) : P (16*z-5)↔P 1 := by
  let n:=z/1024
  have e : z=1020+1024*n := by rw [←res];exact (Nat.mod_add_div _ _).symm
  have walk:=join hp (16315,16384) (242,243) 14 0 (by decide) n
  change P (16315+16384*n) ↔ P (242+243*n) at walk
  rw [show 16*z-5=16315+16384*n by clear * -e;omega]
  exact walk.trans (interval _ (by positivity) (by clear * -e fee;omega))

private theorem signedLower {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {z B : ℕ} (tri : z%81=14)
    (short : z%8≠0) (fee : 16*z<B) (below : TriplingAgreementBelowWith W P B)
    (sibling : P (9*z-1)↔P 1) : P (16*z-5) ↔ P 1 := by
  have rank:=(extendedTriplingWeight_ge B).trans (hw.1 B)
  have interval (n : ℕ) (h : 0<n) (q : 38*n<B) : P n↔P 1 :=
    TriplingInitialInterval38.initial_interval hp hw below h (q.trans_le rank)
  by_cases h1 : z%2048=508
  · exact escape0 hp h1 fee interval
  by_cases h2 : z%65536=48636
  · exact escape1 hp h2 fee interval
  by_cases h3 : z%1024=1020
  · exact escape2 hp h3 fee interval
  have pos : 0<z := by clear * -short;omega
  let g:=4*z-1
  have ge : g+1=4*z := by dsimp [g];omega
  have tr : g%81=55 := by have e:=Nat.mod_add_div z 81;rw [tri] at e;clear * -e ge;omega
  have e : g%4=3 := by clear * -ge;omega
  have two (M a : ℕ) (dv : 4∣M) (ex : a%4≠3) : g%M≠a := by
    intro h;apply ex;rw [←h,Nat.mod_mod_of_dvd _ dv,e]
  have three (a : ℕ) (ex : a%81≠55) : g%4782969≠a := by
    intro h;apply ex;rw [←h,Nat.mod_mod_of_dvd _ (by decide : 81∣4782969),tr]
  have a1:=avoid (U:=8192) (a:=2031) ge (by decide) (by decide) h1
  have a2:=avoid (U:=262144) (a:=194543) ge (by decide) (by decide) h2
  have a3:=avoid (U:=1099511627776) (a:=1099511627775) ge (by decide) (by decide) short
  have a4:=avoid (U:=1099511627776) (a:=1099511627759) ge (by decide) (by decide) h3
  have cost : W g≤g := by
    apply hw.2.2 _ _ (Or.inl (by clear * -e;omega)) a2
    simp only [extendedTriplingWeight,a1,a3,a4,three 1 (by decide),three 4782952 (by decide),
      two 16 1 (by decide) (by decide),two 1099511627776 0 (by decide) (by decide),
      two 1099511627776 1099511627768 (by decide) (by decide),ite_false,one_mul]
  have adm : g%9=1 := (show g≡55 [MOD 81] from tr).of_dvd (by decide : 9∣81)
  have gate:=below g (by clear * -ge pos;omega) adm
    (cost.trans_lt ((show g<B by clear * -ge fee;omega).trans_le rank))
  obtain ⟨n,zn⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have low:=fromGate hp n
  have high:=aboveGate hp n
  change P (3+4*n)↔P (8+9*n) at low
  change P (11+16*n)↔P (26+36*n) at high
  rw [show g=3+4*n by clear * -zn ge;omega,
    show 9*(3+4*n)-1=26+36*n by clear * -n;omega] at gate
  rw [show 9*z-1=8+9*n by clear * -zn;omega] at sibling
  rw [show 16*z-5=11+16*n by clear * -zn;omega]
  exact high.trans (gate.symm.trans (low.trans sibling))

private theorem labels {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v z : ℕ}
    (eqn : 3^66*v+5300581151872754225=2^64*z) :
    (P (2^32*v-1) ↔ P (9*z-1)) ∧ (P (81*(2^40*v)-17) ↔ P (32*z-5)) := by
  have vr : v%2^64=17933612393112517143 := residue (r:=17933612393112517143) (by decide) eqn (by decide)
  let n:=v/2^64
  have vv : v=17933612393112517143+2^64*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  have zz : z=30043523681369186678262915692792+3^66*n := by linarith only [eqn,vv]
  have a:=toSibling hp n
  have b:=toUpper hp n
  change P (77024278727558556777424355327+79228162514264337593543950336*n) ↔ P (270391713132322680104366241235127+278128389443693511257285776231761*n) at a
  change P (1597175443694654233336671432081391+1642875177895785304339727354167296*n) ↔ P (961392757803813973704413302169339+988900940244243595581460537712928*n) at b
  rw [show 2^32*v-1=77024278727558556777424355327+79228162514264337593543950336*n by clear * -vv;omega,
    show 9*z-1=270391713132322680104366241235127+278128389443693511257285776231761*n by clear * -zz;omega,
    show 81*(2^40*v)-17=1597175443694654233336671432081391+1642875177895785304339727354167296*n by clear * -vv;omega,
    show 32*z-5=961392757803813973704413302169339+988900940244243595581460537712928*n by clear * -zz;omega]
  exact ⟨a,b⟩

/-- At height forty-two the remaining hard cofactors have a paid lower member
of the signed doubling pair. The original comparison is equivalent to that pair. -/
theorem residual {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (phys : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745) (fac : Y=2^42*u)
    (remaining : u%512 ∈ ([211,275,339,467] : List ℕ))
    (below : TriplingAgreementBelowWith W P B) :
    let z:=(3^30*u+5)/64
    (P (16*z-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*z-5)↔P (32*z-5))) := by
  let z:=(3^30*u+5)/64
  change (P (16*z-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*z-5)↔P (32*z-5)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at remaining
  have um:=Nat.mod_add_div u 512
  have ze : 64*z=3^30*u+5 := by
    dsimp [z];clear * -um remaining
    rcases remaining with h|h|h|h <;> rw [h] at um <;> omega
  have short : z%8≠0 := by
    clear * -ze um remaining
    rcases remaining with h|h|h|h <;> rw [h] at um <;> omega
  have eqn : 3^66*v+5300581151872754225=2^64*z := by linarith only [axis,fac,ze]
  have tri : z ≡ 14 [MOD 81] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 81 64)
    change (64*z)%81=(64*14)%81
    rw [ze,Nat.add_mod,Nat.mul_mod];norm_num
  have fee : 16*z<B := by linarith only [eqn,par,phys,Nat.zero_le k]
  have steps:=labels hp eqn
  have small : P (2^32*v-1)↔P 1 := by
    have vp : 0<v := by rw [phys];positivity
    apply TriplingInitialInterval38.initial_interval hp hw below (by clear * -vp;omega)
    apply lt_of_lt_of_le _ ((extendedTriplingWeight_ge B).trans (hw.1 B))
    exact (Nat.mul_le_mul_left 38 (Nat.sub_le (2^32*v) 1)).trans_lt (by linarith only [par,vp])
  have paid:=signedLower hp hw tri short fee below (steps.1.symm.trans small)
  have tr : (2^40*v)%729=1 := by rw [phys,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  have g:=geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) par (le_refl _) below
  exact ⟨paid,⟨fun h=>paid.trans ((steps.2.symm.trans (g.mp h)).symm),
    fun h=>g.mpr (steps.2.trans (h.symm.trans paid))⟩⟩

#print axioms residual
end CollatzConjecture.TriplingLowerFirstHeightFortyTwoDoubling
