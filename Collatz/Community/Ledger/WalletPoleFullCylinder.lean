import Collatz.Community.Ledger.WalletPoleUniform
namespace CollatzConjecture.WalletPoleFullCylinder
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open WalletPoleAffineWord (bridge budget scaled)
open WalletPoleUniform (Row Valid partner)
open private partner_value from Collatz.Community.Ledger.WalletPoleUniform
private theorem result (a b : Form) (h k : ℕ) (div : 2^h∣a.slope)
    (word : endpoint a h=b) : shortcutStep^[h] (value a k)=value b k := by
  rw [endpoint_value _ _ _ div,word]

theorem purchase_at {r : Row} (valid : Valid r) (g k u v w : ℕ)
    (room : r.k0+2*g≤k) (wp : 0<w)
    (xe : value r.X u+1=3^k*w) (ye : value r.Y v+1=2^k*w) :
    2^g*value r.D v<value r.B u ∧
    shortcutStep^[r.head+k+r.tail] (value r.D v)=value r.B u ∧
    shortcutStep^[r.head+k+r.tail] (9*value r.D v-1)=9*value r.B u-1 := by
  obtain ⟨xs,ys,bp,dp,div1,div2,aa,ab,ba,bb,qp,coa,sla,cob,slb,initial⟩:=valid
  have bm := WalletPoleMixedCRT.middle xe ye
  have first : r.q1*value r.X u≤2^r.head*value r.B u := by
    unfold value;rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_le_add coa (Nat.mul_le_mul_right _ sla)
  have second : r.q2*value r.D v<2^r.tail*value r.Y v := by
    unfold value;rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le cob (Nat.mul_le_mul_right _ slb)
  have cash := budget qp (by positivity : 0<3^k) (by positivity : 0<2^g)
    first second bm (scaled initial room)
  have px : value r.X u=3^k*w-1 := by omega
  have py : value r.Y v=2^k*w-1 := by omega
  have xx : 9*value r.X u+8=3^k*(9*w)-1 := by
    rw [show 3^k*(9*w)=9*(3^k*w) by ring,←xe];omega
  have yy : 9*value r.Y v+8=2^k*(9*w)-1 := by
    rw [show 2^k*(9*w)=9*(2^k*w) by ring,←ye];omega
  have l := result _ _ _ u div1 aa
  have h := result _ _ _ u (dvd_mul_of_dvd_right div1 9) ab
  have ll := result _ _ _ v div2 ba
  have hh := result _ _ _ v (dvd_mul_of_dvd_right div2 9) bb
  rw [partner_value,upper_value _ _ bp,xx] at h
  rw [upper_value _ _ dp,partner_value,yy] at hh
  rw [px] at l
  rw [py] at ll
  exact ⟨cash,bridge _ _ _ _ _ _ wp l h ll hh⟩

theorem least_address (k i j x y : ℕ) (small : y+1<3^j) :
    ∃ a, a<3^k*3^j ∧ ∀ t,∃ v w, 0<w ∧
      3^k*w=x+1+2^i*(a+3^k*3^j*t) ∧ 2^k*w=y+1+3^j*v := by
  obtain ⟨w,u,v,wp,_,ex,ey⟩:=WalletPoleMixedCRT.addresses k i j x y 0
  let period:=3^k*3^j
  let a:=u%period
  let z:=u/period
  have aprop : a<period := Nat.mod_lt _ (by dsimp [period]; positivity)
  have ur : u=a+period*z := (Nat.mod_add_div _ _).symm
  have divi : 3^k ∣ x+1+2^i*a := by
    have hh : 3^k∣x+1+2^i*a+3^k*(2^i*3^j*z) := by
      rw [show x+1+2^i*a+3^k*(2^i*3^j*z)=x+1+2^i*u by
        rw [ur];unfold period;ring,←ex]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hh
  obtain ⟨b,be⟩:=divi
  have bpos : 0<b := by
    by_contra! h
    have bz : b=0 := by omega
    rw [bz,Nat.mul_zero] at be
    omega
  have wr : w=b+2^i*3^j*z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^k)
    rw [ex,ur]
    calc
      _ = x+1+2^i*a+3^k*(2^i*3^j*z) := by unfold period;ring
      _ = _ := by rw [be];ring
  have modb : 2^k*b ≡ y+1 [MOD 3^j] := by
    have t : 2^k*b+3^j*(2^k*2^i*z) = y+1+3^j*v := by
      rw [←ey,wr];ring
    simpa [Nat.ModEq,Nat.add_mod] using congrArg (fun n : ℕ=>n%3^j) t
  have lower : y+1≤2^k*b := by
    by_contra! h
    have h' : 2^k*b<3^j := h.trans small
    change (2^k*b)%(3^j)=(y+1)%(3^j) at modb
    rw [Nat.mod_eq_of_lt h',Nat.mod_eq_of_lt small] at modb
    omega
  obtain ⟨v0,v0eq⟩:=(Nat.modEq_iff_exists_eq_add lower).mp modb.symm
  refine ⟨a,aprop,?_⟩
  intro t
  refine ⟨v0+2^k*2^i*t,b+2^i*3^j*t,by omega,?_,?_⟩
  · calc
      _ = 3^k*b+3^k*(2^i*3^j*t) := by ring
      _ = _ := by rw [←be];ring
  · calc
      _ = 2^k*b+2^k*(2^i*3^j*t) := by ring
      _ = _ := by rw [v0eq];ring

theorem cylinder {r : Row} (valid : Valid r) (small : r.Y.constant+1<3^r.tri)
    (g k : ℕ) (room : r.k0+2*g≤k) :
    ∃ a, a<3^k*3^r.tri ∧ ∀ t,∃ v,
      let u:=a+3^k*3^r.tri*t
      2^g*value r.D v<value r.B u ∧
      shortcutStep^[r.head+k+r.tail] (value r.D v)=value r.B u ∧
      shortcutStep^[r.head+k+r.tail] (9*value r.D v-1)=9*value r.B u-1 := by
  obtain ⟨a,smallA,allA⟩:=least_address k r.dy r.tri r.X.constant r.Y.constant small
  refine ⟨a,smallA,?_⟩
  intro t
  obtain ⟨v,w,wp,xe,ye⟩:=allA t
  refine ⟨v,purchase_at valid g k _ v w room wp ?_ ?_⟩
  · unfold value;rw [valid.1,xe];omega
  · unfold value;rw [valid.2.1,ye];omega
#print axioms least_address
#print axioms cylinder
end CollatzConjecture.WalletPoleFullCylinder
