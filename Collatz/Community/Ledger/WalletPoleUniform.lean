import Collatz.Community.Ledger.WalletPoleMixedCRT
namespace CollatzConjecture.WalletPoleUniform
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open WalletPoleAffineWord (bridge budget scaled)
def partner (x : Form) : Form := ⟨9*x.constant+8,9*x.slope⟩
private theorem partner_value (x : Form) (u : ℕ) : value (partner x) u=9*value x u+8 := by
  unfold value partner;ring
structure Row where
  B : Form
  X : Form
  Y : Form
  D : Form
  head : ℕ
  tail : ℕ
  dy : ℕ
  tri : ℕ
  q1 : ℕ
  q2 : ℕ
  k0 : ℕ

def Valid (r : Row) : Prop :=
  r.X.slope=2^r.dy ∧ r.Y.slope=3^r.tri ∧ 0<r.B.constant ∧ 0<r.D.constant ∧
  2^r.head∣r.X.slope ∧ 2^r.tail∣r.D.slope ∧
  endpoint r.X r.head=r.B ∧ endpoint (partner r.X) r.head=upper r.B ∧
  endpoint r.D r.tail=r.Y ∧ endpoint (upper r.D) r.tail=partner r.Y ∧
  0<r.q1 ∧ r.q1*r.X.constant≤2^r.head*r.B.constant ∧
  r.q1*r.X.slope≤2^r.head*r.B.slope ∧
  r.q2*r.D.constant<2^r.tail*r.Y.constant ∧ r.q2*r.D.slope≤2^r.tail*r.Y.slope ∧
  (2^r.head*2^r.tail)*2^r.k0≤(r.q1*r.q2)*3^r.k0
instance (r : Row) : Decidable (Valid r) := by unfold Valid;infer_instance
private theorem result (a b : Form) (h k : ℕ) (div : 2^h∣a.slope)
    (word : endpoint a h=b) : shortcutStep^[h] (value a k)=value b k := by
  rw [endpoint_value _ _ _ div,word]

theorem many {r : Row} (valid : Valid r) (g k lower : ℕ) (room : r.k0+2*g≤k) :
    ∃ u v, lower≤u ∧ 2^g*value r.D v<value r.B u ∧
    shortcutStep^[r.head+k+r.tail] (value r.D v)=value r.B u ∧
    shortcutStep^[r.head+k+r.tail] (9*value r.D v-1)=9*value r.B u-1 := by
  obtain ⟨xs,ys,bp,dp,div1,div2,aa,ab,ba,bb,qp,coa,sla,cob,slb,initial⟩:=valid
  obtain ⟨w,u,v,wp,bound,ex,ey⟩:=WalletPoleMixedCRT.addresses k r.dy r.tri
    r.X.constant r.Y.constant (r.X.constant+2^r.dy*lower+1)
  have xe : value r.X u+1=3^k*w := by unfold value;rw [xs,ex];omega
  have ye : value r.Y v+1=2^k*w := by unfold value;rw [ys,ey];omega
  have pu : lower≤u := by
    have larg : w≤3^k*w := Nat.le_mul_of_pos_left _ (by positivity)
    rw [ex] at larg
    exact Nat.le_of_mul_le_mul_left (by omega : 2^r.dy*lower≤2^r.dy*u) (by positivity)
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
  exact ⟨u,v,pu,cash,bridge _ _ _ _ _ _ wp l h ll hh⟩
#print axioms many
end CollatzConjecture.WalletPoleUniform
