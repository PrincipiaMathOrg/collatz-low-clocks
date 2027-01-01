import Collatz.Community.Ledger.DirectGeneralCentrePairNow
import Collatz.Community.Ledger.OriginalDirectSixBandNow

namespace CollatzConjecture.CompatibleCentreCashNow
open DirectJointCentreNow (m)
open OriginalDirectSixBandNow (odds debt geometry)
open OriginalDirectSixRowsNow (C X)
set_option maxHeartbeats 5000000

/-- The fixed row attachment has exactly this positive cleared debt. -/
def R (row : Bool) : ℕ := 64*2^m row+(debt row-128)

theorem attachment_cash (row : Bool) (z n D : ℕ)
    (hn : 1≤n) (hD : 0<D)
    (shape : X row z=2^m row*(D*2^n-1)) :
    3^odds row*C row z+R row=2^(6+m row+n)*D := by
  have h2 : 1≤D*2^n := Nat.succ_le_of_lt (by positivity)
  have geom := geometry row z
  rw [shape] at geom
  have hdebt : 128≤debt row := by cases row <;> decide
  have hx : 2^m row*(D*2^n-1)+2^m row=2^m row*(D*2^n) := by
    calc
      _ = 2^m row*((D*2^n-1)+1) := by rw [Nat.mul_add,mul_one]
      _ = _ := by rw [Nat.sub_add_cancel h2]
  have hR : R row+128=64*2^m row+debt row := by
    unfold R
    omega
  have hshape : (2:ℕ)^(6+m row+n)*D=64*(2^m row*(D*2^n)) := by
    simp only [pow_add]
    norm_num <;> ring
  rw [hshape]
  nlinarith only [hx,hR,geom]

theorem debt_pos (row : Bool) : 0<R row := by
  unfold R
  positivity

theorem debt_bound (row : Bool) : R row≤2^(7+m row) := by
  cases row <;> decide +kernel

/-- Compile the strict open band using only cleared natural arithmetic.
The centre is A/N and the actual donor has positive debt R/Q.
Cash and the previous failed stretch give the exact near-minimal
slope interval. Headroom controls both the centre and debt. -/
theorem strict_band (B C A N G U Q W R F P : ℕ)
    (hB : 0<B) (hN : 0<N) (hP : 0<P) (hQ : 0<Q) (hW : 0<W)
    (hR : 0<R)
    (centre : F+A=N*B)
    (affine : (Q*W)*C+R*W=U*G*F)
    (cash : P*(U*G*N)≤Q*W)
    (prev : 2*(Q*W)<3*(P*(U*G*N)))
    (head : 6*(A+P*N*R)≤N*B) :
    B<2*P*C ∧ P*C<B := by
  let Z := Q*W
  let L := U*G*N
  let V := U*G*A+R*W
  have bal : Z*C+V=L*B := by
    dsimp [Z,V,L]
    have e := congrArg (fun z : ℕ => U*G*z) centre
    nlinarith only [affine,e]
  change P*L≤Z at cash
  change 2*Z<3*(P*L) at prev
  have hv : 0<V := by dsimp [V];positivity
  have hq : 1≤Q := by omega
  have wle : W≤Z := by
    dsimp [Z]
    simpa only [one_mul] using Nat.mul_le_mul_right W hq
  have term1 : N*(P*(U*G*A))≤Z*A := calc
    _ = (P*L)*A := by dsimp [L];ring
    _ ≤ _ := Nat.mul_le_mul_right A cash
  have term2 : N*(P*(R*W))≤Z*(P*N*R) := calc
    _ = W*(P*N*R) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ wle
  have bound : 6*P*V≤Z*B := by
    have h0 : N*(6*P*V)≤Z*(N*B) := calc
      _ = 6*(N*(P*(U*G*A))+N*(P*(R*W))) := by dsimp [V];ring
      _ ≤ 6*(Z*A+Z*(P*N*R)) := Nat.mul_le_mul_left _ (Nat.add_le_add term1 term2)
      _ = Z*(6*(A+P*N*R)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left Z head
    by_contra! bad
    have he := Nat.mul_lt_mul_of_pos_left bad hN
    rw [show N*(Z*B)=Z*(N*B) by ring] at he
    exact (not_lt_of_ge h0) he
  constructor
  · by_contra! bad
    have h1 : Z*(2*P*C)≤Z*B := Nat.mul_le_mul_left Z bad
    have h2 : 4*Z*B<6*P*L*B := by
      have e := Nat.mul_lt_mul_of_pos_right prev hB
      nlinarith only [e]
    have h3 : 6*P*L*B≤4*Z*B := by
      have e := congrArg (fun z : ℕ => 6*P*z) bal
      nlinarith only [e,h1,bound]
    omega
  · by_contra! bad
    have h1 : Z*B≤Z*(P*C) := Nat.mul_le_mul_left Z bad
    have h2 : P*(Z*C)<P*(L*B) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hP
    have h3 : P*(L*B)≤Z*B := calc
      _ = (P*L)*B := by ring
      _ ≤ _ := Nat.mul_le_mul_right B cash
    have e : Z*(P*C)=P*(Z*C) := by ring
    omega

/-- Choose the first admissible odd stretch. The initial slope is
assumed above the desired tariff; the predecessor is strictly
unaffordable. No logarithm or parity search is involved. -/
theorem least_stretch (p q N : ℕ) (start : q<p)
    (cashN : p*2^N≤q*3^N) :
    ∃ n : ℕ, 1≤n ∧ n≤N ∧ p*2^n≤q*3^n ∧ 2*(q*3^n)<3*(p*2^n) := by
  let P : ℕ → Prop := fun n => p*2^n≤q*3^n
  have ex : ∃ n,P n := ⟨N,cashN⟩
  let n := Nat.find ex
  have hcash : P n := Nat.find_spec ex
  have hn : 1≤n := by
    by_contra! bad
    have h0 : n=0 := by omega
    rw [h0] at hcash
    simp [P] at hcash
    omega
  have cap : n≤N := Nat.find_min' ex cashN
  have hprev : q*3^(n-1)<p*2^(n-1) := by
    by_contra! bad
    exact (Nat.find_min ex (show n-1<Nat.find ex by change n-1<n;omega)) bad
  refine ⟨n,hn,cap,hcash,?_⟩
  rw [show n=n-1+1 by omega,pow_succ,pow_succ]
  calc
    _ = 6*(q*3^(n-1)) := by ring
    _ < 6*(p*2^(n-1)) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
    _ = _ := by ring

/-- A coarse explicit stretch cap from 9 >= 8. The least stretch
above retains the much sharper exact cash inequalities. -/
theorem cap_cash (p q J : ℕ) (hp : p≤q*2^J) :
    p*2^(2*J)≤q*3^(2*J) := by
  have h : (2:ℕ)^(3*J)≤3^(2*J) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ (q*2^J)*2^(2*J) := Nat.mul_le_mul_right _ hp
    _ = q*2^(3*J) := by rw [mul_assoc,←pow_add];congr 2 <;> omega
    _ ≤ _ := Nat.mul_le_mul_left q h

#print axioms attachment_cash
#print axioms debt_pos
#print axioms debt_bound
#print axioms strict_band
#print axioms least_stretch
#print axioms cap_cash
end CollatzConjecture.CompatibleCentreCashNow
