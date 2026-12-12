import Collatz.Community.Ledger.OriginalSignedWallInversePrice

/-! # Recovering physical inverse descents from their integer balances

For each of the four ordinary returns, the sole extra condition on
an integral solution is that the child be one modulo nine.
-/
namespace CollatzConjecture.OriginalSignedWallInverseBalance

open OriginalSignedWallInverseWords (Rule Route letter)
open OriginalSignedWallInversePrice (coeff steps degree letter_balance)
open OriginalElasticInversePair (Branch Address headMass intercept base child address_class)
open OriginalAffineReturnPrice (Affine total compose)
open private select_index from Collatz.Community.Ledger.OriginalElasticInversePair
open private at_parameter from Collatz.Community.Ledger.OriginalElasticInverseLetter

private theorem elastic {b : Branch} {n Y C : ℕ} (admit : C%9=1)
    (bal : (coeff (.elastic b n)).Balance Y C) : OriginalElasticInverseLetter.Edge b n Y C := by
  obtain ⟨a,c,_,ca,row⟩:=OriginalElasticInverseLetter.progression b n
  have seed : OriginalElasticInverseLetter.Edge b n a c := by simpa only [Nat.mul_zero,Nat.add_zero] using row 0
  let K:=3^n*intercept b+5*2^(n+12)
  change 3^(n+11)*C+K=2^(n+17)*Y at bal
  have old : 3^(n+11)*c+K=2^(n+17)*a := seed.balance
  have same : C≡c [MOD 9] := (show C%9=1 from admit).trans ca.symm
  have res:=((same.mul_left' (3^(n+11))).add_right K)
  rw [bal,old,show 3^(n+11)*9=3^(n+13) by rw [show n+13=n+11+2 by omega,pow_add (3:ℕ) (n+11) 2];rfl] at res
  have fine : Y ≡ a [MOD 3^(n+13)] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _) res
  obtain ⟨u,_,test⟩:=address_class b n
  have phase : Address b n Y := (test Y).mpr (fine.trans ((test a).mp seed.address))
  obtain ⟨t,eqn⟩:=select_index phase
  have e:=at_parameter phase eqn
  have other : 3^(n+11)*child b t+K=2^(n+17)*Y := e.balance
  have identical : child b t=C := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(n+11))
    (Nat.add_right_cancel (other.trans bal.symm))
  exact identical ▸ e

theorem edge_iff (i : Rule) (Y C : ℕ) :
    (letter i).edge Y C ↔ C%9=1 ∧ (coeff i).Balance Y C := by
  cases i with
  | elastic b n =>
    exact ⟨fun e=>⟨e.result.admitted,e.balance⟩,fun h=>elastic h.1 h.2⟩
  | nineteen h deep =>
    refine ⟨fun e=>⟨?_,e.balance⟩,fun p=>OriginalSignedWallGradeTwoNineteen.of_balance deep p.1 p.2⟩
    have := e.profile
    omega

private theorem input {i : Rule} {Y C : ℕ} (e : (letter i).edge Y C) : Y%9=1 := by
  cases i with
  | elastic b n =>
    have res : Y%27=1 := e.address.mod27
    omega
  | nineteen h deep =>
    have := OriginalGradeTwoNineteenLetter.source deep e
    omega

private theorem small {i : Rule} {Y C : ℕ} (e : (letter i).edge Y C) : C<Y := by
  cases i with
  | elastic b n => exact e.result.smaller
  | nineteen h deep => exact e.smaller

private theorem split_balance {f g : Affine} {Y W : ℕ} (cp : g.A.Coprime f.Q)
    (h : (compose f g).Balance Y W) : ∃ C, f.Balance Y C ∧ g.Balance C W := by
  have combined : f.Q*(g.Q*W+g.K)+g.A*f.K=g.A*(f.A*Y) := calc
    _=(compose f g).Q*W+(compose f g).K := by dsimp only [compose];ring
    _=(compose f g).A*Y := h
    _=_ := by dsimp only [compose];ring
  have div : g.A∣f.Q*(g.Q*W+g.K) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' (g.A*f.K)
    rw [combined,zero_add]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right g.A (f.A*Y))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right g.A f.K)).symm
  obtain ⟨C,ec⟩:=cp.dvd_of_dvd_mul_left div
  refine ⟨C,?_,ec⟩
  apply Nat.eq_of_mul_eq_mul_left g.posA
  calc _=f.Q*(g.A*C)+g.A*f.K := by ring
       _=_ := by rw [←ec,combined]

/-- Every integral balance with an admitted last child reconstructs
all intermediate natural numbers and the corresponding ordinary paths. -/
theorem of_balance {word : List Rule} {Y W : ℕ} (admitted : W%9=1)
    (balance : (total (word.map coeff)).Balance Y W) : Route word Y W ∧ Y%9=1 := by
  induction word generalizing Y with
  | nil =>
    have same : W=Y := by simpa [total,OriginalAffineReturnPrice.identity,Affine.Balance] using balance
    exact same ▸ ⟨.nil W,admitted⟩
  | cons i rest ih =>
    have ev := (OriginalAffineReturnPrice.total_powers rest coeff 2 3 steps degree (fun _=>rfl) (fun _=>rfl)).1
    have cp : ((total (rest.map coeff)).A).Coprime (coeff i).Q := by
      rw [ev]
      exact (by decide : Nat.Coprime 2 3).pow _ _
    obtain ⟨C,head,tail⟩:=split_balance cp balance
    obtain ⟨last,phase⟩:=ih tail
    have e:=(edge_iff i Y C).mpr ⟨phase,head⟩
    exact ⟨.cons (by omega) phase (small e) e last,input e⟩

theorem route_iff {word : List Rule} {Y W : ℕ} (admitted : W%9=1) :
    Route word Y W ↔ (total (word.map coeff)).Balance Y W :=
  ⟨OriginalSignedWallInversePrice.word_balance,fun b=>(of_balance admitted b).1⟩

#print axioms edge_iff
#print axioms route_iff
end CollatzConjecture.OriginalSignedWallInverseBalance
