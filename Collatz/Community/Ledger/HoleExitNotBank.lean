import Mathlib
import Collatz.Community.Ledger.HoleExitPurchases
import Collatz.Community.Ledger.BankDigitObstruction

/-!
# The hole-exit purchases buy classes the bank misses

`HoleExitPurchases.purchase` buys, for each BankRay family `i`, each of the three hole
exits `j` and each `k = kmin j i + t`, one residue class of owner indices `z`. Here we
show these `z` are not bought by the bank: `¬ BankRayDensity.U i z`.

The argument is the coordinate change of `BankRayCoordinate.coordinate` with the
exit length `23 + d` in place of 23: the exit's CRT condition is
`2^(k+d) * Y z ≡ g k * (2 * valueE) [MOD period]`, with
`valueE = 8 (2^(23+d) + x) + 3^n * 936511649 = 3^jj * s`, `3 ∤ s`. This fixes the ternary
depth of `Y z` and its normalized unit mod 27, which is Ψ = 4, 10, 13 for the three
exits; `BankDigitObstruction.excluded` then rules out `U`.
-/

namespace CollatzConjecture.HoleExitNotBank
open BankOriginalPurchases BankRayCoordinate BankRayDensity BankShellAlgebra
open HoleExitPurchases
set_option maxHeartbeats 4000000

def valueE (d n x : ℕ) := 8*(2^(23+d)+x)+3^n*936511649

theorem numE_eq (f : Family) (d n x k : ℕ) :
    numE f ⟨23+d,n,x⟩ k = 2^(k+d)*num f 0 := by
  unfold numE clockE num clock
  rw [← pow_add]
  congr 1
  show _ + k + (23+d) + 14 = _
  omega

theorem lowerE (f : Family) (d n x k : ℕ) (h : 3^f.w ≤ f.a) :
    loE f ⟨23+d,n,x⟩ k =
      2^(k+d)*common f + 3^(f.w+k)*(2^14*(2^(23+d)+x)+3^n*1930) := by
  have E : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  unfold loE offsetE common
  dsimp only
  rw [pow_add 3 (f.w+k) n,pow_add 3 f.w k]
  have e : f.a = f.a-3^f.w+3^f.w := (Nat.sub_add_cancel h).symm
  have u : 3^k-2^k+2^k=3^k := Nat.sub_add_cancel E
  conv_lhs => rw [e]
  linear_combination (2^37*2^d*3^f.w)*u

private theorem scale {c x y m p : ℕ} (hp : 0 < p) :
    c+p*x ≡ c+p*y [MOD p*m] ↔ x ≡ y [MOD m] := by
  have e : c+p*x ≡ c+p*y [MOD p*m] ↔ p*x ≡ p*y [MOD p*m] := by
    rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,add_right_inj]
  rw [e]
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp,congrArg (p * ·)⟩

/-- The exit CRT in the BankRay coordinate `Y`, for exit length `23 + d`. -/
theorem coordinateE (i : Fin 5) (d n x k z : ℕ) :
    let f := families i
    CRTE f ⟨23+d,n,x⟩ k z ↔
      2^(k+d)*Y f z ≡ g f k*(2*valueE d n x) [MOD period f k n] := by
  let f := families i
  obtain ⟨ha,hv,hs,hb⟩ := data i
  change num f 0*f.b = common f + G f*X f at hb
  change f.s = G f at hs
  have rel : G f*g f k = 1024*3^(f.w+k) := by
    unfold G g
    rw [mul_assoc,← pow_add,show f.v+(f.w-f.v+k)=f.w+k by change f.v ≤ f.w at hv; omega]
  have left : numE f ⟨23+d,n,x⟩ k*buyer f z = 2^(k+d)*common f+G f*(2^(k+d)*Y f z) := by
    unfold buyer Y
    rw [numE_eq,hs]
    linear_combination (2^(k+d))*hb
  have right : loE f ⟨23+d,n,x⟩ k + den f k n*C =
      2^(k+d)*common f+G f*(g f k*(2*valueE d n x)) := by
    rw [lowerE f d n x k ha,D,← mul_assoc (G f),rel,pow_add 3 n 5]
    unfold C valueE
    ring
  have modulus : den f k n*M = G f*period f k n := by
    rw [D,T,← mul_assoc (G f),rel,pow_add 3 n 5,pow_add 3 n 20]
    unfold M
    ring
  change CRTE f ⟨23+d,n,x⟩ k z ↔ _
  unfold CRTE
  dsimp only
  rw [left,right,modulus]
  exact scale (show 0<G f by unfold G; positivity)

theorem X_pos : ∀ i : Fin 5, 0 < X (families i) := by decide +kernel

/-- Generic exclusion: if the exit's value has ternary valuation `jj` with unit `s`,
and the resulting normalized digit `2^(j'+1) s mod 27` is a hole, the CRT class of the
exit is disjoint from the bank's union `U`. -/
theorem excludedE {i : Fin 5} {d n x k jj j' s z : ℕ}
    (hv : valueE d n x = 3^jj*s) (hs : ¬ 3 ∣ s) (hj : jj = j'+d) (hn : jj+3 ≤ n+20)
    (hb : (families i).base ≤ k+jj)
    (bad : 2^(j'+1)*s % 27 = 4 ∨ 2^(j'+1)*s % 27 = 10 ∨ 2^(j'+1)*s % 27 = 13)
    (hz : CRTE (families i) ⟨23+d,n,x⟩ k z) : ¬ U i z := by
  have H := (coordinateE i d n x k z).mp hz
  have Y0 : Y (families i) z ≠ 0 := by
    unfold Y
    have := X_pos i
    omega
  obtain ⟨p,u,hu,hy⟩ := Nat.exists_eq_pow_mul_and_not_dvd Y0 3 (by decide)
  have vf : (families i).v ≤ (families i).w := (data i).2.1
  obtain ⟨q,hq⟩ : ∃ q, q = (families i).w-(families i).v+k+jj := ⟨_,rfl⟩
  have H2 : 3^p*(2^(k+d)*u) ≡ 3^q*(2*s) [MOD 3^(q+(n+20-jj))] := by
    have e1 : 3^p*(2^(k+d)*u) = 2^(k+d)*Y (families i) z := by rw [hy]; ring
    have e2 : 3^q*(2*s) = g (families i) k*(2*valueE d n x) := by
      unfold g
      rw [hv,hq,pow_add 3 ((families i).w-(families i).v+k) jj]
      ring
    have e3 : q+(n+20-jj) = (families i).w-(families i).v+k+n+20 := by omega
    rw [e1,e2,e3]
    have P : period (families i) k n = 3^((families i).w-(families i).v+k+n+20) := rfl
    rw [← P]
    exact H
  obtain ⟨pq,cong⟩ := (normalize (j:=j') hu hs (show 0 < n+20-jj by omega)).mp H2
  obtain ⟨r,hr⟩ : ∃ r, r = k+jj-(families i).base := ⟨_,rfl⟩
  have dr : depth i r = q := by
    unfold depth
    omega
  have hy' : Y (families i) z = 3^depth i r*u := by rw [dr,← pq]; exact hy
  have nr : BankShellTest.normalized i r u = 2^(k+d+j')*u := by
    unfold BankShellTest.normalized
    congr 2
    omega
  have m27 : BankShellTest.normalized i r u % 27 = 2^(j'+1)*s % 27 := by
    rw [nr]
    exact cong.of_dvd (pow_dvd_pow 3 (show 3 ≤ n+20-jj by omega))
  exact BankDigitObstruction.excluded hu hy' (m27 ▸ bad)

/-- **The hole-exit classes are new.** Every owner index `z` bought by
`HoleExitPurchases.purchase i j t` lies outside the bank's union `BankRayDensity.U i`. -/
theorem not_bank (i : Fin 5) (j : Fin 3) (t : Fin 3) (z : ℕ)
    (hz : CRTE (families i) (holeExits j) (kmin j i + t.val) z) : ¬ U i z := by
  fin_cases j
  · exact excludedE (i:=i) (k:=kmin 0 i + t.val) (z:=z) (d:=1) (n:=11) (x:=651869) (jj:=2) (j':=1) (s:=18433374279787)
      (by unfold valueE; norm_num) (by norm_num) rfl (by norm_num)
      (le_trans (show (families i).base ≤ kmin 0 i + 2 by fin_cases i <;> decide) (by omega)) (by norm_num) hz
  · exact excludedE (i:=i) (k:=kmin 1 i + t.val) (z:=z) (d:=0) (n:=13) (x:=5589701) (jj:=0) (j':=0) (s:=1493102173595099)
      (by unfold valueE; norm_num) (by norm_num) rfl (by norm_num)
      (le_trans (show (families i).base ≤ kmin 1 i + 0 by fin_cases i <;> decide) (by omega)) (by norm_num) hz
  · exact excludedE (i:=i) (k:=kmin 2 i + t.val) (z:=z) (d:=0) (n:=9) (x:=124933) (jj:=2) (j':=2) (s:=2048158543955)
      (by unfold valueE; norm_num) (by norm_num) rfl (by norm_num)
      (le_trans (show (families i).base ≤ kmin 2 i + 2 by fin_cases i <;> decide) (by omega)) (by norm_num) hz

/-- Combined: on each hole-exit class, every Row314 location over the buyer is
`Paid old`, and the class is disjoint from the bank's union. -/
theorem paid_outside_bank (i : Fin 5) (j : Fin 3) (t : Fin 3) :
    let f := families i
    let e := holeExits j
    let k := kmin j i + t.val
    ∃ r : ℕ, r < period f k e.n ∧
      ∀ z, z % period f k e.n = r → ¬ U i z ∧
        ∀ l, Row314CommonRank.parent l = buyer f z →
          Row314CommonRank.Paid Row314PrepaidFrontier.old l := by
  obtain ⟨r,hr,H,P⟩ := HoleExitPurchases.purchase i j t
  refine ⟨r,hr,fun z hz => ⟨not_bank i j t z ((H z).mpr hz),?_⟩⟩
  obtain ⟨_,_,_,_,pay⟩ := P z hz
  exact pay

#print axioms not_bank
#print axioms paid_outside_bank
end CollatzConjecture.HoleExitNotBank
