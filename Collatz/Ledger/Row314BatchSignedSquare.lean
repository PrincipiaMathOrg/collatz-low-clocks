import Collatz.Ledger.Row314BatchRationalSquare
import Collatz.Ledger.Row314RationalOrientedPeriod
import Collatz.Ledger.Row314OrientedSquareCorners

namespace CollatzConjecture.Row314BatchSignedSquare
open Row314BatchRationalReturns (Returns)
open Row314RationalOrbitSquare (Contacts contacts_repeated)
open Row314BatchRationalSquare (Covered)
open Row314BatchShieldCrossed (cost)
open Row314BatchRationalDiscount (cap)
open Row314BatchRationalSquareBudget (coordinates point cheaper)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

/-- Every pair of nonempty signed rational returns supplies an infinite
    progression of funded original comparisons. Either arm can be reversed. -/
theorem progression {a stride d j k p r o s : ℕ} {v : ℤ}
    (positive : 0<d) (six : Nat.Coprime d 6)
    (lower : Returns d ((d:ℤ)*a+(stride:ℤ)*v) j p o)
    (upper : Returns d (9*((d:ℤ)*a+(stride:ℤ)*v)-d) k r s)
    (lp : 0<p) (up : 0<r)
    (apos : 0<a) (step : 0<stride) (ray : ∀ b, (a+stride*b)%576=82) :
    ∃ h u : ℕ, 0<h ∧ ∀ z : ℕ, ∀ extra : ℕ → Prop,
      Covered (cost extra) (a+stride*(u+h*z)) := by
  obtain ⟨n,_,lf,l2,l3⟩ := Row314RationalOrientedPeriod.period (o:=o) positive six lp
  obtain ⟨m,_,uf,u2,u3⟩ := Row314RationalOrientedPeriod.period (o:=s) positive six up
  let H := max j k
  let I : ℕ := 2^H
  let A : ℕ := 2^(p*n)
  let B : ℕ := 3^(o*n)
  let C : ℕ := 2^(r*m)
  let D : ℕ := 3^(s*m)
  let head := I*max A B*max C D
  let L := I*min A B*max C D
  let U := I*max A B*min C D
  let F := I*min A B*min C D
  have ip : 0<I := Nat.two_pow_pos H
  have ab : 0 < max A B := (Nat.two_pow_pos _).trans_le (le_max_left A B)
  have cd : 0 < max C D := (Nat.two_pow_pos _).trans_le (le_max_left C D)
  have headpos := Nat.mul_pos (Nat.mul_pos ip ab) cd
  obtain ⟨fl,fu,ff⟩ := Row314OrientedSquareCorners.margins ip ab cd lf uf
  obtain ⟨b,hb⟩ := Nat.coprime_two_right.mp (six.coprime_dvd_right (by decide : 2 ∣ 6))
  have odd : (d:ℤ)%2=1 := by omega
  obtain ⟨w,u,coordinate⟩ := coordinates (d:=(d:ℤ)) (by exact_mod_cast positive) odd v H
  let N := cap*(a+stride*u L)+cap*(a+stride*u U)+cap*(a+stride*u F)+1
  refine ⟨head,u head+head*N,headpos,?_⟩
  intro z extra
  let t := N+z
  let X := fun b : ℕ => a+stride*(u b+b*t)
  have orig : a+stride*(u head+head*N+head*z)=X head := by dsimp only [X,t]; ring
  rw [orig]
  have pos (b : ℕ) : 0<X b := Nat.add_pos_left apos _
  have unit (b : ℕ) : X b%9=1 := by have : X b%576=82 := ray _; omega
  have rep {g h : ℕ} (gp : 0<g) (hp : 0<h) (gc : g ≡ 1 [MOD d]) (hc : h ≡ 1 [MOD d]) :
      (d:ℤ)*(X (I*g*h):ℤ)=(d:ℤ)*a+(stride:ℤ)*v+(↑(I*g*h):ℤ)*((stride:ℤ)*(w+(d:ℤ)*(t:ℤ))) := by
    have congr : I*g*h ≡ I [MOD d] := by
      simpa only [mul_one] using ((Nat.ModEq.refl I).mul gc).mul hc
    have div : (d:ℤ) ∣ (2:ℤ)^H-((I*g*h:ℕ):ℤ) := by
      simpa only [I,Nat.cast_pow,Nat.cast_ofNat] using Nat.modEq_iff_dvd.mp congr
    exact point (a:=a) (s:=stride) (coordinate _ (Nat.mul_pos (Nat.mul_pos ip gp) hp) div) t
  have natural : Contacts (X (I*A*C)) (X (I*B*C)) (X (I*A*D)) (X (I*B*D)) := by
    apply contacts_repeated (H:=H) (w:=(stride:ℤ)*(w+(d:ℤ)*(t:ℤ))) odd lower upper n m
      (le_max_left j k) (le_max_right j k) (pos _) (pos _) (pos _) (pos _)
    · rw [rep (g:=A) (h:=C) (Nat.two_pow_pos _) (Nat.two_pow_pos _) l2 u2]
      simp only [I,A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    · rw [rep (g:=B) (h:=C) (by dsimp [B]; positivity) (Nat.two_pow_pos _) l3 u2]
      simp only [I,B,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
      ring
    · rw [rep (g:=A) (h:=D) (Nat.two_pow_pos _) (by dsimp [D]; positivity) l2 u3]
      simp only [I,A,D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    · rw [rep (g:=B) (h:=D) (by dsimp [B]; positivity) (by dsimp [D]; positivity) l3 u3]
      simp only [I,B,D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
      ring
  have sq := Row314OrientedSquareCorners.orient (F:=fun g h => X (I*g*h)) natural
  refine ⟨_,_,_,sq,⟨pos _,unit _,?_⟩,⟨pos _,unit _,?_⟩,pos _,unit _,?_⟩
  · exact cheaper ray step fl (show cap*(a+stride*u L)<t by dsimp only [t,N]; omega) extra
  · exact cheaper ray step fu (show cap*(a+stride*u U)<t by dsimp only [t,N]; omega) extra
  · exact cheaper ray step ff (show cap*(a+stride*u F)<t by dsimp only [t,N]; omega) extra

/-- The lower denominator-eleven cycle contracts by 9/64. The upper
    cycle expands by 27/16, so its orbit meetings are used backwards. -/
theorem phase11 : ∃ h u : ℕ, 0<h ∧ ∀ z : ℕ, ∀ extra : ℕ → Prop,
    Covered (cost extra) (82+576*(u+h*z)) :=
  progression (d:=11) (v:= -75) (j:=35) (p:=6) (o:=2) (k:=36) (r:=4) (s:=3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (fun b => by omega)

#print axioms progression
#print axioms phase11
end CollatzConjecture.Row314BatchSignedSquare
