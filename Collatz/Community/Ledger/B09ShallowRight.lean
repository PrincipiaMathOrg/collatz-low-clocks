import Collatz.Community.Ledger.B09TritEscape

/-! On the signed prefix at depths two through five, the right label reduces
to the earlier interval. At depth three an odd residual parameter uses
two earlier positive-phase comparisons. No upper bound on W is needed. -/
namespace CollatzConjecture.B09ShallowRight
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))

private theorem residue {q D : ℕ} (a : ℕ) (h : 2^38 ∣ D*q+209)
    (cop : Nat.Coprime (2^38) D) (div : 2^38 ∣ D*a+209)
    (lt : a<2^38) : ∃ n, q=a+2^38*n := by
  have e : D*q ≡ D*a [MOD 2^38] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 209)
    ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr div).symm)
  have he : q ≡ a [MOD 2^38] := Nat.ModEq.cancel_left_of_coprime cop e
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt lt] at he
  exact ⟨q/2^38, by rw [←he]; exact (Nat.mod_add_div q (2^38)).symm⟩

include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

private theorem odd {B u : ℕ} (paid : Paid P B) (hu : u%2=1)
    (cost : 512*(14348907*u)<B) : P (14348907*u+2) ↔ P 1 := by
  obtain ⟨n,rfl⟩ : ∃ n, u=1+2*n := ⟨u/2,by clear * - hu;omega⟩
  have p := paid (4076864011+2^25*243*n) (by positivity)
    (by clear * - n; unfold Bottom;omega) (by linarith only [cost,Nat.zero_le n])
  have q := paid (7247758258+2^29*27*n) (by positivity)
    (by clear * - n; unfold Bottom;omega) (by linarith only [cost,Nat.zero_le n])
  have low := interval inv paid (show 0<1594323+2^1*1594323*n by positivity)
    (by linarith only [cost,Nat.zero_le n])
  rw [show 9*(4076864011+2^25*243*n)-1=36691776098+2^25*2187*n by
        clear * - n;omega,
      nf inv 25 4076864011 243 581130811 1162261467 n (by decide +kernel),
      nf inv 25 36691776098 2187 21523364 43046721 n (by decide +kernel)] at p
  rw [show 9*(7247758258+2^29*27*n)-1=65229824321+2^29*243*n by
        clear * - n;omega,
      nf inv 29 7247758258 27 2391485 4782969 n (by decide +kernel),
      nf inv 29 65229824321 243 581130811 1162261467 n (by decide +kernel)] at q
  rw [nf inv 1 1594323 1594323 2391485 4782969 n (by decide +kernel)] at low
  rw [show 14348907*(1+2*n)+2=14348909+2^1*14348907*n by ring,
      nf inv 1 14348909 14348907 21523364 43046721 n (by decide +kernel)]
  exact p.symm.trans (q.symm.trans low)

private theorem level2 {j q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^2*q)
    (div : 2^38 ∣ 3^(2+3)*q+209) : P q ↔ P 1 := by
  obtain ⟨n,rfl⟩ := residue 188907861973 div (by decide) (by decide +kernel) (by decide)
  clear div
  rw [show 188907861973+2^38*n=188907861973+2^37*2*n by ring,
      nf inv 37 188907861973 2 177501295 258280326 n (by decide +kernel)]
  apply interval inv paid (by positivity)
  unfold b9
  linarith only [scale, Nat.zero_le n]

private theorem level4 {j q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^4*q)
    (div : 2^38 ∣ 3^(4+3)*q+209) : P q ↔ P 1 := by
  obtain ⟨n,rfl⟩ := residue 265325679725 div (by decide) (by decide +kernel) (by decide)
  clear div
  rw [show 265325679725+2^38*n=265325679725+2^37*2*n by ring,
      nf inv 37 265325679725 2 6731231707 6973568802 n (by decide +kernel)]
  apply interval inv paid (by positivity)
  unfold b9
  linarith only [scale, Nat.zero_le n]

private theorem level5 {j q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q)
    (div : 2^38 ∣ 3^(5+3)*q+209) : P q ↔ P 1 := by
  obtain ⟨n,rfl⟩ := residue 180067862223 div (by decide) (by decide +kernel) (by decide)
  clear div
  rw [show 180067862223+2^38*n=180067862223+2^37*2*n by ring,
      nf inv 37 180067862223 2 13704800509 20920706406 n (by decide +kernel)]
  apply interval inv paid (by positivity)
  unfold b9
  linarith only [scale, Nat.zero_le n]

private theorem level3 {j q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^3*q)
    (div : 2^38 ∣ 3^(3+3)*q+209) : P q ↔ P 1 := by
  obtain ⟨n,rfl⟩ := residue 246221225287 div (by decide) (by decide +kernel) (by decide)
  clear div
  obtain ⟨r,hr⟩ : ∃ r, n=2*r ∨ n=2*r+1 := ⟨n/2,by clear * - n; omega⟩
  rcases hr with rfl|rfl
  · rw [show 246221225287+2^38*(2*r)=246221225287+2^38*2*r by ring,
        nf inv 38 246221225287 2 9369836273 20920706406 r (by decide +kernel),
        show 9369836273+20920706406*r=14348907*(653+1458*r)+2 by ring]
    apply odd inv paid (by clear * - r;omega)
    unfold b9
    linarith only [scale, Nat.zero_le r]
  · rw [show 246221225287+2^38*(2*r+1)=521099132231+2^39*1*r by ring,
        nf inv 39 521099132231 1 9915094738 10460353203 r (by decide +kernel)]
    apply interval inv paid (by positivity)
    unfold b9
    linarith only [scale, Nat.zero_le r]

theorem right {j b q g t h : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (large : 9≤h) (lo : 2≤b) (hi : b≤5) :
    P (48341+59049*j) ↔ P 1 := by
  have div : 2^38 ∣ 3^(b+3)*q+209 := by
    obtain ⟨k,hk⟩ := pow_dvd_pow 8 large
    refine ⟨k*t,?_⟩
    rw [show 3^(b+3)*q=9*(3^(b+1)*q) by ring]
    rw [hk] at entry
    linarith only [run,entry]
  rw [scale,shortcutLabel_two_pow_mul inv]
  clear run entry large
  rcases show b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega with rfl|rfl|rfl|rfl
  · exact level2 inv paid scale div
  · exact level3 inv paid scale div
  · exact level4 inv paid scale div
  · exact level5 inv paid scale div
#print axioms right
end CollatzConjecture.B09ShallowRight
