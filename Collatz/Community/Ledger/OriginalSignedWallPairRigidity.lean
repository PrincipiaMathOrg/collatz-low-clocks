import Collatz.Community.Ledger.OriginalReturnClockBarrier

/-!
# Two original pairs cannot shrink within the same negative-center prefixes

The signed lower center of B+6 reaches the fixed point -1 in four steps.
Its upper center is on a different cycle, of length eleven and odd gain
3^7. Comparing four actual forward endpoints while both parents still
have eight spare binary digits recovers both signed states, the remaining
binary depths and the odd factors. A common clock displacement would need
to have the slopes of both cycles. Only the zero displacement has them.
-/
namespace CollatzConjecture.OriginalSignedWallPairRigidity

open Function
open private mag gain shift gain_odd gain_add low_at high_block gain_one val
  lows highs stays cut center_bound from Collatz.Community.Ledger.OriginalReturnClockBarrier
local notation "T" => shortcutStep

private theorem equal_leg {x y a b d g w z i j : ℕ}
    (xform : x+a=2^d*w) (yform : y+b=2^g*z) (ow : Odd w) (oz : Odd z)
    (id : i+8≤d) (jg : j+8≤g) (ca : mag^[i] a<256) (cb : mag^[j] b<256)
    (hit : T^[i] x=T^[j] y) :
    mag^[i] a=mag^[j] b ∧ d-i=g-j ∧ gain i a*w=gain j b*z := by
  have first:=shift xform i (by omega)
  have second:=shift yform j (by omega)
  rw [hit] at first
  have du : 256∣T^[j] y+mag^[i] a := by
    rw [first]
    exact (pow_dvd_pow 2 (by omega : 8≤d-i)).trans (dvd_mul_right _ _)
  have dv : 256∣T^[j] y+mag^[j] b := by
    rw [second]
    exact (pow_dvd_pow 2 (by omega : 8≤g-j)).trans (dvd_mul_right _ _)
  have same : mag^[i] a=mag^[j] b := by
    obtain ⟨e,he⟩ := du
    obtain ⟨f,hf⟩ := dv
    omega
  rw [same] at first
  have height : d-i=g-j := (val ((gain_odd i a).mul ow) first).symm.trans
    (val ((gain_odd j b).mul oz) second)
  rw [height] at first
  exact ⟨same,height,Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(g-j)) (first.symm.trans second)⟩

private theorem small_low (i : ℕ) : mag^[i] 6<256 := by
  have bound : lows.all (fun a => decide (a<256))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp bound _ (stays lows (by decide) (a:=6) (by decide) i))

private theorem small_high (i : ℕ) : mag^[i] 55<256 := by
  have lim:=center_bound (stays highs (by decide) (a:=55) (by decide) i)
  omega

private theorem low_repeat {j D : ℕ} (pos : 0<D) (same : mag^[j+D] 6=mag^[j] 6) :
    gain (j+D) 6=gain j 6*3^D := by
  have long : 4≤j := by
    by_contra! early
    by_cases later : 4≤j+D
    · have atOne : mag^[j+D] 6=1 := by
        rw [show j+D=4+(j+D-4) by omega,low_at]
      rw [atOne] at same
      interval_cases j <;> revert same <;> decide
    · let k:=j+D
      have jk : j<k := by dsimp only [k];omega
      have kk : k<4 := by dsimp only [k];omega
      change mag^[k] 6=mag^[j] 6 at same
      have distinct : ∀ x∈List.range 4, ∀ y∈List.range 4, x<y → mag^[x] 6≠mag^[y] 6 := by decide
      exact distinct j (List.mem_range.mpr early) k (List.mem_range.mpr kk) jk same.symm
  rw [gain_add]
  have s : mag^[j] 6=1 := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le long
    exact low_at e
  rw [s,gain_one]

private theorem high_residue (i : ℕ) : mag^[i] 55=mag^[i%11] 55 := by
  calc _ = mag^[i%11+11*(i/11)] 55 := by rw [show i%11+11*(i/11)=i by omega]
       _ = _ := by rw [iterate_add_apply,(high_block _).1]

private theorem high_repeat {j D : ℕ} (same : mag^[j+D] 55=mag^[j] 55) :
    ∃ r, D=11*r ∧ gain (j+D) 55=gain j 55*2187^r := by
  rw [high_residue (j+D),high_residue j] at same
  have unique : ∀ x∈List.range 11, ∀ y∈List.range 11, mag^[x] 55=mag^[y] 55 → x=y := by decide
  have eq:=unique ((j+D)%11) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (j%11) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) same
  let r:=(j+D)/11-j/11
  have div : D=11*r := by dsimp only [r];omega
  refine ⟨r,div,?_⟩
  rw [show j+D=11*r+j by omega,gain_add,(high_block r).1,(high_block r).2]
  ring

private theorem gain_pos (i a : ℕ) : 0<gain i a := by
  have := Nat.odd_iff.mp (gain_odd i a)
  omega

private theorem gap_zero {w z j l D : ℕ} (wp : 0<w)
    (ml : mag^[j+D] 6=mag^[j] 6) (mh : mag^[l+D] 55=mag^[l] 55)
    (lo : gain (j+D) 6*w=gain j 6*z)
    (hi : gain (l+D) 55*(9*w)=gain l 55*(9*z)) : D=0 := by
  by_contra! positive
  have pos : 0<D := by omega
  obtain ⟨r,div,upper⟩ := high_repeat mh
  rw [low_repeat pos ml,Nat.mul_assoc] at lo
  have one:=Nat.eq_of_mul_eq_mul_left (gain_pos j 6) lo
  rw [upper,Nat.mul_assoc] at hi
  have two:=Nat.eq_of_mul_eq_mul_left (gain_pos l 55) hi
  have nine : 9*(2187^r*w)=9*z := by calc
    _ = 2187^r*(9*w) := by ring
    _ = _ := two
  have same:=Nat.eq_of_mul_eq_mul_right wp (one.trans (Nat.eq_of_mul_eq_mul_left (by decide : 0<9) nine).symm)
  have lower : 3^(7*r)<3^D := Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) (by omega)
  rw [pow_mul] at lower
  change 2187^r<3^D at lower
  omega

private theorem cofactor {d g w z i j k l : ℕ} (dw : 0<w) (zw : 0<z)
    (id : i≤d) (jg : j≤g) (kd : k≤d) (lg : l≤g)
    (lo : mag^[i] 6=mag^[j] 6 ∧ d-i=g-j ∧ gain i 6*w=gain j 6*z)
    (hi : mag^[k] 55=mag^[l] 55 ∧ d-k=g-l ∧ gain k 55*(9*w)=gain l 55*(9*z)) :
    d=g ∧ w=z ∧ i=j ∧ k=l := by
  obtain ⟨ml,vl,sl⟩:=lo
  obtain ⟨mh,vh,sh⟩:=hi
  have DG : d=g := by
    rcases le_total g d with gd|dg
    · let D:=d-g
      have ij : i=j+D := by dsimp only [D];omega
      have kl : k=l+D := by dsimp only [D];omega
      rw [ij] at ml sl
      rw [kl] at mh sh
      have zero:=gap_zero dw ml mh sl sh
      dsimp only [D] at zero
      omega
    · let D:=g-d
      have ij : j=i+D := by dsimp only [D];omega
      have kl : l=k+D := by dsimp only [D];omega
      rw [ij] at ml sl
      rw [kl] at mh sh
      have zero:=gap_zero zw ml.symm mh.symm sl.symm sh.symm
      dsimp only [D] at zero
      omega
  have ij : i=j := by omega
  rw [ij] at sl
  exact ⟨DG,Nat.eq_of_mul_eq_mul_left (gain_pos j 6) sl,ij,by omega⟩

/-- Any four-clock comparison between two parents at the same signed
center is diagonal while both clocks at each parent retain eight binary
digits. No affine relationship between the two parents is assumed. -/
theorem rigidity {B C d g w z i j k l : ℕ} {rev : Bool} (bp : 0<B) (cp : 0<C)
    (row : B+6=2^d*w) (child : C+6=2^g*z) (ow : Odd w) (oz : Odd z)
    (id : i+8≤d) (kd : k+8≤d) (jg : j+8≤g) (lg : l+8≤g) :
    (T^[i] B=T^[j] (if rev then 9*C-1 else C) ∧
     T^[k] (9*B-1)=T^[l] (if rev then C else 9*C-1)) ↔
      rev=false ∧ B=C ∧ i=j ∧ k=l := by
  have high {x d v : ℕ} (pos : 0<x) (form : x+6=2^d*v) : 9*x-1+55=2^d*(9*v) := by
    rw [show 9*x-1+55=9*(x+6) by omega,form];ring
  have oh : Odd (9*w) := (by decide : Odd (9:ℕ)).mul ow
  have zh : Odd (9*z) := (by decide : Odd (9:ℕ)).mul oz
  constructor
  · rintro ⟨left,right⟩
    cases rev
    · simp only [Bool.false_eq_true,ite_false] at left right
      have a:=equal_leg row child ow oz id jg (small_low i) (small_low j) left
      have b:=equal_leg (high bp row) (high cp child) oh zh kd lg (small_high k) (small_high l) right
      obtain ⟨rfl,rfl,ij,kl⟩:=cofactor ow.pos oz.pos (by omega) (by omega) (by omega) (by omega) a b
      exact ⟨rfl,by omega,ij,kl⟩
    · simp only [ite_true] at left
      have a:=(equal_leg row (high cp child) ow zh id jg (small_low i) (small_high j) left).1
      exact False.elim ((cut i j).1 (congrArg (fun n : ℕ => n%128) a))
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl⟩

#print axioms rigidity
end CollatzConjecture.OriginalSignedWallPairRigidity
