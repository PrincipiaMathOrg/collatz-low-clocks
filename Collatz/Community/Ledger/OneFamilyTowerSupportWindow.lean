import Collatz.Community.Ledger.OneFamilySparseNeverDrops
import Collatz.Community.Ledger.TrivialCycleLadder
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# Secondary tower depth on the genuine one-family paper support

The deep support classifier leaves three candidate sources. Two reach a
dyadic predecessor of the same tower value Y=3^(d+2)w−1. The third approaches
−80/81 in its cofactor coordinate and reaches the ordinary 1-cycle word after
eleven steps. A sufficiently long secondary dyadic window then pays a strict
descent at all three before their literal binary-length stopping budgets.
-/
namespace CollatzConjecture.OneFamilyTowerSupport
set_option maxHeartbeats 600000
open Function TriplingOneFamilySparseRequests

private theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

private theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

private theorem half_run (p x : ℕ) : shortcutStep^[p] (2^p*x)=x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iterate_succ_apply,show 2^(p+1)*x=2*(2^p*x) by ring,ss_even _ (by omega),
      show 2*(2^p*x)/2=2^p*x by omega,ih]

private theorem third_factor (d : ℕ) :
    3^(d+(3*(d/2)+3)) ≤ 2^d * 4^(3*(d/2)+3) := by
  let a:=d/2
  let e:=d%2
  have hd : d=2*a+e := by dsimp [a,e]; omega
  have he : e≤1 := by dsimp [e]; omega
  have tail : 27*3^e ≤ 64*2^e := by interval_cases e <;> decide
  have scale : (243:ℕ)^a ≤ 256^a := Nat.pow_le_pow_left (by decide) a
  change 3^(d+(3*a+3)) ≤ 2^d * 4^(3*a+3)
  calc 3^(d+(3*a+3))=243^a*(27*3^e) := by
         rw [show d+(3*a+3)=5*a+3+e by omega,Nat.pow_add,Nat.pow_add,Nat.pow_mul]; ring
       _ ≤ 256^a*(64*2^e) := Nat.mul_le_mul scale tail
       _ = 2^d*4^(3*a+3) := by
         rw [hd,Nat.pow_add 2,Nat.pow_mul,Nat.pow_add 4,Nat.pow_mul]
         rw [show (256:ℕ)^a=4^a*64^a by rw [←Nat.mul_pow]]
         ring

private theorem threshold_headroom (d w Y : ℕ) (hd : 23≤d) (hw : 0<w)
    (tower : Y+1=3^(d+2)*w) (deep : 2^(5*d+20) ∣ Y) :
    4*d+15 ≤ Nat.size (2^(d-2)*w-1) := by
  have bigY : 2^(5*d+20) ≤ Y := Nat.le_of_dvd (by
    have pow : 2≤3^(d+2) := by
      exact (by decide : 2≤3^1).trans (Nat.pow_le_pow_right (by decide : 0<_) (by omega))
    have := Nat.le_mul_of_pos_right (3^(d+2)) hw
    omega) deep
  have powerBound : 3^(d+2)*w ≤ 2^(2*d+4)*w := by
    rw [show 2*d+4=2*(d+2) by omega,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have split : (2:ℕ)^(5*d+20)=2^(2*d+4)*2^(3*d+16) := by rw [←Nat.pow_add]; congr 1; omega
  have wbig : 2^(3*d+16)<w := Nat.lt_of_mul_lt_mul_left (by rw [←split]; omega : 2^(2*d+4)*2^(3*d+16)<2^(2*d+4)*w)
  have prod := Nat.mul_lt_mul_of_pos_left wbig (by positivity : 0<2^(d-2))
  have eq : (2:ℕ)^(d-2)*2^(3*d+16)=2^(4*d+14) := by rw [←Nat.pow_add,show d-2+(3*d+16)=4*d+14 by omega]
  rw [eq] at prod
  have bits : 4*d+14 < Nat.size (2^(d-2)*w-1) := Nat.lt_size.mpr (by omega)
  omega

private theorem eleven (Z v : ℕ) (h : 81*Z+80=2048*v) :
    shortcutStep^[11] Z=1+v := by
  have eq : Z%2048=176 := by omega
  obtain ⟨a,rfl⟩ : ∃ a, Z=176+2048*a := ⟨Z/2048,by rw [←eq]; exact (Nat.mod_add_div _ _).symm⟩
  have block := shortcutIterate_add_pow 11 176 a
  have b0 : shortcutStep^[11] 176=8 := by decide +kernel
  have s0 : shortcutSlope 11 176=81 := by decide +kernel
  rw [b0,s0] at block
  change shortcutStep^[11] (176 + 2048*a) = 8+81*a at block
  rw [block]; omega


private theorem small_third (d w Y j b : ℕ) (hd : 23≤d) (hw : 0<w)
    (tower : Y+1=3^(d+2)*w) (jval : j=3*(d/2)+3)
    (scaled : Y=2^(11+2*j)*b) :
    1+3^j*b < 2^(d-2)*w-1 := by
  have work : (4^j)*(2048*(3^j*b)) ≤ 4^j*(9*(2^d*w)) := by
    calc (4^j)*(2048*(3^j*b)) = 3^j*Y := by
           rw [scaled,Nat.pow_add,Nat.pow_mul]; ring
         _ ≤ 3^j*(3^(d+2)*w) := Nat.mul_le_mul_left _ (by omega)
         _ = (3^(d+j))*(9*w) := by rw [Nat.pow_add, Nat.pow_add]; ring
         _ ≤ (2^d*4^j)*(9*w) := Nat.mul_le_mul_right _ (jval.symm ▸ third_factor d)
         _ = _ := by ring
  have le := Nat.le_of_mul_le_mul_left work (by positivity : 0<4^j)
  have F : (2:ℕ)^d*w=4*(2^(d-2)*w) := by
    have e : 2^d=2^(d-2)*2^2 := by rw [←Nat.pow_add]; congr 1; omega
    rw [e]; ring
  have lo : 4≤2^(d-2)*w :=
    (show 4≤2^(d-2) from Nat.pow_le_pow_right (by decide : 0<2) (show 2≤d-2 by omega)).trans
      (Nat.le_mul_of_pos_right _ hw)
  omega

private theorem cutoff_third (d w Y : ℕ) (hd : 23≤d) (hw : 0<w)
    (tower : Y+1=3^(d+2)*w) (deep : 2^(5*d+20) ∣ Y) :
    drops (2^(d-2)*w-1) (Nat.size (2^(d-2)*w-1)) (2^(d-2)*w-1)=true := by
  let j:=3*(d/2)+3
  have hj : 11+2*j ≤ 5*d+20 := by dsimp [j]; omega
  obtain ⟨b,hY⟩ : 2^(11+2*j) ∣ Y := (Nat.pow_dvd_pow _ hj).trans deep
  let Z:=3^(d-2)*w-1
  have Zrel : 81*Z+80=Y := by
    have p : 0<3^(d-2)*w := by positivity
    have eq : 3^(d+2)*w = 81*(3^(d-2)*w) := by
      rw [show d+2=(d-2)+4 by omega,Nat.pow_add]; ring
    dsimp [Z]
    omega
  have two : 2^(11+2*j)*b=2048*(4^j*b) := by rw [Nat.pow_add,Nat.pow_mul]; ring
  have low:=small_third d w Y j b hd hw tower rfl hY
  have steps : shortcutStep^[(2*j+11)+(d-2)] (2^(d-2)*w-1)=1+3^j*b := by
    rw [iterate_add_apply,adaptive_odd_shift _ _ hw,iterate_add_apply,eleven Z (4^j*b) (by omega),TrivialCycleLadder.ladder]
  refine (OneFamilySparseNeverDrops.drops_iff _ _ _).2 ⟨(2*j+11)+(d-2),?_,by rw [steps]; omega,by rw [steps];exact low⟩
  have size:=threshold_headroom d w Y hd hw tower deep
  dsimp [j]
  omega

private theorem shared_low (d w Y : ℕ) (hd : 23≤d) (hw : 0<w)
    (tower : Y+1=3^(d+2)*w) (deep : 2^(5*d+20) ∣ Y) :
    ∃ c>0, Y=2^(d+6)*c ∧ c<2^(d-2)*w-1 := by
  obtain ⟨c,hc⟩ : 2^(d+6) ∣ Y := (Nat.pow_dvd_pow _ (by omega)).trans deep
  have pow : 3^(d+2)*w ≤ 9*(4^d*w) := by
    calc 3^(d+2)*w = 9*(3^d*w) := by ring
         _ ≤ 9*(4^d*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d))
  have cf : 64*c < 9*(2^d*w) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
    calc 2^d*(64*c) = Y := by rw [hc,Nat.pow_add]; ring
         _ < 9*(4^d*w) := by omega
         _ = 2^d*(9*(2^d*w)) := by rw [show (4:ℕ)^d=2^d*2^d by rw [←Nat.mul_pow]]; ring
  have F : 2^d*w=4*(2^(d-2)*w) := by
    have e : 2^d=2^(d-2)*2^2 := by rw [←Nat.pow_add]; congr 1; omega
    rw [e]; ring
  have lo : 8≤2^(d-2)*w :=
    (show 8≤2^(d-2) from Nat.pow_le_pow_right (by decide : 0<2) (show 3≤d-2 by omega)).trans
      (Nat.le_mul_of_pos_right _ hw)
  have yPos : 0<Y := by
    have pw : 2≤3^(d+2) := (by decide : 2≤3^1).trans (Nat.pow_le_pow_right (by decide : 0<_) (by omega))
    have := Nat.le_mul_of_pos_right (3^(d+2)) hw
    omega
  refine ⟨c,?_,hc,by omega⟩
  by_contra hz
  have : c=0 := by omega
  simp [this] at hc; omega

private theorem first_entry (k : ℕ) : shortcutStep^[4] (576*k+39)=4*(243*k+17)-1 := by
  have eq := shortcutIterate_add_pow 4 39 (36*k)
  have b : shortcutStep^[4] 39=67 := by decide +kernel
  have s : shortcutSlope 4 39=27 := by decide +kernel
  rw [b,s,show 39+2^4*(36*k)=576*k+39 by ring] at eq
  omega

private theorem third_half (a v : ℕ) (eq : 3*a+2=4*v) : shortcutStep^[2] a=v := by
  change shortcutStep (shortcutStep a)=v
  rw [ss_even a (by omega),ss_odd (a/2) (by omega)]
  omega

private theorem cut_first_two (k d w Y : ℕ) (hd : 23≤d) (hw : 0<w)
    (row : 243*k+17=2^d*w) (tower : Y+1=3^(d+2)*w) (deep : 2^(5*d+20)∣Y) :
    (let x:=576*k+39; drops x (Nat.size x) x=true) ∧
    (let x:=486*k+33; drops x (Nat.size x) x=true) := by
  obtain ⟨c,hc,hscale,small⟩:=shared_low d w Y hd hw tower deep
  have f4 : (2:ℕ)^d*w=4*(2^(d-2)*w) := by
    have e : 2^d=2^(d-2)*2^2 := by rw [←Nat.pow_add]; congr 1; omega
    rw [e]; ring
  have x0 : 2^(d-2)*w-1 ≤ 576*k+39 := by omega
  have x1 : 2^(d-2)*w-1 ≤ 486*k+33 := by omega
  have size:=threshold_headroom d w Y hd hw tower deep
  have enter:=first_entry k
  have eq0 : 2^(d+2)*w=4*(243*k+17) := by rw [row]; ring
  rw [←eq0] at enter
  have track0 : shortcutStep^[(d+6)+((d+2)+4)] (576*k+39)=c := by
    rw [iterate_add_apply (f:=shortcutStep) (m:=d+6) (n:=(d+2)+4),iterate_add_apply (f:=shortcutStep) (m:=d+2) (n:=4) (x:=576*k+39),enter,adaptive_odd_shift _ _ hw,show 3^(d+2)*w-1=Y by omega,hscale,half_run]
  have eq1 : 486*k+33=2^(d+1)*w-1 := by
    have e : 2^(d+1)*w=2*(2^d*w) := by ring
    omega
  let A:=3^(d+1)*w-1
  have Ap : 0<3^(d+1)*w := by positivity
  have eqA : 3*A+2=4*(2^(d+4)*c) := by
    have e : 3^(d+2)*w=3*(3^(d+1)*w) := by ring
    have b : 2^(d+6)*c=4*(2^(d+4)*c) := by ring
    dsimp [A]; omega
  have track1 : shortcutStep^[(d+4)+(2+(d+1))] (486*k+33)=c := by
    rw [eq1,iterate_add_apply (f:=shortcutStep) (m:=d+4) (n:=2+(d+1)),iterate_add_apply (f:=shortcutStep) (m:=2) (n:=d+1),adaptive_odd_shift _ _ hw,third_half A _ eqA,half_run]
  constructor
  · apply (OneFamilySparseNeverDrops.drops_iff _ _ _).2
    have := Nat.size_le_size x0
    exact ⟨(d+6)+((d+2)+4),by omega,by rw [track0]; exact hc,by rw [track0]; omega⟩
  · apply (OneFamilySparseNeverDrops.drops_iff _ _ _).2
    have := Nat.size_le_size x1
    exact ⟨(d+4)+(2+(d+1)),by omega,by rw [track1]; exact hc,by rw [track1]; omega⟩

/-- If any of the three source tests survives to its original binary length,
the secondary dyadic exponent has a uniform linear upper bound. -/
theorem secondary_exponent_lt_of_three {k d w K : ℕ} (hd : 23≤d) (hw : 0<w)
    (row : 243*k+17=2^d*w) (retained :
      (let x:=576*k+39; drops x (Nat.size x) x=false) ∨
      (let x:=486*k+33; drops x (Nat.size x) x=false) ∨
      (let x:=(243*k+13)/4; drops x (Nat.size x) x=false))
    (secondary : 2^K∣3^(d+2)*w-1) : K<5*d+20 := by
  by_contra! large
  let Y:=3^(d+2)*w-1
  have pos : 0<3^(d+2)*w := by positivity
  have tower : Y+1=3^(d+2)*w := by dsimp [Y]; omega
  have deep : 2^(5*d+20)∣Y := (Nat.pow_dvd_pow _ large).trans secondary
  have ⟨d0,d1⟩:=cut_first_two k d w Y hd hw row tower deep
  have d2:=cutoff_third d w Y hd hw tower deep
  have f4 : (2:ℕ)^d*w=4*(2^(d-2)*w) := by
    have e : 2^d=2^(d-2)*2^2 := by rw [←Nat.pow_add]; congr 1; omega
    rw [e]; ring
  change (drops _ _ (576*k+39)=false) ∨ (drops _ _ (486*k+33)=false) ∨
    (drops _ _ ((243*k+13)/4)=false) at retained
  rw [show (243*k+13)/4=2^(d-2)*w-1 by omega] at retained
  rcases retained with a|a|a
  · exact Bool.noConfusion (d0.symm.trans a)
  · exact Bool.noConfusion (d1.symm.trans a)
  · exact Bool.noConfusion (d2.symm.trans a)

#print axioms secondary_exponent_lt_of_three
end CollatzConjecture.OneFamilyTowerSupport
