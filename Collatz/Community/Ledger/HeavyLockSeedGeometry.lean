import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockUniversalRectangles
namespace CollatzConjecture.HeavyLockNegativeCompression
open Function HeavyLockSignedTrace
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

private theorem fixed (k : ℕ) : ctrl^[k] (-729)= -729 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih];decide
private theorem odds (k : ℕ) : prod (-729) k=(3:ℤ)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,show ctrl (-729) = -729 by decide,ih,show gain (-729)=3 by decide,pow_succ]

/-- If both positive starts are obtained by moving the same signed centre
by 3^k and 2^k copies of a shared displacement, a centre reaching −1
gives a direct ordinary meeting. -/
theorem compress {b d m j k : ℕ} {w : ℤ}
    (source : (b:ℤ)+(m:ℤ)=(2:ℤ)^j*3^k*w)
    (helper : (d:ℤ)+(m:ℤ)=(2:ℤ)^j*2^k*w)
    (lands : ctrl^[j] (-729*(m:ℤ))= -729) :
    shortcutStep^[j] b=shortcutStep^[j+k] d := by
  have hB : 729*(b:ℤ)= -729*(m:ℤ)+2^j*(729*3^k*w) := by linear_combination (729:ℤ)*source
  have hD : 729*(d:ℤ)= -729*(m:ℤ)+2^j*(729*2^k*w) := by linear_combination (729:ℤ)*helper
  have B:=trace hB
  have D:=trace hD
  rw [lands] at B D
  have run : 729*((shortcutStep^[j] d:ℕ):ℤ)= -729+2^k*(729*prod (-729*(m:ℤ)) j*w) := by
    rw [D];ring
  have last:=trace run
  rw [fixed,odds] at last
  have eq : ((shortcutStep^[j] b:ℕ):ℤ)=((shortcutStep^[k] (shortcutStep^[j] d):ℕ):ℤ) := by
    have same : (729:ℤ)*(shortcutStep^[j] b:ℕ)=729*(shortcutStep^[k] (shortcutStep^[j] d):ℕ) := by
      rw [B,last];ring
    omega
  rw [Nat.add_comm,iterate_add_apply]
  exact_mod_cast eq

theorem arm {b d m i J k u : ℕ} (left : b+m=2^J*3^k*u)
    (right : d+m=2^J*2^k*u) (small : i≤J)
    (lands : ctrl^[i] (-729*(m:ℤ))= -729) :
    shortcutStep^[i] b=shortcutStep^[i+k] d := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le small
  apply compress (m:=m) (w:=(2:ℤ)^s*u) _ _ lands
  · have e : (b:ℤ)+m=2^(i+s)*3^k*u := by exact_mod_cast left
    rw [e,pow_add];ring
  · have e : (d:ℤ)+m=2^(i+s)*2^k*u := by exact_mod_cast right
    rw [e,pow_add];ring

theorem both {b d m i j J k u : ℕ} (bp : 0<b) (dp : 0<d)
    (B : b+m=2^J*3^k*u) (D : d+m=2^J*2^k*u) (lo : i≤J) (hi : j≤J)
    (l : ctrl^[i] (-729*(m:ℤ))= -729)
    (r : ctrl^[j] (-729*((9*m+1:ℕ):ℤ))= -729) :
    shortcutStep^[i] b=shortcutStep^[i+k] d ∧
    shortcutStep^[j] (9*b-1)=shortcutStep^[j+k] (9*d-1) := by
  refine ⟨arm B D lo l,arm (u:=9*u) ?_ ?_ hi r⟩
  · calc
      9*b-1+(9*m+1)=9*(b+m) := by omega
      _=2^J*3^k*(9*u) := by rw [B];ring
  · calc
      9*d-1+(9*m+1)=9*(d+m) := by omega
      _=2^J*2^k*(9*u) := by rw [D];ring

theorem discount {b d m J u k cap : ℕ} (positive : 0<u) (base : 1≤cap)
    (shrink : cap*2^k<3^k) (B : b+m=2^J*3^k*u) (D : d+m=2^J*2^k*u) :
    cap*d < b := by
  have bound : cap*(d+m)<b+m := by
    rw [B,D]
    have h:=Nat.mul_lt_mul_of_pos_left shrink (by positivity : 0<2^J*u)
    linear_combination h
  have mm : m≤cap*m := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add] at bound;omega

theorem universal_factor : (2:ℕ)^1137*2^2000<3^2000 := by decide +kernel
#print axioms both
#print axioms discount
end CollatzConjecture.HeavyLockNegativeCompression

namespace CollatzConjecture.HeavyLockSeedGeometry
open Function HeavyLockSignedTrace HeavyLockNegativeCompression
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 25000

structure Seed where
  upperSide : Bool
  atDepth : ℕ
  base : ℕ
  period : ℕ
  back : ℕ
  shift : ℕ
  leftClock : ℕ
  rightClock : ℕ
  deriving DecidableEq

def J (x : Seed) := max (x.atDepth+1) (max x.leftClock x.rightClock)
def E0 (x : Seed) := if x.upperSide then 940 else 112
def slope (x : Seed) := if x.upperSide then 6561 else 729
def b (x : Seed) (w : ℕ) := 82+576*(x.base+x.period*w)
def e (x : Seed) (w : ℕ) := E0 x+slope x*(x.base+x.period*w)
def Valid (x : Seed) : Prop :=
  0<x.period ∧ b x 0+x.shift=576*x.period*x.back ∧
  e x 0 ≡ 2^x.atDepth+slope x*x.period*x.back [MOD 2^(x.atDepth+1)] ∧
  ctrl^[x.leftClock] (-729*(x.shift:ℤ)) = -729 ∧
  ctrl^[x.rightClock] (-729*((9*x.shift+1:ℕ):ℤ)) = -729
instance (x : Seed) : Decidable (Valid x) := by unfold Valid;infer_instance

private theorem addr {x : Seed} (v : Valid x) {z : ℕ} (h : x.back≤z) :
    b x (z-x.back)+x.shift=576*x.period*z := by
  have ds : z-x.back+x.back=z := Nat.sub_add_cancel h
  have eq:=v.2.1
  unfold b at *
  simp only [Nat.mul_zero,Nat.add_zero] at eq
  calc
    _ = 576*x.period*(z-x.back)+(82+576*x.base+x.shift) := by ring
    _ = 576*x.period*z := by rw [eq,←Nat.mul_add,ds]

private theorem exact_phase {x : Seed} (v : Valid x) {n : ℕ} (h : x.back≤n)
    (align : 2^(x.atDepth+1)∣n) : e x (n-x.back)%2^(x.atDepth+1)=2^x.atDepth := by
  let M:=2^(x.atDepth+1)
  have p : n≡0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr align
  have p' : slope x*x.period*(n-x.back+x.back) ≡ 0 [MOD M] := by
    rw [Nat.sub_add_cancel h]; simpa using p.mul_left (slope x*x.period)
  have sum : e x (n-x.back)+slope x*x.period*x.back ≡ e x 0 [MOD M] := by
    calc
      _ = e x 0+slope x*x.period*(n-x.back+x.back) := by unfold e;ring
      _ ≡ e x 0+0 [MOD M] := p'.add_left _
      _ = e x 0 := Nat.add_zero _
  have whole := sum.trans v.2.2.1
  have residue := Nat.ModEq.add_right_cancel' (slope x*x.period*x.back) whole
  apply Nat.mod_eq_of_modEq residue
  change 2^x.atDepth<2^(x.atDepth+1)
  rw [pow_succ];have := Nat.two_pow_pos x.atDepth;omega

private theorem bounds {b floor n : ℕ} (h : b+floor+1≤n) : b≤n ∧ floor≤n-b := by omega

theorem purchase {x : Seed} (v : Valid x) (floor : ℕ) :
    ∃ t u, floor≤t ∧ floor≤u ∧
    e x t%2^(x.atDepth+1)=2^x.atDepth ∧
    2^1137*b x u < b x t ∧
    shortcutStep^[x.leftClock] (b x t) = shortcutStep^[x.leftClock+2000] (b x u) ∧
    shortcutStep^[x.rightClock] (9*b x t-1) = shortcutStep^[x.rightClock+2000] (9*b x u-1) := by
  let w:=x.back+floor+1
  let n:=2^(J x)*3^2000*w
  let d:=2^(J x)*2^2000*w
  have wp : 0<w := by dsimp [w];omega
  have nw : w≤n := by
    apply Nat.le_mul_of_pos_left _ (by positivity : 0<2^(J x)*3^2000)
  have dw : w≤d := by
    apply Nat.le_mul_of_pos_left _ (by positivity : 0<2^(J x)*2^2000)
  obtain ⟨hn,lowerN⟩:=bounds nw
  obtain ⟨hd,lowerD⟩:=bounds dw
  let U:=576*x.period*w
  have Upos : 0<U := Nat.mul_pos (Nat.mul_pos (by decide) v.1) wp
  have B : b x (n-x.back)+x.shift=2^(J x)*3^2000*U := by rw [addr v hn];dsimp [n,U];ring
  have D : b x (d-x.back)+x.shift=2^(J x)*2^2000*U := by rw [addr v hd];dsimp [d,U];ring
  have bp : 0<b x (n-x.back) := by unfold b;omega
  have dp : 0<b x (d-x.back) := by unfold b;omega
  have pair:=both bp dp B D (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..) : x.leftClock≤J x)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..) : x.rightClock≤J x) v.2.2.2.1 v.2.2.2.2
  have z : 2^(x.atDepth+1) ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_max_left ..)) _) _
  exact ⟨_,_,lowerN,lowerD,exact_phase v hn z,
    discount Upos (by decide) universal_factor B D,pair⟩

#print axioms purchase
end CollatzConjecture.HeavyLockSeedGeometry
