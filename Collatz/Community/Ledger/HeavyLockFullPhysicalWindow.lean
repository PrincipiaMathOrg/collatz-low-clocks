import Collatz.Community.Ledger.HeavyLockSeedWindow
import Mathlib.Data.Int.ModEq
namespace CollatzConjecture.HeavyLockResidueWindows
open Function
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def S (x : ℤ) : ℤ := if x%2=0 then x/2 else (3*x+1)/2
theorem agrees (n : ℕ) : (shortcutStep n:ℤ)=S n := by
  unfold shortcutStep S
  by_cases ev : n%2=0
  · have e : (n:ℤ)%2=0 := by exact_mod_cast ev
    rw [if_pos (Nat.even_iff.mpr ev),if_pos e]
    omega
  · have e : (n:ℤ)%2≠0 := by exact_mod_cast ev
    rw [if_neg (fun z=>ev (Nat.even_iff.mp z)),if_neg e]
    omega

theorem orbit (i n : ℕ) : ((shortcutStep^[i] n:ℕ):ℤ)=S^[i] n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',agrees,ih]

private theorem one {x y : ℤ} {k : ℕ} (same : x≡y [ZMOD (2:ℤ)^(k+1)]) :
    S x≡S y [ZMOD (2:ℤ)^k] := by
  obtain ⟨w,hw⟩:=Int.modEq_iff_dvd.mp same
  rw [pow_succ] at hw
  have H : y=x+2*(2^k*w) := by linear_combination hw
  have parity : x%2=y%2 := by omega
  unfold S
  rw [←parity]
  split
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨w,by omega⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨3*w,?_⟩
    have h : (2:ℤ)^k*(3*w)=3*(2^k*w) := by ring
    rw [h];omega

theorem propagate (j k : ℕ) {x y : ℤ} (same : x≡y [ZMOD (2:ℤ)^(k+j)]) :
    S^[j] x≡S^[j] y [ZMOD (2:ℤ)^k] := by
  induction j generalizing x y with
  | zero => simpa using same
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    apply ih (one (by simpa only [Nat.add_succ] using same))

theorem square_period (k : ℕ) : (3:ℤ)^(2^k)≡1 [ZMOD (2:ℤ)^(k+1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨u,hu⟩:=Int.modEq_iff_dvd.mp ih.symm
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    refine ⟨u+2^k*(u*u),?_⟩
    rw [show (2:ℕ)^(k+1)=2^k+2^k by rw [pow_succ];omega,pow_add]
    have h : (3:ℤ)^(2^k)=1+2^(k+1)*u := by omega
    rw [h,pow_succ,pow_succ];ring

theorem power_phase {k base : ℕ} (t : ℕ) :
    (3:ℤ)^(base+2^k*t) ≡ 3^base [ZMOD (2:ℤ)^(k+1)] := by
  rw [pow_add (3:ℤ) base (2^k*t),pow_mul (3:ℤ) (2^k) t]
  have h:=(square_period k).pow t
  simpa using h.mul_left ((3:ℤ)^base)


def bits : ℤ := 2^64
def close : ℤ := 2^24
def scan (x : ℤ) : ℕ→List ℤ
  | 0 => []
  | j+1 => x%bits :: scan (S x) j

theorem sample (x : ℤ) {i n : ℕ} (hi : i<n) :
    (S^[i] x)%bits ∈ scan x n := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      rw [iterate_succ_apply]
      exact List.mem_cons_of_mem _ (ih _ (by omega))

theorem early_mem {b m N n i : ℕ} {u : ℤ} (origin : (b:ℤ)+m=2^N*u)
    (head : i<n) (room : i+64≤N) :
    ((shortcutStep^[i] b:ℕ):ℤ)%bits ∈ scan (-(m:ℤ)) n := by
  rw [orbit]
  have div : (2:ℤ)^(64+i)∣2^N := pow_dvd_pow _ (by omega)
  have same : (b:ℤ)≡-(m:ℤ) [ZMOD (2:ℤ)^(64+i)] := by
    apply Int.modEq_iff_dvd.mpr
    have e : -(m:ℤ)-(b:ℤ)=2^N*(-u) := by linear_combination -origin
    rw [e];exact dvd_mul_of_dvd_left div _
  have pos : (S^[i] (b:ℤ))%bits=(S^[i] (-(m:ℤ)))%bits := propagate i 64 same
  rw [pos];exact sample _ head

theorem late_mem {b first i : ℕ} {rx : ℤ} (hi : i≤56)
    (start : ((shortcutStep^[first] b:ℕ):ℤ)≡rx [ZMOD (2:ℤ)^120]) :
    ((shortcutStep^[first+i] b:ℕ):ℤ)%bits ∈ scan rx 57 := by
  have old:=Int.ModEq.of_dvd (pow_dvd_pow (2:ℤ) (show 64+i≤120 by omega)) start
  have pos : (S^[i] ((shortcutStep^[first] b:ℕ):ℤ))%bits=(S^[i] rx)%bits := propagate i 64 old
  rw [Nat.add_comm,iterate_add_apply,orbit,pos]
  exact sample _ (by omega)

end CollatzConjecture.HeavyLockResidueWindows
namespace CollatzConjecture.HeavyLockWindowClassifier
open HeavyLockResidueWindows
set_option maxHeartbeats 5000000
set_option maxRecDepth 70000

def val (b i : ℕ) : ℤ := (shortcutStep^[i] b:ℕ)
def addr (x : ℤ) := x%bits
def clear (xs : List ℤ) := xs.all (fun x=>decide ((x+1)%close≠0))
def sep (xs ys : List ℤ) := xs.all (fun x=> !(ys.contains x))
def Good (a b c d : List ℤ) : Prop :=
  clear (a++b++c++d)=true ∧ sep a d=true ∧ sep b c=true ∧ sep c d=true
instance (a b c d : List ℤ) : Decidable (Good a b c d) := by unfold Good;infer_instance

private theorem distinct {xs ys : List ℤ} (s : sep xs ys=true) {u v : ℤ}
    (hu : addr u ∈ xs) (hv : addr v∈ys) : u≠v := by
  intro eq;subst v
  have := (List.all_eq_true.mp s) _ hu
  exact (show addr u∉ys by simpa using this) hv

private theorem clean {xs : List ℤ} (c : clear xs=true) {x : ℤ} (mem : addr x∈xs) :
    (x+1)%close≠0 := by
  have h:=of_decide_eq_true ((List.all_eq_true.mp c) _ mem)
  have small : close∣bits := by decide +kernel
  have eq : addr x≡x [ZMOD close] := Int.ModEq.of_dvd small (Int.mod_modEq x bits)
  exact fun bad=>h ((eq.add_right 1).trans (show x+1≡0 [ZMOD close] from by simpa [Int.ModEq] using bad))

inductive Zone (x : ℤ) (early finish : List ℤ) (before run : Prop) : Prop
  | head : before → addr x∈early → Zone x early finish before run
  | body : run → (x+1)%close=0 → Zone x early finish before run
  | tail : addr x∈finish → Zone x early finish before run

theorem classify {x y : ℤ} {a b c d : List ℤ} {h k p q : Prop}
    (good : Good a b c d)
    (l : Zone x a c h p) (r : Zone y b d k q)
    (short : h → k → x≠y)
    (run : p → q → x≠y) : x≠y := by
  have clA : addr x∈a → (x+1)%close≠0 := fun h=>clean good.1 (by simp [h])
  have clB : addr y∈b → (y+1)%close≠0 := fun h=>clean good.1 (by simp [h])
  have clC : addr x∈c → (x+1)%close≠0 := fun h=>clean good.1 (by simp [h])
  have clD : addr y∈d → (y+1)%close≠0 := fun h=>clean good.1 (by simp [h])
  cases l with
  | head ex hx =>
    cases r with
    | head ey hy => exact short ex ey
    | body _ hy => exact fun e=>clA hx (e ▸ hy)
    | tail hy => exact distinct good.2.1 hx hy
  | body px hx =>
    cases r with
    | head _ hy => exact fun e=>clB hy (e ▸ hx)
    | body py _ => exact run px py
    | tail hy => exact fun e=>clD hy (e ▸ hx)
  | tail hx =>
    cases r with
    | head _ hy => exact Ne.symm (distinct good.2.2.1 hy hx)
    | body _ hy => exact fun e=>clC hx (e ▸ hy)
    | tail hy => exact distinct good.2.2.2 hx hy

end CollatzConjecture.HeavyLockWindowClassifier
namespace CollatzConjecture.HeavyLockArmWindow
open Function HeavyLockSignedTrace HeavyLockWindowClassifier HeavyLockResidueWindows
private theorem fix (k : ℕ) : ctrl^[k] (-729)= -729 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih];decide
private theorem pow3 (k : ℕ) : prod (-729) k=(3:ℤ)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,show ctrl (-729) = -729 by decide,ih,show gain (-729)=3 by decide,pow_succ]

private theorem no_up {a b : ℕ} {p q : ℤ} (ord : a<b) (odd : Odd p) :
    (2:ℤ)^a*p ≠ 2^b*q := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ord)
  intro eq
  have t : (2:ℤ)^a*p=2^a*(2*(2^s*q)) := by rw [eq,pow_add,pow_succ];ring
  have same := mul_left_cancel₀ (by positivity : (2:ℤ)^a≠0) t
  obtain ⟨w,hw⟩:=odd
  omega

private theorem tail {n G i : ℕ} {a : ℤ} (start : (n:ℤ)+1=2^G*a) (hi : i≤G) :
    ((shortcutStep^[i] n:ℕ):ℤ)+1=(2:ℤ)^(G-i)*3^i*a := by
  have pow : (2:ℤ)^G=2^i*2^(G-i) := by rw [←pow_add,Nat.add_sub_of_le hi]
  have src : 729*(n:ℤ)= -729+2^i*(729*2^(G-i)*a) := by rw [pow] at start;linear_combination (729:ℤ)*start
  have tr:=trace src
  rw [fix,pow3] at tr
  have eq : (729:ℤ)*(((shortcutStep^[i] n:ℕ):ℤ)+1)=729*(2^(G-i)*3^i*a) := by linear_combination tr
  omega


set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 20000

theorem odd_run {b m N l i o v : ℕ} (start : (b:ℤ)+m=2^N*3^v)
    (land : ctrl^[l] (-729*(m:ℤ))= -729) (slope : prod (-729*(m:ℤ)) l=3^o)
    (early : l ≤ i) (late : i≤N) :
    val b i + 1 =2^(N-i)*(3:ℤ)^(i-l+o+v) := by
  have pw : (2:ℤ)^N = 2^l*2^(N-l) := by rw [←pow_add];congr 1;omega
  have src : 729*(b:ℤ)= -729*(m:ℤ)+2^l*(729*2^(N-l)*3^v) := by
    rw [pw] at start;linear_combination 729*start
  have tr:=trace src
  rw [land,slope] at tr
  have seed : ((shortcutStep^[l] b:ℕ):ℤ)+1=2^(N-l)*((3:ℤ)^(o+v)) := by
    rw [pow_add]
    have eq : 729*(((shortcutStep^[l] b:ℕ):ℤ)+1)=729*(2^(N-l)*(3^o*3^v)) := by linear_combination tr
    omega
  have tailv:=tail (G:=N-l) (i:=i-l) seed (by omega)
  rw [←iterate_add_apply,Nat.sub_add_cancel early,show N-l-(i-l)=N-i by omega] at tailv
  unfold val
  rw [tailv,show i-l+o+v=i-l+(o+v) by omega,pow_add (3:ℤ) (i-l) (o+v)]
  ring

theorem disjoint_runs {x y : ℤ} {N i j l r a b : ℕ} (il : l ≤ i) (jr : r≤j)
    (hi : i≤N) (hj : j≤N) (delta : a+r≠b+l)
    (X : x+1=2^(N-i)*(3:ℤ)^(i-l+a)) (Y : y+1=2^(N-j)*(3:ℤ)^(j-r+b)) : x≠y := by
  intro eq;subst y
  have both:=X.symm.trans Y
  have three : Odd (3:ℤ) := ⟨1,rfl⟩
  have ii : i=j := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with left|right
    · exact no_up (show N-j<N-i by omega) three.pow both.symm
    · exact no_up (show N-i<N-j by omega) three.pow both
  subst j
  have equal:=mul_left_cancel₀ (by positivity : (2:ℤ)^(N-i)≠0) both
  have exp := (pow_right_injective₀ (by decide : (0:ℤ)<3) (by decide : (3:ℤ)≠1)) equal
  omega

def endRef (land odds fee : ℕ) : ℤ := 2^23*(3:ℤ)^(8192-23-land+odds+fee)-1
def Lst (m land : ℕ) := scan (-(m:ℤ)) land
def End (land odds fee : ℕ) := scan (endRef land odds fee) 57

theorem zone {b m N l i o v t : ℕ} (shape : N=8192+2^128*t)
    (start : (b:ℤ)+m=2^N*3^v) (deadline : i≤N+32) (lim : l≤8000)
    (land : ctrl^[l] (-729*(m:ℤ))= -729) (slope : prod (-729*(m:ℤ)) l=3^o) :
    Zone (val b i) (Lst m l) (End l o v) (i<l) (l ≤ i ∧ i≤N) := by
  have wide : 8192≤N := by omega
  by_cases pre : i<l
  · exact .head pre (early_mem start pre (by omega))
  by_cases far : i<N-23
  · apply Zone.body ⟨by omega,by omega⟩
    have tr:=odd_run start land slope (show l ≤ i by omega) (show i≤N by omega)
    rw [tr]
    apply Int.emod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show 24≤N-i by omega)) _
  · apply Zone.tail
    have hit:=odd_run start land slope (show l≤N-23 by omega) (show N-23≤N by omega)
    have diff : N-(N-23)=23 := by omega
    rw [diff] at hit
    have address : N-23-l+o+v=8192-23-l+o+v+2^128*t := by omega
    rw [address] at hit
    have phase:=power_phase (base:=8192-23-l+o+v) (k:=128) t
    have small:=Int.ModEq.of_dvd (pow_dvd_pow (2:ℤ) (by decide : 120≤128+1)) phase
    have position : val b (N-23)≡endRef l o v [ZMOD (2:ℤ)^120] := by
      unfold endRef
      have H:= (small.mul_left ((2:ℤ)^23)).sub_right 1
      have e : val b (N-23)=2^23*3^(8192-23-l+o+v+2^128*t)-1 := by omega
      rwa [e]
    have bound : i-(N-23)≤56 := by omega
    have mem:=late_mem (i:=i-(N-23)) bound position
    rwa [show N-23+(i-(N-23))=i by omega] at mem

end CollatzConjecture.HeavyLockArmWindow
namespace CollatzConjecture.HeavyLockFullPhysicalWindow
open Function HeavyLockSignedTrace HeavyLockSeedGeometry HeavyLockSeedWindow
open HeavyLockResidueWindows HeavyLockWindowClassifier HeavyLockArmWindow
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 20000

def OK (s : Seed) (a c : ℕ) : Prop :=
  prod (first s) s.leftClock = 3^a ∧ prod (second s) s.rightClock=3^c ∧
  a+20+s.rightClock ≠ c+22+s.leftClock ∧
  Good (Lst s.shift s.leftClock) (Lst (9*s.shift+1) s.rightClock)
    (End s.leftClock a 20) (End s.rightClock c 22)
instance (s : Seed) (a c : ℕ) : Decidable (OK s a c) := by unfold OK;infer_instance

theorem full {s : Seed} {a c b N t : ℕ} (valid : Valid s) (apart : Unequal s)
    (ok : OK s a c) (shape : N=8192+2^128*t) (room : J s+J s≤N)
    (small : s.leftClock≤8000 ∧ s.rightClock≤8000) (positive : 0<b)
    (origin : b+s.shift=2^N*3^20) {i j : ℕ} (hi : i≤N+32) (hj : j≤N+32) :
    shortcutStep^[i] b≠shortcutStep^[j] (9*b-1) := by
  have left : (b:ℤ)+s.shift=2^N*3^20 := by exact_mod_cast origin
  have up : 9*b-1+(9*s.shift+1)=9*(b+s.shift) := by omega
  have right : ((9*b-1:ℕ):ℤ)+((9*s.shift+1:ℕ):ℤ)=2^N*3^22 := by
    have cast : ((9*b-1:ℕ):ℤ)+((9*s.shift+1:ℕ):ℤ)=9*((b:ℤ)+(s.shift:ℤ)) := by exact_mod_cast up
    rw [cast,left];ring
  have lz:=zone shape left hi small.1 valid.2.2.2.1 ok.1
  have rz:=zone shape right hj small.2 valid.2.2.2.2 ok.2.1
  have wall : val b i≠val (9*b-1) j := by
    apply classify ok.2.2.2 lz rz
    · intro il jr
      have l : s.leftClock≤J s := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
      have r : s.rightClock≤J s := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
      have fit : b+s.shift=2^(J s+(N-J s))*3^20 := by rwa [Nat.add_sub_of_le (show J s≤N by omega)]
      have no:=misses valid apart positive (by decide : 0<3^20) fit (show i≤N-J s by omega) (show j≤N-J s by omega)
      exact fun eq=>no (Int.ofNat_inj.mp eq)
    · intro ⟨li,le⟩ ⟨rj,re⟩
      have lo:=odd_run left valid.2.2.2.1 ok.1 li le
      have up:=odd_run right valid.2.2.2.2 ok.2.1 rj re
      apply disjoint_runs li rj le re ok.2.2.1
      · rwa [Nat.add_assoc] at lo
      · rwa [Nat.add_assoc] at up
  exact fun eq=>wall (by unfold val;rw [eq])

theorem limit {s b N : ℕ} (pos : 0<b) (base : 8192≤N) (origin : b+s=2^N*3^20) :
    max 768 b.log2≤N+32 := by
  have small : b<2^(N+32) := by
    rw [pow_add]
    have a : 2^N*3^20<2^N*2^32 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    omega
  have m:= (Nat.log2_lt (Nat.ne_of_gt pos)).mpr small
  omega

#print axioms full
end CollatzConjecture.HeavyLockFullPhysicalWindow
