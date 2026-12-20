import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.Row314RayWord
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.RayFortyExitG
open Function

set_option maxHeartbeats 5000000

def G (d : ℕ) : ℕ := (9*d+10)/64
private def Z (d : ℕ) : ℕ := 11*d-2

def Ready : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, d => d%64=6 ∧ Ready n (G d)

private theorem gate_chart {d : ℕ} (gate : d%64=6) : d=6+64*(d/64) := by
  simpa only [gate] using (Nat.mod_add_div d 64).symm

private theorem gate_of_dvd {d : ℕ} (pos : 0 < d) (h : 64 ∣ Z d) : d%64=6 := by
  have zero := Nat.mod_eq_zero_of_dvd h
  unfold Z at zero
  omega

private theorem step_G {d : ℕ} (gate : d%64=6) : G d=1+9*(d/64) := by
  have address := gate_chart gate
  unfold G
  omega

private theorem G_info {d : ℕ} (gate : d%64=6) (unit : d%9=1) :
    (G d)%9=1 ∧ 7*G d≤d ∧ d≤64*G d ∧ 64*Z (G d)=9*Z d := by
  have address := gate_chart gate
  rw [step_G gate]
  unfold Z
  omega

/-- The normalized affine congruence fixes every intermediate G domain and
    the terminal residue without consuming any ternary part of the input slope. -/
private theorem realize_congruence {n d m target : ℕ} (unit : d%9=1)
    (phase : Nat.ModEq (64^n*m) (9^n*Z d) (64^n*Z target)) :
    Ready n d ∧ Nat.ModEq m (Z (G^[n] d)) (Z target) := by
  induction n generalizing d with
  | zero =>
    refine ⟨trivial,?_⟩
    simpa only [pow_zero,one_mul,iterate_zero_apply] using phase
  | succ n ih =>
    have first : 64 ∣ (64:ℕ)^(n+1) := by rw [pow_succ' (64:ℕ) n]; exact dvd_mul_right _ _
    have smallPhase := phase.of_dvd (dvd_mul_of_dvd_left first m)
    have smallRight : Nat.ModEq 64 (64^(n+1)*Z target) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left first _)
    have composed := Nat.modEq_zero_iff_dvd.mp (smallPhase.trans smallRight)
    have cp : Nat.Coprime 64 (9^(n+1)) := (by decide : Nat.Coprime 64 9).pow_right _
    have gate := gate_of_dvd (by omega : 0 < d) (cp.dvd_of_dvd_mul_left composed)
    have info := G_info gate unit
    have divisor : 64^(n+1)*m=64*(64^n*m) := by rw [pow_succ' (64:ℕ) n,Nat.mul_assoc]
    have left : 64*(9^n*Z (G d))=9^(n+1)*Z d := calc
      _ = 9^n*(64*Z (G d)) := by ac_rfl
      _ = 9^n*(9*Z d) := by rw [info.2.2.2]
      _ = _ := by rw [pow_succ' (9:ℕ) n]; ac_rfl
    have right : 64*(64^n*Z target)=64^(n+1)*Z target := by rw [pow_succ' (64:ℕ) n,Nat.mul_assoc]
    rw [divisor,←left,←right] at phase
    have next := Nat.ModEq.mul_left_cancel' (by decide : (64:ℕ)≠0) phase
    obtain ⟨ok,terminalPhase⟩ := ih info.1 next
    exact ⟨⟨gate,ok⟩,by rw [iterate_succ_apply G n d]; exact terminalPhase⟩

/-- The fee-one chart bounds both the contraction and cofinal growth. -/
private theorem iterate_G_bounds {n d : ℕ} (unit : d%9=1) (ok : Ready n d) :
    let E := G^[n] d
    E%9=1 ∧ 7^n*E≤d ∧ d≤64^n*E := by
  induction n generalizing d with
  | zero => simpa only [pow_zero,one_mul,iterate_zero_apply,le_refl,and_self,and_true] using unit
  | succ n ih =>
    obtain ⟨gate,next⟩ := ok
    have info := G_info gate unit
    obtain ⟨ep,reduced,grown⟩ := ih info.1 next
    dsimp only
    rw [iterate_succ_apply G n d]
    refine ⟨ep,?_,?_⟩
    · rw [pow_succ' (7:ℕ) n,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ reduced).trans info.2.1
    · rw [pow_succ' (64:ℕ) n,Nat.mul_assoc]
      exact info.2.2.1.trans (Nat.mul_le_mul_left _ grown)

private theorem one_pair {d : ℕ} (gate : d%64=6) :
    shortcutStep^[6] d=G d ∧ shortcutStep^[6] (9*d-1)=9*(G d)-1 := by
  obtain ⟨lo,hi⟩ := Row314Word.G_arms (d/64)
  rw [step_G gate]
  exact ⟨(congrArg (shortcutStep^[6]) (gate_chart gate)).trans lo,
    (congrArg (fun x => shortcutStep^[6] (9*x-1)) (gate_chart gate)).trans hi⟩

theorem paired_returns {n d : ℕ} (ok : Ready n d) :
    shortcutStep^[6*n] d=G^[n] d ∧
    shortcutStep^[6*n] (9*d-1)=9*(G^[n] d)-1 := by
  induction n generalizing d with
  | zero => simp only [Nat.mul_zero,iterate_zero_apply,and_self]
  | succ n ih =>
    obtain ⟨gate,rest⟩ := ok
    obtain ⟨lo,hi⟩ := one_pair gate
    obtain ⟨left,right⟩ := ih rest
    rw [show 6*(n+1)=6*n+6 by omega]
    constructor
    · rw [iterate_add_apply shortcutStep (6*n) 6 d,lo,left,iterate_succ_apply G n d]
    · rw [iterate_add_apply shortcutStep (6*n) 6 (9*d-1),hi,right,iterate_succ_apply G n d]

/-- Select one affine residue and keep all larger points in the same phase. -/
theorem affine_refinement {A M : ℕ} (cp : Nat.Coprime A M) (mp : 0 < M) (B C N : ℕ) :
    ∃ p : ℕ, N≤p ∧ ∀ z : ℕ, Nat.ModEq M (B+A*(p+M*z)) C := by
  obtain ⟨inverse,h⟩ := Int.mod_coprime cp
  let q : ℤ := inverse*((C:ℤ)-B)
  let w : ℕ := (q%(M:ℤ)).toNat
  have cast : (w:ℤ)=q%(M:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast mp.ne'))
  have same : (w:ℤ) ≡ q [ZMOD M] := by rw [cast]; exact Int.mod_modEq _ _
  have prod : (A:ℤ)*q ≡ (C:ℤ)-B [ZMOD M] := by
    simpa only [q,←mul_assoc,one_mul] using h.mul_right ((C:ℤ)-B)
  have total : ((B+A*w:ℕ):ℤ) ≡ (C:ℤ) [ZMOD M] := by
    rw [Nat.cast_add,Nat.cast_mul]
    have eq := ((same.mul_left (A:ℤ)).trans prod).add_left (B:ℤ)
    have straight : (B:ℤ)+((C:ℤ)-B)=C := by ring
    rw [straight] at eq
    exact eq
  have start := Int.natCast_modEq_iff.mp total
  let p := w+M*N
  have enough : N≤p := (Nat.le_mul_of_pos_left N mp).trans (Nat.le_add_left _ _)
  refine ⟨p,enough,?_⟩
  intro z
  have shift : Nat.ModEq M (p+M*z) w := by
    change Nat.ModEq M ((w+M*N)+M*z) w
    have zeros : Nat.ModEq M (M*(N+z)) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [Nat.mul_add,Nat.add_assoc,add_zero] using (Nat.ModEq.refl w).add zeros
  exact ((shift.mul_left A).add_left B).trans start

abbrev interior0 : ℕ := 16845567676210
abbrev interiorStride : ℕ := 9*2^46

/-- With unit lower labels on an odd affine slope, choose all G returns and
    the terminal Interior entry zero while retaining cofinality. -/
theorem interior_refinement (n d₀ S : ℕ) (odd : S%2=1) (unit : ∀ v, (d₀+S*v)%9=1) :
    ∃ p m : ℕ, 0 < m ∧ ∀ z : ℕ, let d := d₀+S*(p+m*z)
      ∃ E u : ℕ, E=interior0+interiorStride*u ∧ E%9=1 ∧ E*7^n≤d ∧
        shortcutStep^[6*n] d=E ∧ shortcutStep^[6*n] (9*d-1)=9*E-1 := by
  let m : ℕ := 64^n*2^46
  let A : ℕ := (9^n*11)*S
  let B : ℕ := 9^n*Z d₀
  let C : ℕ := 64^n*Z interior0
  have mp : 0 < m := by dsimp only [m]; positivity
  have so : Odd S := ⟨S/2,by omega⟩
  have sp : 0 < S := by omega
  have oddA : Nat.Coprime A 2 := ((by decide : Nat.Coprime 9 2).pow_left n).mul_left
    (by decide : Nat.Coprime 11 2) |>.mul_left so.coprime_two_right
  have cp : Nat.Coprime A m := ((oddA.pow_right 6).pow_right n).mul_right (oddA.pow_right 46)
  obtain ⟨p,base,phase⟩ := affine_refinement cp mp B C (64^n*interior0)
  have dp : 0 < d₀ := by have u₀ := unit 0; simp only [Nat.mul_zero,Nat.add_zero] at u₀; omega
  refine ⟨p,m,mp,?_⟩
  intro z
  dsimp only
  let d := d₀+S*(p+m*z)
  have du : d%9=1 := unit (p+m*z)
  have lin : Z d=Z d₀+11*S*(p+m*z) := by
    unfold Z d
    rw [Nat.mul_add,show 11*d₀+11*(S*(p+m*z))=11*(S*(p+m*z))+11*d₀ by ac_rfl,
      Nat.add_sub_assoc (by omega : 2≤11*d₀)]
    ac_rfl
  have written : 9^n*Z d=B+A*(p+m*z) := by rw [lin,Nat.mul_add]; dsimp only [A,B]; ac_rfl
  have condition : Nat.ModEq (64^n*2^46) (9^n*Z d) (64^n*Z interior0) := by
    rw [written]
    exact phase z
  obtain ⟨ready,endPhase⟩ := realize_congruence du condition
  let E := G^[n] d
  obtain ⟨eu,shrink,grow⟩ := iterate_G_bounds du ready
  have magnitude : 64^n*interior0≤d :=
    (base.trans (Nat.le_add_right _ _)).trans
      ((Nat.le_mul_of_pos_left _ sp).trans (Nat.le_add_left _ _))
  have lower : interior0≤E := Nat.le_of_mul_le_mul_left (magnitude.trans grow) (by positivity)
  have ePos : 0 < E := (by decide : 0 < interior0).trans_le lower
  have plus := endPhase.add (Nat.ModEq.refl 2)
  unfold Z at plus
  rw [Nat.sub_add_cancel (by omega : 2≤11*E),Nat.sub_add_cancel (by decide : 2≤11*interior0)] at plus
  have residue : Nat.ModEq (2^46) E interior0 :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 11).pow_left 46).gcd_eq_one plus
  have ninth : Nat.ModEq 9 E interior0 := by change E%9=interior0%9; rw [eu]; decide
  have compatible : Nat.Coprime 9 (2^46) := (by decide : Nat.Coprime 9 2).pow_right 46
  have lattice := (Nat.modEq_and_modEq_iff_modEq_mul compatible).mp ⟨ninth,residue⟩
  obtain ⟨u,slot⟩ := (Nat.modEq_iff_dvd' lower).mp lattice.symm
  have exactSlot : E=interior0+interiorStride*u := by
    rw [←slot]
    exact (Nat.add_sub_of_le lower).symm
  obtain ⟨lo,hi⟩ := paired_returns ready
  exact ⟨E,u,exactSlot,eu,(Nat.mul_comm ..).trans_le shrink,lo,hi⟩

#print axioms affine_refinement
#print axioms realize_congruence
#print axioms iterate_G_bounds
#print axioms paired_returns
#print axioms interior_refinement
end CollatzConjecture.RayFortyExitG

namespace CollatzConjecture.RayFortyExitFeeBound
open Function

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000

abbrev halves (l : ℕ) := (l+1)/2
abbrev quarters (v : ℕ) := (v+3)/4
abbrev returns (l v : ℕ) := 116+halves l+quarters v

private theorem power_two (l : ℕ) : (2:ℕ)^l ≤ 7^(halves l) := by
  have hx : l≤2*halves l := by unfold halves; omega
  calc
    (2:ℕ)^l ≤ 2^(2*halves l) := Nat.pow_le_pow_right (by decide) hx
    _ = 4^(halves l) := by rw [pow_mul (2:ℕ) 2 (halves l)]; rfl
    _ ≤ 7^(halves l) := Nat.pow_le_pow_left (by decide) _

private theorem power_ratio (v : ℕ) : (3:ℕ)^v ≤ 2^v*7^(quarters v) := by
  have size : v≤4*quarters v := by unfold quarters; omega
  let m := 4*quarters v-v
  have joined : v+m=4*quarters v := Nat.add_sub_of_le size
  have ratio : (3:ℕ)^(4*quarters v) ≤ 2^(4*quarters v)*7^(quarters v) := by
    rw [pow_mul (3:ℕ) 4 (quarters v),pow_mul (2:ℕ) 4 (quarters v),←mul_pow]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)^4≤2^4*7) _
  have scaled : (3:ℕ)^v*3^m ≤ (2^v*7^(quarters v))*3^m := calc
    _ = 3^(4*quarters v) := by rw [←pow_add,joined]
    _ ≤ 2^(4*quarters v)*7^(quarters v) := ratio
    _ = (2^v*7^(quarters v))*2^m := by rw [←joined,pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) m)
  exact Nat.le_of_mul_le_mul_right scaled (by positivity)

private theorem step_bound (a : ℕ) : shortcutStep a≤2*a := by
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

theorem iterate_bound (l a : ℕ) : shortcutStep^[l] a≤2^l*a := by
  induction l generalizing a with
  | zero => simp only [iterate_zero_apply,pow_zero,one_mul,le_refl]
  | succ l ih =>
    rw [iterate_succ_apply,pow_succ (2:ℕ) l]
    calc
      _ ≤ 2^l*shortcutStep a := ih _
      _ ≤ 2^l*(2*a) := Nat.mul_le_mul_left _ (step_bound a)
      _ = _ := by ac_rfl

/-- Scale the actual physical-wallet comparison by the two positive denominators. -/
theorem fee_bound {K l v E t q c : ℕ} (cap : 9*K≤128*7^116)
    (shrink : E*7^(returns l v)≤2^l*t)
    (tSize : 3*2^v*t < 3^v*q) (wallet : 128*q < 27*c) : K*E<c := by
  have regroup : returns l v=(116+quarters v)+halves l := by dsimp only [returns]; ac_rfl
  have factor : E*7^(returns l v)=(E*7^(116+quarters v))*7^(halves l) := by
    rw [regroup,pow_add (7:ℕ) (116+quarters v) (halves l),Nat.mul_assoc]
  rw [factor] at shrink
  have scaled : (E*7^(116+quarters v))*7^(halves l)≤t*7^(halves l) :=
    (shrink.trans (Nat.mul_le_mul_right t (power_two l))).trans_eq (Nat.mul_comm ..)
  have reduced := Nat.le_of_mul_le_mul_right scaled (by positivity : 0 < (7:ℕ)^(halves l))
  have comparison : (27*(K*E))*(2^v*7^(quarters v)) < (27*c)*(2^v*7^(quarters v)) := calc
    _ = (3*2^v)*((9*K)*(E*7^(quarters v))) := by rw [show (27:ℕ)=3*9 by decide]; ac_rfl
    _ ≤ (3*2^v)*((128*7^116)*(E*7^(quarters v))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cap)
    _ = (128*(3*2^v))*(E*7^(116+quarters v)) := by rw [pow_add (7:ℕ) 116 (quarters v)]; ac_rfl
    _ ≤ (128*(3*2^v))*t := Nat.mul_le_mul_left _ reduced
    _ = 128*(3*2^v*t) := by ac_rfl
    _ < 128*(3^v*q) := Nat.mul_lt_mul_of_pos_left tSize (by decide)
    _ ≤ 128*((2^v*7^(quarters v))*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q (power_ratio v))
    _ = (128*q)*(2^v*7^(quarters v)) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right wallet (by positivity)
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right comparison)

#print axioms iterate_bound
#print axioms fee_bound
end CollatzConjecture.RayFortyExitFeeBound
