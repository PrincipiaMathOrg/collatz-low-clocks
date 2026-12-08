import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Order
import Collatz.Community.Ledger.RunCylinderCoverage

/-! Source-faithful MITM filter and run-client proof development for MID06.
Original paper206 algorithm and existing RunCylinderCoverage authors retain credit.
All new component definitions/proofs are included in full, in dependency order.
No compiled executable correctness, row census or global cycle exclusion asserted. -/

/- BEGIN RunMITMKey.lean -/

/-!
The inclusive cyclic top-64-bit test of the frozen paper206 `join.cpp`.
This is exact natural-number arithmetic for its mathematical key filter,
not a claim that the complete C++ implementation or census is kernel checked.
-/
namespace CollatzConjecture.RunMITMKey

def cyclic (M x y : ℕ) : ℕ := (x+M-y)%M

theorem cyclic_of_le {M x y : ℕ} (hxy : y≤x) (hx : x<M) :
    cyclic M x y=x-y := by
  unfold cyclic
  have he : x+M-y=(x-y)+M := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x-y<M)]

theorem cyclic_of_lt {M x y : ℕ} (hxy : x<y) (hy : y<M) :
    cyclic M x y=x+M-y := by
  unfold cyclic
  exact Nat.mod_eq_of_lt (by omega)

theorem cyclic_self (M x : ℕ) : cyclic M x x=0 := by simp [cyclic]

/-- Rounding two cyclic residues to quotient keys can add at most one
key unit. This includes both wrap and overlapping bucket endpoints. -/
theorem cyclic_quotient_rounding {q M x y : ℕ} (hq : 0<q)
    (hx : x<q*M) (hy : y<q*M) :
    q*cyclic M (x/q) (y/q)<cyclic (q*M) x y+q := by
  have hxq : x/q<M := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hx)
  have hyq : y/q<M := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hy)
  have hxd := Nat.div_add_mod x q
  have hyd := Nat.div_add_mod y q
  have hxr := Nat.mod_lt x hq
  have hyr := Nat.mod_lt y hq
  by_cases heq : x/q=y/q
  · rw [heq,cyclic_self]
    simp only [Nat.mul_zero]
    omega
  · by_cases horder : y/q≤x/q
    · have hstrict : y/q<x/q := by omega
      have hyx : y<x := Nat.lt_of_div_lt_div hstrict
      rw [cyclic_of_le horder hxq,cyclic_of_le (Nat.le_of_lt hyx) hx,
        Nat.mul_sub_left_distrib]
      have hp := Nat.mul_le_mul_left q horder
      omega
    · have hstrict : x/q<y/q := by omega
      have hxy : x<y := Nat.lt_of_div_lt_div hstrict
      rw [cyclic_of_lt hstrict hyq,cyclic_of_lt hxy hy,
        Nat.mul_sub_left_distrib,Nat.mul_add]
      have hsum : y/q≤x/q+M := Nat.le_trans (Nat.le_of_lt hyq) (Nat.le_add_left _ _)
      have hp := Nat.mul_le_mul_left q hsum
      rw [Nat.mul_add] at hp
      omega

theorem cyclic_scale (q M x y : ℕ) :
    cyclic (M*q) (x*q) (y*q)=cyclic M x y*q := by
  simp only [cyclic,←Nat.add_mul,←Nat.sub_mul,Nat.mul_mod_mul_right]

def key (P x : ℕ) : ℕ :=
  if 64≤P then (x%2^P)/2^(P-64) else (x%2^P)*2^(64-P)

/-- The source's signed `de>=0 ? 1<<de : 1` is exactly this truncated
natural exponent. In particular the bound never becomes zero. -/
def bound (W E : ℕ) : ℕ := 2^(64-(W+E))

theorem bound_pos (W E : ℕ) : 0<bound W E := by unfold bound;exact Nat.two_pow_pos _

theorem bound_mono {W E h : ℕ} (he : h≤E) : bound W E≤bound W h := by
  apply Nat.pow_le_pow_right (by decide : 0<2)
  omega

theorem key_lt (P x : ℕ) : key P x<2^64 := by
  unfold key
  by_cases hP : 64≤P
  · rw [ite_eq_left hP]
    apply (Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos _ : 0<(2:ℕ)^(P-64))).mpr
    have he : (2:ℕ)^64*2^(P-64)=2^P := by
      rw [←Nat.pow_add]
      congr 1
      omega
    rw [he]
    exact Nat.mod_lt _ (by exact Nat.two_pow_pos _)
  · rw [ite_eq_right hP]
    have hm := Nat.mod_lt x (by exact Nat.two_pow_pos _ : 0<(2:ℕ)^P)
    have hh := Nat.mul_lt_mul_of_pos_right hm (by exact Nat.two_pow_pos _ : 0<(2:ℕ)^(64-P))
    have he : (2:ℕ)^P*2^(64-P)=2^64 := by
      rw [←Nat.pow_add]
      congr 1
      omega
    simpa only [he] using hh

/-- Every pair passing the exact zero-window residue condition passes
the actual inclusive top-64-bit cyclic distance test, at every precision.
The preceding run/cylinder proof supplies the hypothesis on `cyclic`.
No empirical assumption on the key distribution is used. -/
theorem key_filter_sound {N W E f g : ℕ} (hE : E≤N)
    (hwindow : cyclic (2^(N+W)) (g%2^(N+W)) (f%2^(N+W))<2^(N-E)) :
    cyclic (2^64) (key (N+W) g) (key (N+W) f)≤bound W E := by
  let P:=N+W
  have hf : f%2^P<2^P := Nat.mod_lt _ (by exact Nat.two_pow_pos _)
  have hg : g%2^P<2^P := Nat.mod_lt _ (by exact Nat.two_pow_pos _)
  by_cases hP : 64≤P
  · have hmod : (2:ℕ)^(P-64)*2^64=2^P := by
      rw [←Nat.pow_add]
      congr 1
      omega
    have hr:=cyclic_quotient_rounding (q:=(2:ℕ)^(P-64)) (M:=(2:ℕ)^64)
      (by exact Nat.two_pow_pos _) (hmod ▸ hg) (hmod ▸ hf)
    rw [hmod] at hr
    have hpow : (2:ℕ)^(N-E)≤2^(P-64)*bound W E := by
      unfold bound
      rw [←Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide : 0<2)
      dsimp [P]
      omega
    have hlt : (2:ℕ)^(P-64)*
        cyclic (2^64) ((g%2^P)/2^(P-64)) ((f%2^P)/2^(P-64)) <
          2^(P-64)*(bound W E+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.lt_of_lt_of_le hr (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt hwindow) hpow) _)
    have hh:=Nat.lt_of_mul_lt_mul_left hlt
    have hb : cyclic (2^64) ((g%2^P)/2^(P-64)) ((f%2^P)/2^(P-64))≤bound W E := by omega
    simpa only [key,show 64≤N+W from hP,ite_true] using hb
  · have hp : P<64 := by omega
    have hmod : (2:ℕ)^P*2^(64-P)=2^64 := by
      rw [←Nat.pow_add]
      congr 1
      omega
    have he : (N-E)+(64-P)=64-(W+E) := by dsimp [P] at *;omega
    have hh:=Nat.mul_lt_mul_of_pos_right hwindow (by exact Nat.two_pow_pos _ : 0<(2:ℕ)^(64-P))
    have hs:=cyclic_scale (2^(64-P)) (2^P) (g%2^P) (f%2^P)
    rw [hmod] at hs
    have htarget : (2:ℕ)^(N-E)*2^(64-P)=bound W E := by unfold bound;rw [←Nat.pow_add,he]
    rw [htarget] at hh
    simp only [key,show ¬64≤N+W from hP,ite_false]
    rw [hs]
    exact Nat.le_of_lt hh

theorem cyclic_neg_residue (Q x y : ℕ) (hQ : 0<Q) :
    cyclic Q (x%Q) ((Q-y%Q)%Q)=(x+y)%Q := by
  rw [Nat.add_mod x y]
  by_cases hy : y%Q=0
  · simp [cyclic,hy]
  · have hyr:=Nat.mod_lt y hQ
    have hlt : Q-y%Q<Q := by omega
    simp only [cyclic,Nat.mod_eq_of_lt hlt]
    rw [show x%Q+Q-(Q-y%Q)=x%Q+y%Q by omega]

/-- Full-precision lower-window check, with the same floor/negation order
as entry_key in the supplied executable. -/
def lowKeyResidue (P E L : ℕ) : ℕ := (2^P-(L/2^E)%2^P)%2^P

def exactResidue (N W E L G : ℕ) : ℕ :=
  (L+2^E*G)%2^(N+W+E)

theorem window_iff_cyclic {N W E L G : ℕ} (hE : E≤N) :
    exactResidue N W E L G<2^N ↔
      cyclic (2^(N+W)) (G%2^(N+W)) (lowKeyResidue (N+W) E L)<2^(N-E) := by
  have hmod : (2:ℕ)^(N+W+E)=2^E*2^(N+W) := by
    rw [←Nat.pow_add]
    congr 1
    omega
  have hN : (2:ℕ)^N=2^(N-E)*2^E := by
    rw [←Nat.pow_add]
    congr 1
    omega
  have hdiv : exactResidue N W E L G/2^E=(L/2^E+G)%2^(N+W) := by
    unfold exactResidue
    rw [hmod,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (Nat.two_pow_pos E)]
  rw [hN,←Nat.div_lt_iff_lt_mul (Nat.two_pow_pos E),hdiv]
  unfold lowKeyResidue
  rw [cyclic_neg_residue _ _ _ (Nat.two_pow_pos _),Nat.add_comm (L/2^E) G]

/-- The exact zero window implies both the entry and page coarse tests. -/
theorem exact_window_passes_entry {N W E L G : ℕ} (hE : E≤N)
    (hwindow : exactResidue N W E L G<2^N) :
    cyclic (2^64) (key (N+W) G) (key (N+W) (lowKeyResidue (N+W) E L))≤bound W E := by
  apply key_filter_sound hE
  have hh:=(window_iff_cyclic hE).mp hwindow
  have hf : lowKeyResidue (N+W) E L<2^(N+W) := by
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  simpa only [Nat.mod_eq_of_lt hf] using hh

/-- Every surviving entry is inside the wider page scan because actual
even-prefix cost is at least the number of complete low runs. -/
theorem page_filter_sound {N W E h f g : ℕ} (hE : E≤N) (hh : h≤E)
    (hwindow : cyclic (2^(N+W)) (g%2^(N+W)) (f%2^(N+W))<2^(N-E)) :
    cyclic (2^64) (key (N+W) g) (key (N+W) f)≤bound W h :=
  Nat.le_trans (key_filter_sound hE hwindow) (bound_mono hh)

theorem page_bound_small {W h : ℕ} (hW : 1≤W) (hh : 1≤h) :
    bound W h≤2^62 ∧ bound W h<2^64 := by
  have hle : bound W h≤2^62 := by
    unfold bound
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
  refine ⟨hle,Nat.lt_of_le_of_lt hle ?_⟩
  exact Nat.pow_lt_pow_right (by decide : 1<2) (by decide)

/-- The source scans `[g-D,g]` cyclically, inclusively. -/
def cyclicInterval (_M lo hi x : ℕ) : Prop :=
  if lo≤hi then lo≤x ∧ x≤hi else lo≤x ∨ x≤hi

theorem cyclic_distance_mem {M g f D : ℕ}
    (hg : g<M) (hf : f<M) (hD : D<M) (hd : cyclic M g f≤D) :
    cyclicInterval M (cyclic M g D) g f := by
  unfold cyclicInterval
  by_cases hDG : D≤g
  · rw [cyclic_of_le hDG hg]
    have hlo : g-D≤g := Nat.sub_le _ _
    rw [ite_eq_left hlo]
    by_cases hfg : f≤g
    · rw [cyclic_of_le hfg hg] at hd
      constructor <;> omega
    · have hgf : g<f := by omega
      rw [cyclic_of_lt hgf hf] at hd
      omega
  · have hgD : g<D := by omega
    rw [cyclic_of_lt hgD hD]
    have hlo : ¬g+M-D≤g := by omega
    rw [ite_eq_right hlo]
    by_cases hfg : f≤g
    · exact Or.inr hfg
    · rw [cyclic_of_lt (by omega : g<f) hf] at hd
      exact Or.inl (by omega)

def bucket (db k : ℕ) : ℕ := k/2^(64-db)

/-- Literal bucket ranges traversed by match_item: one ordinary interval,
or the upper tail followed by the lower initial interval. -/
def scannedBucket (db g D f : ℕ) : Prop :=
  let b0:=bucket db (cyclic (2^64) g D)
  let b1:=bucket db g
  let bf:=bucket db f
  if b0≤b1 then b0≤bf ∧ bf≤b1
  else (b0≤bf ∧ bf≤2^db-1) ∨ bf≤b1

instance (db g D f : ℕ) : Decidable (scannedBucket db g D f) := by
  unfold scannedBucket
  infer_instance

theorem bucket_lt {db k : ℕ} (hdb : db≤64) (hk : k<2^64) :
    bucket db k<2^db := by
  unfold bucket
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have he : (2:ℕ)^db*2^(64-db)=2^64 := by
    rw [←Nat.pow_add]
    congr 1
    omega
  rwa [he]

/-- Small page windows cannot wrap within a single nontrivial directory
bucket. The half-word hypothesis is supplied more strongly by D<=2^62. -/
theorem bucket_scan_complete {db g D f : ℕ}
    (hdb : db≤64) (hg : g<2^64) (hf : f<2^64)
    (hD : D≤2^63) (hd : cyclic (2^64) g f≤D) :
    scannedBucket db g D f := by
  have hhalf : (2:ℕ)^63<2^64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hDM : D<2^64 := Nat.lt_of_le_of_lt hD hhalf
  have hmem:=cyclic_distance_mem hg hf hDM hd
  have hfm:=bucket_lt hdb hf
  unfold scannedBucket
  by_cases hdb0 : db=0
  · subst db
    have hlo : cyclic (2^64) g D<2^64 := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [bucket,Nat.sub_zero,Nat.div_eq_of_lt hlo,Nat.div_eq_of_lt hg,
      Nat.div_eq_of_lt hf]
    simp
  · have hdbpos : 1≤db := by omega
    by_cases hDG : D≤g
    · have hlo : cyclic (2^64) g D=g-D := cyclic_of_le hDG hg
      have hlg : g-D≤g := Nat.sub_le _ _
      have hb := Nat.div_le_div_right (c:=2^(64-db)) hlg
      change bucket db (g-D)≤bucket db g at hb
      rw [hlo]
      rw [ite_eq_left hb]
      have hmm : g-D≤f ∧ f≤g := by
        simpa only [cyclicInterval,hlo,ite_eq_left hlg] using hmem
      exact ⟨Nat.div_le_div_right hmm.1,Nat.div_le_div_right hmm.2⟩
    · have hgD : g<D := by omega
      have hlo : cyclic (2^64) g D=g+2^64-D := cyclic_of_lt hgD hDM
      have hpow : (2:ℕ)^(db-1)*2^(64-db)=2^63 := by
        rw [←Nat.pow_add]
        congr 1
        omega
      have hghi : g<2^63 := Nat.lt_of_lt_of_le hgD hD
      have hlhalf : 2^63≤g+2^64-D := by
        have hh : (2:ℕ)^64=2^63+2^63 := by
          rw [show 64=63+1 by decide,Nat.pow_succ]
          omega
        omega
      have hbg : bucket db g<2^(db-1) := by
        unfold bucket
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        rwa [hpow]
      have hbl : 2^(db-1)≤bucket db (g+2^64-D) := by
        apply Nat.le_of_not_lt
        intro hlt
        have hh:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (64-db))).mp hlt
        rw [hpow] at hh
        omega
      have hbn : ¬bucket db (g+2^64-D)≤bucket db g := by omega
      rw [hlo,ite_eq_right hbn]
      have hloG : ¬g+2^64-D≤g := by omega
      have hmf : g+2^64-D≤f ∨ f≤g := by
        simpa only [cyclicInterval,hlo,ite_eq_right hloG] using hmem
      rcases hmf with hl | hr
      · exact Or.inl ⟨Nat.div_le_div_right hl,by omega⟩
      · exact Or.inr (Nat.div_le_div_right hr)

/-- An actual exact-window survivor is visited by the widened directory
scan before the sharper entry-distance and full-window checks. -/
theorem exact_window_bucket_scanned {N W E h db L G : ℕ}
    (hE : E≤N) (hhE : h≤E) (hW : 1≤W) (hh : 1≤h) (hdb : db≤64)
    (hwindow : exactResidue N W E L G<2^N) :
    scannedBucket db (key (N+W) G) (bound W h)
      (key (N+W) (lowKeyResidue (N+W) E L)) := by
  apply bucket_scan_complete hdb (key_lt _ _) (key_lt _ _)
  · exact Nat.le_trans (page_bound_small hW hh).1
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 62≤63))
  · exact Nat.le_trans (exact_window_passes_entry hE hwindow) (bound_mono hhE)

/-- A one-unit key carry can occur even when the full cyclic difference
is only one. This scalar key example is not asserted to be a cycle. -/
theorem carry_unit_required :
    cyclic (2^100) (2^36) (2^36-1)=1 ∧
    cyclic (2^64) (key 100 (2^36)) (key 100 (2^36-1))=1 ∧
    bound 18 50=1 := by decide

#print axioms cyclic_quotient_rounding
#print axioms key_filter_sound
#print axioms page_filter_sound
#print axioms window_iff_cyclic
#print axioms exact_window_passes_entry
#print axioms bucket_scan_complete
#print axioms exact_window_bucket_scanned
#print axioms carry_unit_required
end CollatzConjecture.RunMITMKey

/- END RunMITMKey.lean -/

/- BEGIN KeyWindowZMod.lean -/

/-! A value bridge for integrating the exact ZMod split identity with the
natural-number window and cyclic-key arithmetic. -/
namespace CollatzConjecture.RunMITMKey

theorem zmod_add_pow_mul_val (M E : ℕ) (L G : ZMod (2^M)) :
    (L+(2:ZMod (2^M))^E*G).val=(L.val+2^E*G.val)%2^M := by
  let : NeZero (2^M) := ⟨Nat.ne_of_gt (Nat.two_pow_pos M)⟩
  have hcast : ((L.val+2^E*G.val : ℕ) : ZMod (2^M))=
      L+(2:ZMod (2^M))^E*G := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      ZMod.natCast_zmod_val]
  rw [←hcast,ZMod.val_natCast]

theorem zmod_exactResidue (N W E : ℕ) (L G : ZMod (2^(N+W+E))) :
    (L+(2:ZMod (2^(N+W+E)))^E*G).val=exactResidue N W E L.val G.val :=
  zmod_add_pow_mul_val (N+W+E) E L G

#print axioms zmod_add_pow_mul_val
#print axioms zmod_exactResidue
end CollatzConjecture.RunMITMKey

/- END KeyWindowZMod.lean -/

/- BEGIN KeyWindowControls.lean -/

set_option exponentiation.threshold 512

/-!
Kernel-checked arithmetic controls for the frozen paper206 join sample.
The original join authors retain source/algorithm credit. These controls
do not assert a new census, a trajectory completeness theorem, or a cycle.
For a combined shared build, use the preceding RunMITMKey declarations
instead of this local-only import.
-/
namespace CollatzConjecture.RunMITMKey.Controls
open CollatzConjecture.RunMITMKey

def sampleN : ℕ := 4218937328609174977960959
def sampleL : ℕ :=
  24775628027608382888782817900910651270249013719104929442046243041455664312086614600115758389897849049562780775144447
def sampleG : ℕ :=
  7189263378148886876329015290196106577436463967269900891101153104314915123574012820942787092602263361785335985209344

theorem sample_exact_window : exactResidue 82 18 2 sampleL sampleG=sampleN := by decide

theorem sample_key_arithmetic :
    lowKeyResidue 100 2 sampleL=852396262977749901186743617793 ∧
    key 100 (lowKeyResidue 100 2 sampleL)=12403998159828914521 ∧
    key 100 sampleG=12404013508233504449 ∧
    cyclic (2^64) (key 100 sampleG) (key 100 (lowKeyResidue 100 2 sampleL))=
      15348404589928 ∧
    bound 18 2=17592186044416 ∧
    cyclic (2^64) (key 100 sampleG) (key 100 (lowKeyResidue 100 2 sampleL))≤
      bound 18 2 := by decide

/-- This sample uses the actual row's logged 20 directory bits. -/
theorem sample_bucket_scanned :
    scannedBucket 20 (key 100 sampleG) (bound 18 2)
      (key 100 (lowKeyResidue 100 2 sampleL)) := by
  apply exact_window_bucket_scanned (N:=82) (W:=18) (E:=2) (h:=2)
    (db:=20) (L:=sampleL) (G:=sampleG)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sample_exact_window]
  decide

/-- The inverse-three coefficients for resetting the two high cumulative
odd counts from their correct values 18,32 to the wrong values 5,19. -/
def resetU5 : ℕ :=
  6485926945908556248934821415661500214827940620652748422707538008929336917118882405171072634548957307128663043671904
def resetU19 : ℕ :=
  26892788688453868408906980288051571364231001458274041580167333761533130429827944497809179569391265966696060111290368
def resetG : ℕ :=
  15584259813455600049380889690443777258642922715677523846157908735198772643405119074115079251095993827256887558990304

theorem reset_coefficients_checked :
    (3^5*resetU5)%2^384=2^5 ∧
    (3^19*resetU19)%2^384=2^19 ∧
    resetG=(resetU5+(2^384-(2^2*resetU5)%2^384)+
      2^2*resetU19+(2^384-(2^5*resetU19)%2^384))%2^384 := by decide

/-- Keep the original 102-bit window fixed while mutating the split shift.
Both errors violate the exact window; coarse keys alone are not a test. -/
theorem mutated_windows_rejected :
    (sampleL+2^3*sampleG)%2^102=3409593489785656823096930393087 ∧
    2^82≤(sampleL+2^3*sampleG)%2^102 ∧
    exactResidue 82 18 2 sampleL resetG=32709344804623204697003426687 ∧
    2^82≤exactResidue 82 18 2 sampleL resetG := by decide

/-- A valid scalar window requiring one key unit after the bound clamps
to one. This prevents replacing the actual inclusive test by key equality. -/
theorem clamped_carry_window :
    let L:=2^50*(2^100-(2^36-1))
    exactResidue 82 18 50 L (2^36)=2^50 ∧
    exactResidue 82 18 50 L (2^36)<2^82 ∧
    cyclic (2^64) (key 100 (2^36)) (key 100 (lowKeyResidue 100 50 L))=1 ∧
    bound 18 50=1 := by decide

/-- Passing the necessary inclusive entry filter does not imply passing
the exact window, even in the left-aligned P<64 branch. -/
theorem coarse_filter_has_false_positive :
    cyclic (2^64) (key 3 2) (key 3 (lowKeyResidue 3 1 0))≤bound 1 1 ∧
    ¬exactResidue 2 1 1 0 2<2^2 := by decide

/-- The upper-tail/lower-head branch is genuinely needed: low and high
endpoint buckets are 3 and 0 here, and the accepted low key is in bucket3. -/
theorem wrapping_bucket_control :
    cyclic (2^64) 1 (2^64-1)=2 ∧
    bucket 2 (cyclic (2^64) 1 (bound 1 1))=3 ∧
    bucket 2 1=0 ∧
    bucket 2 (2^64-1)=3 ∧
    scannedBucket 2 1 (bound 1 1) (2^64-1) := by
  unfold scannedBucket
  decide

#print axioms sample_exact_window
#print axioms sample_key_arithmetic
#print axioms sample_bucket_scanned
#print axioms reset_coefficients_checked
#print axioms mutated_windows_rejected
#print axioms clamped_carry_window
#print axioms coarse_filter_has_false_positive
#print axioms wrapping_bucket_control
end CollatzConjecture.RunMITMKey.Controls

/- END KeyWindowControls.lean -/

/- BEGIN FrozenRowGuards.lean -/

/-!
Guard instantiations for the five frozen paper206 replay configurations.
This certifies only the listed natural-number metadata. It does not
certify a source-code/compiler refinement, table bytes, runtime capacities,
or a completed search/census. The supplied source authors retain credit.
-/
namespace CollatzConjecture.RunMITMKey.FrozenRows

structure Params where
  r : ℕ
  N : ℕ
  T : ℕ
  h : ℕ
  W : ℕ
  db : ℕ
  precision : ℕ
  paramBits : ℕ
  paramSlots : ℕ
  deriving DecidableEq, Repr

def frozenParams : List Params :=
  [⟨5,82,98,2,18,20,384,8,8⟩,
   ⟨7,80,107,3,26,26,384,8,8⟩,
   ⟨6,136,158,2,22,24,384,8,8⟩,
   ⟨5,229,252,2,22,24,896,16,4⟩,
   ⟨5,370,395,2,24,26,896,16,4⟩]

/-- Static source guards and the hypotheses used by the mathematical
visitor. The directory values are the actual logged values, not maxima. -/
def guards (p : Params) : Prop :=
  1≤p.h ∧ p.h<p.r ∧ p.r≤7 ∧
  0<p.N ∧ p.N≤2^20 ∧ 1≤p.W ∧ p.W≤60 ∧
  1≤p.db ∧ p.db≤26 ∧ 26≤64 ∧ p.db≤p.W+p.h ∧
  p.N+p.W≤p.T+(p.r-1-p.h) ∧
  2*p.N+p.W+2≤p.precision ∧
  p.N<2^p.paramBits ∧ 2*p.h≤p.paramSlots ∧ p.h≤4 ∧
  ((p.precision=384 ∧ p.paramBits=8 ∧ p.paramSlots=8) ∨
    (p.precision=896 ∧ p.paramBits=16 ∧ p.paramSlots=4))

instance (p : Params) : Decidable (guards p) := by
  unfold guards
  infer_instance

def guardCheck (p : Params) : Bool := decide (guards p)

theorem frozen_guard_checks : frozenParams.all guardCheck=true := by decide

theorem frozen_guards {p : Params} (hp : p∈frozenParams) : guards p := by
  have hh : guardCheck p=true := (List.all_eq_true.mp frozen_guard_checks) p hp
  exact of_decide_eq_true hh

/-- An actual low-prefix fall cost below N fits the entire exact window
inside the selected finite word. This is a bound, not a C++ word proof. -/
theorem low_window_fits {p : Params} (hp : p∈frozenParams) {E : ℕ}
    (hE : E<p.N) : p.N+p.W+E≤p.precision := by
  have hg:=frozen_guards hp
  unfold guards at hg
  omega

/-- Every stored positive low parameter is below N, so the advertised
8/16-bit parameter type has adequate mathematical range. -/
theorem low_parameters_fit {p : Params} (hp : p∈frozenParams) {a e : ℕ}
    (ha : a<p.N) (he : e<p.N) :
    a<2^p.paramBits ∧ e<2^p.paramBits := by
  have hg:=frozen_guards hp
  unfold guards at hg
  omega

theorem directory_bound {p : Params} (hp : p∈frozenParams) : p.db≤64 := by
  have hg:=frozen_guards hp
  unfold guards at hg
  omega

theorem frozen_metadata_lengths : frozenParams.length=5 := by decide

#print axioms frozen_guard_checks
#print axioms frozen_guards
#print axioms low_window_fits
#print axioms low_parameters_fit
#print axioms directory_bound
#print axioms frozen_metadata_lengths
end CollatzConjecture.RunMITMKey.FrozenRows

/- END FrozenRowGuards.lean -/

/- BEGIN RunJoinSplit.lean -/

/-!
The exact affine split and terminal precision used by the frozen paper206
join.cpp replay.  This imports the original arbitrary-word completeness
module unchanged and preserves its author's credit.  In particular the
high half retains the GLOBAL cumulative rise count after the split.

No row census or compiled-program correctness is asserted here.
-/
namespace CollatzConjecture.RunJoinSplit
open RunCylinder

def falls (w : List Block) : ℕ := (w.map Prod.snd).sum

theorem rises_append (w u : List Block) : rises (w++u)=rises w+rises u := by
  simp [rises,List.map_append,List.sum_append]

theorem falls_append (w u : List Block) : falls (w++u)=falls w+falls u := by
  simp [falls,List.map_append,List.sum_append]

theorem span_eq_rises_add_falls (w : List Block) : span w=rises w+falls w := by
  induction w with
  | nil => simp [span,rises,falls]
  | cons b w ih => simp only [span,rises,falls,List.map_cons,List.sum_cons] at *;omega

theorem length_le_falls {w : List Block} (hw : ∀ b∈w,0<b.2) : w.length≤falls w := by
  induction w with
  | nil => simp [falls]
  | cons b w ih =>
    have hb:=hw b (by simp)
    have ht:=ih (fun c hc => hw c (by simp [hc]))
    simp only [falls,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Splitting an actual chain preserves its exact middle shifted endpoint. -/
theorem chain_append_iff {w u : List Block} {z t : ℕ} :
    Chain (w++u) z t ↔ ∃ y,Chain w z y ∧ Chain u y t := by
  constructor
  · intro h
    induction w generalizing z with
    | nil => exact ⟨z,Chain.nil z,h⟩
    | cons b w ih =>
      obtain ⟨a,e⟩:=b
      cases h with
      | cons ha he hs ht =>
        obtain ⟨y,hy,hu⟩:=ih ht
        exact ⟨y,Chain.cons ha he hs hy,hu⟩
  · rintro ⟨y,hw,hu⟩
    exact hw.append hu

section Ring
variable {R : Type*} [CommRing R]

/-- Concatenating complete runs; no inverse-three hypothesis is needed
for this identity between the existing recursive cylinder expressions. -/
theorem cylinder_append (v : R) (w u : List Block) :
    cylinder v (w++u)=cylinder v w+v^(rises w)*2^(span w)*cylinder v u := by
  induction w with
  | nil => simp [cylinder,rises,span]
  | cons b w ih =>
    obtain ⟨a,e⟩:=b
    simp only [List.cons_append,cylinder,ih,rises,span,List.map_cons,List.sum_cons,pow_add]
    ring

def low (v : R) (w : List Block) : R := cylinder v w-1
def high (v : R) (w u : List Block) : R := (2*v)^(rises w)*cylinder v u

/-- EXACT frozen split L+2^E_h G.  Resetting the high odd count would
omit the factor (2*v)^K_h in G and would give a different search. -/
theorem split_identity (v : R) (w u : List Block) :
    cylinder v (w++u)-1=low v w+2^(falls w)*high v w u := by
  rw [cylinder_append,span_eq_rises_add_falls]
  simp only [low,high,pow_add,mul_pow]
  ring
end Ring

/-- Stronger precision than the original convenience cylinder_root:
the complete span, INCLUDING falls, contributes powers of two. -/
theorem cylinder_root_of_span {M t z y : ℕ} {w : List Block}
    (h : Chain w z y) (hy : 2^t∣y) (hM : M ≤ span w+t) :
    (z : ZMod (2^M))=cylinder (invThree M) w := by
  obtain ⟨k,hk⟩:=hy
  have hi:=chain_identity (invThree M) (invThree_mul M) h
  have hz:=two_pow_zero M (span w+t) hM
  rw [hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hi
  rw [show (invThree M)^(rises w)*2^(span w)*
      ((2 : ZMod (2^M))^t*(k : ZMod (2^M))) =
      (invThree M)^(rises w)*2^(span w+t)*(k : ZMod (2^M)) by
        rw [pow_add];ring,
    hz,mul_zero,zero_mul,add_zero] at hi
  exact hi

/-- A final actual ascent and enough remaining falls provide the entire
published N+E_h+W zero window, uniformly in the number of runs. -/
theorem actual_split_congruence {N W T a e n x y : ℕ}
    {w u : List Block}
    (hpref : Chain (w++u) (n+1) (x+1))
    (last : ThreeRiseArithmetic.Run a e x y)
    (hT : T≤rises (w++u)+a)
    (hwindow : N+W≤T+u.length) :
    let M:=N+falls w+W
    (n : ZMod (2^M))=
      low (invThree M) w+2^(falls w)*high (invThree M) w u := by
  dsimp only
  have hu : ∀ b∈u,0<b.2 := by
    intro b hb
    exact (hpref.positive b (by simp [hb])).2
  have huf:=length_le_falls hu
  have hprec : N+falls w+W ≤ span (w++u)+a := by
    rw [span_eq_rises_add_falls,falls_append]
    omega
  obtain ⟨t,hx,_hy⟩:=last.quotient
  have hc:=cylinder_root_of_span hpref (show 2^a∣x+1 from ⟨t,hx⟩) hprec
  have hs:=split_identity (invThree (N+falls w+W)) w u
  rw [Nat.cast_add,Nat.cast_one] at hc
  linear_combination hc+hs

theorem actual_split_val {N W T a e n x y : ℕ} {w u : List Block}
    (hpref : Chain (w++u) (n+1) (x+1))
    (last : ThreeRiseArithmetic.Run a e x y)
    (hT : T≤rises (w++u)+a) (hwindow : N+W≤T+u.length)
    (hn : n<2^N) :
    let M:=N+falls w+W
    (low (invThree M) w+2^(falls w)*high (invThree M) w u).val=n := by
  dsimp only
  let M:=N+falls w+W
  let : NeZero (2^M) := ⟨by positivity⟩
  have hnM : n<2^M := hn.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [M];omega))
  dsimp only [M] at hnM
  have hc:=actual_split_congruence hpref last hT hwindow
  have hv:=congrArg ZMod.val hc
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hnM] using hv.symm

theorem low_falls_lt {w : List Block} {N : ℕ} (h : span w<N) : falls w<N := by
  rw [span_eq_rises_add_falls] at h
  omega

#print axioms chain_append_iff
#print axioms cylinder_append
#print axioms split_identity
#print axioms cylinder_root_of_span
#print axioms actual_split_congruence
#print axioms actual_split_val
end CollatzConjecture.RunJoinSplit

/- END RunJoinSplit.lean -/

/- BEGIN RunJoinCut.lean -/

/-! The separate low-side cut branch in the frozen join.cpp.
All statements in this draft import the original RunCylinderCoverage.
The source is unverified until checked with the complete canonical import graph.
-/
namespace CollatzConjecture.RunJoinCut
open RunCylinder RunJoinSplit

/-- Source n, not shifted source n+1. Ring subtraction preserves the
all-odd boundary n=2^N-1, for which the shifted decode is zero. -/
def sourceDecode (N : ℕ) (ps : List ℕ) : ℕ :=
  (evalBits (invThree N) 0 0 true ps - 1).val

/-- The final fall endpoint is the full span, even when the list is not
an actual run list. Positivity is only needed for ordered positions. -/
theorem positions_end_mem (q : ℕ) {w : List Block} (hw : w ≠ []) :
    q + span w ∈ positions q w := by
  induction w generalizing q with
  | nil => exact (hw rfl).elim
  | cons b w ih =>
    obtain ⟨a,e⟩ := b
    by_cases hn : w = []
    · subst w
      simp [span,positions,Nat.add_assoc]
    · have ht := ih (q+a+e) hn
      simp only [span,List.map_cons,List.sum_cons] at *
      simpa only [positions,Nat.add_assoc] using
        (List.mem_cons_of_mem (q+a) (List.mem_cons_of_mem (q+a+e) ht))

/-- If the low prefix reaches bit N, its strictly lower positions form a
proper prefix: these are precisely the separate cut candidates, not a
complete low-half table entry. -/
theorem cut_length_lt {N : ℕ} {w : List Block}
    (hw : w ≠ []) (hspan : N ≤ span w) :
    ((positions 0 w).takeWhile fun p => decide (p<N)).length < 2*w.length := by
  have hsub := List.takeWhile_sublist (fun p => decide (p<N)) (l := positions 0 w)
  have hle := hsub.length_le
  have hne : (positions 0 w).takeWhile (fun p => decide (p<N)) ≠ positions 0 w := by
    intro he
    have hend : span w ∈ positions 0 w := by simpa using positions_end_mem 0 hw
    have hmem : span w ∈ (positions 0 w).takeWhile (fun p => decide (p<N)) := by
      rw [he]; exact hend
    have hs := of_decide_eq_true (List.mem_takeWhile_imp (p:=fun x => decide (x<N)) hmem)
    omega
  have hlt : ((positions 0 w).takeWhile fun p => decide (p<N)).length <
      (positions 0 w).length := by
    by_contra hn
    have heq := hsub.eq_of_length (by omega)
    exact hne heq
  simpa only [positions_length] using hlt

/-- Every source whose low prefix reaches the height bound is simulated
by the actual finite cut domain, including odd/even cuts and the root
all-odd string. No assumption about a high half is needed. -/
theorem actual_cut_coverage {N n x : ℕ} {w : List Block}
    (hpref : Chain w (n+1) (x+1)) (hN : 0<N)
    (hspan : N ≤ span w) (hn : n<2^N) :
    ∃ ps ∈ candidateWords N w.length,
      ps.length < 2*w.length ∧ sourceDecode N ps = n := by
  let ps := (positions 0 w).takeWhile fun p => decide (p<N)
  have hw : w ≠ [] := by
    intro he; subst w; simp [span] at hspan; omega
  have hpair := positions_pairwise hpref.positive 0
  have hp : ps.Pairwise (· < ·) := hpair.sublist (List.takeWhile_sublist _)
  have hb : ∀ p∈ps,0<p ∧ p<N := by
    intro p hm
    exact ⟨positions_above hpref.positive 0 p (List.takeWhile_subset _ hm),
      of_decide_eq_true (List.mem_takeWhile_imp (p:=fun x => decide (x<N)) hm)⟩
  have hlen : ps.length<2*w.length := cut_length_lt hw hspan
  refine ⟨ps,sparse_word_mem hp hb (by omega),hlen,?_⟩
  have hc := cylinder_root_of_span hpref (show 2^0∣x+1 by simp) (by simpa using hspan)
  have he := eval_positions (invThree N) w 0 0
  simp only [pow_zero,one_mul] at he
  have hcut := evalBits_takeWhile (invThree N) (positions 0 w) hpair 0 0 true
  have hz : (n : ZMod (2^N)) = evalBits (invThree N) 0 0 true ps-1 := by
    have hh := hc.trans (he.symm.trans hcut)
    rw [Nat.cast_add,Nat.cast_one] at hh
    linear_combination hh
  let : NeZero (2^N) := ⟨by positivity⟩
  have hv := congrArg ZMod.val hz
  simpa only [sourceDecode,ZMod.val_natCast,Nat.mod_eq_of_lt hn] using hv.symm

#print axioms positions_end_mem
#print axioms cut_length_lt
#print axioms actual_cut_coverage
end CollatzConjecture.RunJoinCut

/- END RunJoinCut.lean -/

/- BEGIN RunJoinHighCode.lean -/

/-!
Finite high-half position codes for the frozen paper206 join.cpp search.
The first high ascent is lifted by the GLOBAL preceding rise count K.
Truncation is justified only after multiplication by the actual 2^E_h.
This file asserts no finite census and no compiled-program correctness.
-/
namespace CollatzConjecture.RunJoinHighCode
open RunCylinder RunJoinSplit

def liftFirst (K : ℕ) : List Block → List Block
  | [] => []
  | (a,e)::w => (K+a,e)::w

theorem positions_liftFirst (K : ℕ) (w : List Block) :
    positions 0 (liftFirst K w)=positions K w := by
  cases w with
  | nil => rfl
  | cons b w =>
    obtain ⟨a,e⟩:=b
    simp [liftFirst,positions]

theorem cylinder_liftFirst {R : Type*} [CommRing R]
    (v : R) (K : ℕ) (w : List Block) :
    cylinder v (liftFirst K w)=(2*v)^K*cylinder v w := by
  cases w with
  | nil => simp [liftFirst,cylinder]
  | cons b w =>
    obtain ⟨a,e⟩:=b
    simp only [liftFirst,cylinder,pow_add,mul_pow]
    ring

/-- A bit omitted at P vanishes in modulus 2^M after scaling by 2^E.
The published exact-window choice is M=P+E; the inequality version avoids
transporting ZMod along an equality of reordered natural sums. -/
theorem scaled_pow_zero {M P E p : ℕ} (hM : M≤P+E) (hp : P≤p) :
    (2 : ZMod (2^M))^E*2^p=0 := by
  rw [←pow_add]
  exact two_pow_zero M (E+p) (by omega)

theorem scaled_evalBits_zero {M P E : ℕ} (hM : M≤P+E)
    (v : ZMod (2^M)) (ps : List ℕ) (hp : ∀ p∈ps,P≤p)
    (A q : ℕ) (sign : Bool) :
    (2 : ZMod (2^M))^E*evalBits v A q sign ps=0 := by
  induction ps generalizing A q sign with
  | nil => cases sign <;> simp [evalBits]
  | cons p ps ih =>
    have hz (B : ℕ) : (2 : ZMod (2^M))^E*(v^B*2^p)=0 := by
      calc
        _ = v^B*((2 : ZMod (2^M))^E*2^p) := by ring
        _ = 0 := by rw [scaled_pow_zero hM (hp p (by simp)),mul_zero]
    have ht:=ih (fun p hp' => hp p (by simp [hp']))
    cases sign <;>
      simp only [evalBits,mul_add,neg_mul,mul_neg,hz,ht,neg_zero,zero_add]

theorem scaled_evalBits_takeWhile {M P E : ℕ} (hM : M≤P+E)
    (v : ZMod (2^M)) (ps : List ℕ) (hp : ps.Pairwise (· < ·))
    (A q : ℕ) (sign : Bool) :
    (2 : ZMod (2^M))^E*evalBits v A q sign ps=
      2^E*evalBits v A q sign (ps.takeWhile fun p => decide (p<P)) := by
  induction ps generalizing A q sign with
  | nil => cases sign <;> rfl
  | cons p ps ih =>
    obtain ⟨hp,ht⟩:=List.pairwise_cons.mp hp
    by_cases h : p<P
    · cases sign <;> simp [h,evalBits,mul_add,ih ht]
    · have hz : ∀ k∈p::ps,P≤k := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · omega
        · have := hp k hk;omega
      rw [scaled_evalBits_zero hM v (p::ps) hz A q sign]
      simp [h,evalBits]

def highCode (P K : ℕ) (w : List Block) : List ℕ :=
  (positions K w).takeWhile fun p => decide (p<P)

theorem highCode_pairwise {P K : ℕ} {w : List Block}
    (hw : ∀ b∈w,0<b.1 ∧ 0<b.2) :
    (highCode P K w).Pairwise (· < ·) :=
  (positions_pairwise hw K).sublist (List.takeWhile_sublist _)

theorem highCode_below {P K : ℕ} {w : List Block} :
    ∀ p∈highCode P K w,p<P := by
  intro p hp
  exact of_decide_eq_true (List.mem_takeWhile_imp (p:=fun x => decide (x<P)) hp)

theorem highCode_length_le (P K : ℕ) (w : List Block) :
    (highCode P K w).length≤2*w.length :=
  (List.takeWhile_sublist _).length_le.trans_eq (positions_length K w)

theorem highCode_above {P K : ℕ} {w : List Block}
    (hw : ∀ b∈w,0<b.1 ∧ 0<b.2) :
    ∀ p∈highCode P K w,K<p := by
  intro p hp
  exact positions_above hw K p (List.takeWhile_subset _ hp)

theorem highCode_mem {P K : ℕ} {w : List Block}
    (hw : ∀ b∈w,0<b.1 ∧ 0<b.2) :
    highCode P K w∈candidateWords P w.length := by
  have hp:=positions_pairwise hw K
  apply sparse_word_mem (hp.sublist (List.takeWhile_sublist _))
  · intro p hps
    have ha:=highCode_above hw p hps
    have hb:=of_decide_eq_true (List.mem_takeWhile_imp (p:=fun x => decide (x<P)) hps)
    exact ⟨by omega,hb⟩
  · exact (List.takeWhile_sublist _).length_le.trans_eq (positions_length K w)

/-- The finite code uses GLOBAL high odd counts. Bits at or above P
may be discarded only in the scaled expression occurring in the join. -/
theorem scaled_high_eq_code {M P E : ℕ} (hM : M≤P+E)
    (v : ZMod (2^M)) (w u : List Block)
    (hu : ∀ b∈u,0<b.1 ∧ 0<b.2) :
    (2 : ZMod (2^M))^E*high v w u=
      2^E*evalBits v 0 0 true (highCode P (rises w) u) := by
  have he:=eval_positions v (liftFirst (rises w) u) 0 0
  simp only [pow_zero,one_mul,positions_liftFirst,cylinder_liftFirst] at he
  have hc:=scaled_evalBits_takeWhile hM v (positions (rises w) u)
    (positions_pairwise hu (rises w)) 0 0 true
  exact (congrArg (fun z : ZMod (2^M) => 2^E*z) he).symm.trans hc

/-- Reconstruction for an actual prefix plus terminal ascent, with the
published P=N+W and exact modulus M=N+E_h+W. -/
theorem actual_split_code_congruence {N W T a e n x y : ℕ}
    {w u : List Block}
    (hpref : Chain (w++u) (n+1) (x+1))
    (last : ThreeRiseArithmetic.Run a e x y)
    (hT : T≤rises (w++u)+a) (hwindow : N+W≤T+u.length) :
    let M:=N+falls w+W
    (n : ZMod (2^M))=low (invThree M) w+
      2^(falls w)*evalBits (invThree M) 0 0 true
        (highCode (N+W) (rises w) u) := by
  dsimp only
  have hu : ∀ b∈u,0<b.1 ∧ 0<b.2 := by
    intro b hb
    exact hpref.positive b (by simp [hb])
  have hs:=actual_split_congruence hpref last hT hwindow
  have hc:=scaled_high_eq_code (P:=N+W) (E:=falls w)
    (by omega : N+falls w+W≤(N+W)+falls w)
    (invThree (N+falls w+W)) w u hu
  exact hs.trans (congrArg (fun z => low (invThree (N+falls w+W)) w+z) hc)

/-- Every actual split has a finite high code in the existing candidate
domain; the code's positions lie strictly above the low cumulative rise. -/
theorem actual_split_finite_code {N W T a e n x y : ℕ}
    {w u : List Block}
    (hpref : Chain (w++u) (n+1) (x+1))
    (last : ThreeRiseArithmetic.Run a e x y)
    (hT : T≤rises (w++u)+a) (hwindow : N+W≤T+u.length) :
    let M:=N+falls w+W
    ∃ ps∈candidateWords (N+W) u.length,
      (∀ p∈ps,rises w<p) ∧
      (n : ZMod (2^M))=low (invThree M) w+
        2^(falls w)*evalBits (invThree M) 0 0 true ps := by
  dsimp only
  have hu : ∀ b∈u,0<b.1 ∧ 0<b.2 := by
    intro b hb
    exact hpref.positive b (by simp [hb])
  exact ⟨highCode (N+W) (rises w) u,highCode_mem hu,highCode_above hu,
    actual_split_code_congruence hpref last hT hwindow⟩

theorem actual_split_finite_code_val {N W T a e n x y : ℕ}
    {w u : List Block}
    (hpref : Chain (w++u) (n+1) (x+1))
    (last : ThreeRiseArithmetic.Run a e x y)
    (hT : T≤rises (w++u)+a) (hwindow : N+W≤T+u.length)
    (hn : n<2^N) :
    let M:=N+falls w+W
    ∃ ps∈candidateWords (N+W) u.length,
      (∀ p∈ps,rises w<p) ∧
      (low (invThree M) w+
        2^(falls w)*evalBits (invThree M) 0 0 true ps).val=n := by
  dsimp only
  let M:=N+falls w+W
  let : NeZero (2^M) := ⟨by positivity⟩
  obtain ⟨ps,hps,ha,hc⟩:=actual_split_finite_code hpref last hT hwindow
  have hnM : n<2^M := hn.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [M];omega))
  dsimp only [M] at hnM
  refine ⟨ps,hps,ha,?_⟩
  have hv:=congrArg ZMod.val hc
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hnM] using hv.symm

#print axioms positions_liftFirst
#print axioms cylinder_liftFirst
#print axioms scaled_evalBits_takeWhile
#print axioms scaled_high_eq_code
#print axioms actual_split_finite_code_val
end CollatzConjecture.RunJoinHighCode

/- END RunJoinHighCode.lean -/

/- BEGIN RunJoinReplay.lean -/

/-!
Finite arithmetic validation of the parameter records returned by the
frozen paper206 `join.cpp` simulation.  This is an exact mathematical
checker for a reported run trace, not a verification of compiled GMP code,
its allocation bounds, or a complete row census.  The existing canonical
Run predicate and its arbitrary-word cylinder coverage retain their
original authors' credit.
-/
namespace CollatzConjecture.RunJoinReplay
open RunCylinder

/-- The odd quotient after the reported ascent.  Divisibility is checked,
not silently inferred from the natural division. -/
def quotient (a x : ℕ) : ℕ := (x+1)/2^a

/-- The natural endpoint computed by the published quotient formula.
The checker below also verifies the exact unsaturated integer equation. -/
def runEnd (a e x : ℕ) : ℕ := (3^a*quotient a x-1)/2^e

/-- A finite, decidable check of one reported ascent/descent record. -/
def runCheck (a e x y : ℕ) : Bool := decide
  (1≤a ∧ 1≤e ∧ y%2=1 ∧ x+1=2^a*quotient a x ∧
    3^a*quotient a x=2^e*y+1)

theorem quotient_eq {a e x y : ℕ} (h : ThreeRiseArithmetic.Run a e x y) :
    ∃ t, quotient a x=t ∧ x+1=2^a*t ∧ 3^a*t=2^e*y+1 := by
  obtain ⟨t,hx,hy⟩:=h.quotient
  have ht : quotient a x=t := by
    unfold quotient
    rw [hx]
    exact Nat.mul_div_right _ (by positivity)
  exact ⟨t,ht,hx,hy⟩

theorem runCheck_iff (a e x y : ℕ) :
    runCheck a e x y=true ↔ ThreeRiseArithmetic.Run a e x y := by
  simp only [runCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,he,hy,hx,hq⟩
    exact ⟨ha,he,Nat.odd_iff.mpr hy,⟨quotient a x,hx,hq⟩⟩
  · intro h
    obtain ⟨t,ht,hx,hy⟩:=quotient_eq h
    exact ⟨h.apos,h.epos,Nat.odd_iff.mp h.yodd,by simpa [ht] using hx,
      by simpa [ht] using hy⟩

/-- A successful record uses precisely the endpoint computed by replay. -/
theorem runEnd_eq {a e x y : ℕ} (h : ThreeRiseArithmetic.Run a e x y) :
    runEnd a e x=y := by
  obtain ⟨t,ht,_hx,hy⟩:=quotient_eq h
  unfold runEnd
  rw [ht]
  have hn : 3^a*t-1=2^e*y := by omega
  rw [hn]
  exact Nat.mul_div_right _ (by positivity)

theorem run_source_odd {a e x y : ℕ} (h : ThreeRiseArithmetic.Run a e x y) :
    Odd x := by
  obtain ⟨t,hx,_hy⟩:=h.quotient
  have ha : ∃ j,a=j+1 := ⟨a-1,by have:=h.apos;omega⟩
  obtain ⟨j,hj⟩:=ha
  have he : (2:ℕ)^a%2=0 := by rw [hj,pow_succ];omega
  have hm:=congrArg (fun n : ℕ => n%2) hx
  simp only [Nat.mul_mod,he,zero_mul,Nat.zero_mod] at hm
  exact Nat.odd_iff.mpr (by omega)

theorem run_source_pos {a e x y : ℕ} (h : ThreeRiseArithmetic.Run a e x y) :
    0<x := by
  have hh:=Nat.odd_iff.mp (run_source_odd h)
  omega

theorem run_target_pos {a e x y : ℕ} (h : ThreeRiseArithmetic.Run a e x y) :
    0<y := by
  have hh:=Nat.odd_iff.mp h.yodd
  omega

/-- Odd positive quotient and endpoint certify that the reported ascent
and descent lengths are exact, rather than arbitrary lower bounds. -/
theorem runCheck_exact {a e x y : ℕ} (h : runCheck a e x y=true) :
    0<x ∧ Odd x ∧ 0<y ∧ Odd y ∧
      ∃ t,0<t ∧ t%2=1 ∧ x+1=2^a*t ∧ 3^a*t=2^e*y+1 := by
  have hr:=(runCheck_iff a e x y).mp h
  exact ⟨run_source_pos hr,run_source_odd hr,run_target_pos hr,hr.yodd,
    ThreeRiseArithmetic.run_quotient hr⟩

/-- Actual integer run paths.  This semantic relation is separate from
the computable checker; its equivalence is proved below. -/
inductive ActualRuns : List Block → ℕ → ℕ → Prop
  | nil (x : ℕ) : ActualRuns [] x x
  | cons {a e x y z : ℕ} {w : List Block}
      (step : ThreeRiseArithmetic.Run a e x y) (tail : ActualRuns w y z) :
      ActualRuns ((a,e)::w) x z

theorem ActualRuns.append {w u : List Block} {x y z : ℕ}
    (h : ActualRuns w x y) (g : ActualRuns u y z) : ActualRuns (w++u) x z := by
  induction h with
  | nil => exact g
  | cons hs _ ih => exact .cons hs (ih g)

theorem ActualRuns.chain {w : List Block} {x y : ℕ} (h : ActualRuns w x y) :
    Chain w (x+1) (y+1) := by
  induction h with
  | nil x => exact .nil (x+1)
  | cons hs _ ih =>
    simpa only [List.singleton_append] using (of_actual_run hs).append ih

theorem ActualRuns.target_odd {w : List Block} {x y : ℕ}
    (h : ActualRuns w x y) (hx : Odd x) : Odd y := by
  induction h with
  | nil => exact hx
  | cons hs _ ih => exact ih hs.yodd

theorem ActualRuns.target_pos {w : List Block} {x y : ℕ}
    (h : ActualRuns w x y) (hx : Odd x) : 0<y := by
  have ho:=Nat.odd_iff.mp (h.target_odd hx)
  omega

theorem ActualRuns.split {w u : List Block} {x z : ℕ} :
    ActualRuns (w++u) x z ↔ ∃ y,ActualRuns w x y ∧ ActualRuns u y z := by
  constructor
  · intro h
    induction w generalizing x with
    | nil => exact ⟨x,.nil x,h⟩
    | cons b w ih =>
      obtain ⟨a,e⟩:=b
      cases h with
      | cons hs ht =>
        obtain ⟨y,hy,hu⟩:=ih ht
        exact ⟨y,.cons hs hy,hu⟩
  · rintro ⟨y,hw,hu⟩
    exact hw.append hu

/-- The deterministic endpoint returned by exact mathematical replay. -/
def traceEnd : List Block → ℕ → ℕ
  | [], x => x
  | (a,e)::w, x => traceEnd w (runEnd a e x)

theorem ActualRuns.end_eq {w : List Block} {x y : ℕ} (h : ActualRuns w x y) :
    traceEnd w x=y := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    simp only [traceEnd,runEnd_eq hs]
    exact ih

theorem ActualRuns.endpoint_unique {w : List Block} {x y z : ℕ}
    (h : ActualRuns w x y) (g : ActualRuns w x z) : y=z := by
  exact h.end_eq.symm.trans g.end_eq

/-- The checker follows the computed endpoint at every step. -/
def traceCheck : List Block → ℕ → Bool
  | [], _ => true
  | (a,e)::w, x => runCheck a e x (runEnd a e x) && traceCheck w (runEnd a e x)

theorem traceCheck_iff (w : List Block) (x : ℕ) :
    traceCheck w x=true ↔ ∃ y,ActualRuns w x y := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro _;exact ⟨x,.nil x⟩
    · intro _;rfl
  | cons b w ih =>
    obtain ⟨a,e⟩:=b
    simp only [traceCheck,Bool.and_eq_true]
    constructor
    · rintro ⟨hs,ht⟩
      obtain ⟨y,hy⟩:=(ih _).mp ht
      exact ⟨y,.cons ((runCheck_iff _ _ _ _).mp hs) hy⟩
    · rintro ⟨z,h⟩
      cases h with
      | cons hs ht =>
        have he:=runEnd_eq hs
        refine ⟨(runCheck_iff _ _ _ _).mpr ?_,(ih _).mpr ?_⟩
        · simpa only [he] using hs
        · exact ⟨z,by simpa only [he] using ht⟩

theorem traceCheck_sound {w : List Block} {x : ℕ} (h : traceCheck w x=true) :
    ActualRuns w x (traceEnd w x) := by
  obtain ⟨y,hy⟩:=(traceCheck_iff w x).mp h
  simpa only [hy.end_eq] using hy

theorem traceCheck_complete {w : List Block} {x y : ℕ} (h : ActualRuns w x y) :
    traceCheck w x=true := (traceCheck_iff w x).mpr ⟨y,h⟩

/-- A reported `r`-run hit includes the complete returned parameter list
and the exact threshold.  Neither a coarse key nor a zero window is
substituted for this final test. -/
def hitCheck (r T x : ℕ) (w : List Block) : Bool :=
  decide (0<x ∧ x%2=1 ∧ w.length=r ∧ T≤rises w) && traceCheck w x

theorem hitCheck_iff (r T x : ℕ) (w : List Block) :
    hitCheck r T x w=true ↔
      0<x ∧ x%2=1 ∧ w.length=r ∧ T≤rises w ∧ ∃ y,ActualRuns w x y := by
  simp only [hitCheck,Bool.and_eq_true,decide_eq_true_eq,traceCheck_iff]
  tauto

/-- The height cutoff is `x<2^N`, equivalently `x+1<=2^N`.
In particular the all-odd boundary start `2^N-1` is retained. -/
def rowHitCheck (r N T x : ℕ) (w : List Block) : Bool :=
  decide (x<2^N) && hitCheck r T x w

theorem rowHitCheck_iff (r N T x : ℕ) (w : List Block) :
    rowHitCheck r N T x w=true ↔
      x<2^N ∧ 0<x ∧ x%2=1 ∧ w.length=r ∧ T≤rises w ∧ ∃ y,ActualRuns w x y := by
  simp only [rowHitCheck,Bool.and_eq_true,decide_eq_true_eq,hitCheck_iff]

/-- A validated row hit provides the canonical cylinder input directly. -/
theorem rowHitCheck_chain {r N T x : ℕ} {w : List Block}
    (h : rowHitCheck r N T x w=true) :
    x<2^N ∧ 0<x ∧ w.length=r ∧ T≤rises w ∧
      Chain w (x+1) (traceEnd w x+1) := by
  obtain ⟨hb,hp,_ho,hl,ht,y,hy⟩:=(rowHitCheck_iff r N T x w).mp h
  exact ⟨hb,hp,hl,ht,by simpa only [hy.end_eq] using hy.chain⟩

/-- Existing actual-run arrays supply a checked parameter record;
the checker does not assume an unproved simulation converse. -/
theorem of_actual_profile (a e x : ℕ → ℕ) (k : ℕ) :
    (∀ i<k,ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1))) →
    ActualRuns ((List.range k).map fun i => (a i,e i)) (x 0) (x k) := by
  induction k with
  | zero => intro _;simpa using ActualRuns.nil (x 0)
  | succ k ih =>
    intro h
    have hp:=ih (fun i hi => h i (by omega))
    have hl:=ActualRuns.cons (h k (by omega)) (ActualRuns.nil (x (k+1)))
    simpa only [List.range_succ,List.map_append,List.map_singleton] using hp.append hl

/-- Conversely every actual violating run array supplies a concrete
accepted record.  This covers the exact list and score, not merely its
length or a putative run hypothesis bundled into the checker. -/
theorem hitCheck_of_actual_profile (a e x : ℕ → ℕ) (r T : ℕ)
    (h : ∀ i<r,ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)))
    (hp : 0<x 0) (ho : x 0%2=1)
    (ht : T≤((List.range r).map a).sum) :
    hitCheck r T (x 0) ((List.range r).map fun i => (a i,e i))=true := by
  apply (hitCheck_iff _ _ _ _).mpr
  refine ⟨hp,ho,by simp,?_,x r,of_actual_profile a e x r h⟩
  simpa only [rises,List.map_map,Function.comp_def] using ht

theorem rowHitCheck_of_actual_profile (a e x : ℕ → ℕ) (r N T : ℕ)
    (h : ∀ i<r,ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)))
    (hp : 0<x 0) (ho : x 0%2=1) (hb : x 0<2^N)
    (ht : T≤((List.range r).map a).sum) :
    rowHitCheck r N T (x 0) ((List.range r).map fun i => (a i,e i))=true := by
  simp only [rowHitCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hb,hitCheck_of_actual_profile a e x r T h hp ho ht⟩

/-- Literal original smallest-row hit, from the unchanged published
unpruned engine.  This is a finite path, NOT an asserted cycle. -/
def sampleStart : ℕ := 4218937328609174977960959
def sampleParameters : List Block := [(10,1),(3,1),(5,2),(14,3),(66,1)]

theorem sample_hit : rowHitCheck 5 82 98 sampleStart sampleParameters=true := by
  decide +kernel

/-- The same returned record has score exactly98, so threshold99 rejects. -/
theorem sample_threshold_mutation : rowHitCheck 5 82 99 sampleStart sampleParameters=false := by
  decide +kernel

theorem sample_score : rises sampleParameters=98 := by decide +kernel

theorem sample_actual :
    ActualRuns sampleParameters sampleStart
      2977875222685106763775280601809692937605 := by
  have h : traceCheck sampleParameters sampleStart=true := by decide +kernel
  have he : traceEnd sampleParameters sampleStart=
      2977875222685106763775280601809692937605 := by decide +kernel
  simpa only [he] using traceCheck_sound h

#print axioms runCheck_iff
#print axioms runCheck_exact
#print axioms runEnd_eq
#print axioms traceCheck_iff
#print axioms traceCheck_sound
#print axioms hitCheck_iff
#print axioms rowHitCheck_iff
#print axioms rowHitCheck_chain
#print axioms of_actual_profile
#print axioms hitCheck_of_actual_profile
#print axioms rowHitCheck_of_actual_profile
#print axioms sample_hit
#print axioms sample_threshold_mutation
#print axioms sample_actual
end CollatzConjecture.RunJoinReplay

/- END RunJoinReplay.lean -/

/- BEGIN RunJoinCompleteness.lean -/

/-!
Finite mathematical cut-or-join correspondence for the frozen paper206
algorithm. Acceptance contains computable parameter/code/window/key tests
and exact integer replay; it never assumes an actual Run or an actual
trajectory as one of its fields. Coverage constructs the finite codes from
an actual run path. Duplicated codes are allowed; no bijection is asserted.

This is not a verification of compiled C++/GMP, paging/allocation bounds,
the p3[1100] abort, or a completed finite census. Those implementation and
census obligations remain separate. The original algorithm and canonical
Run/cylinder authors retain their credit.
-/
namespace CollatzConjecture.RunJoinCompleteness
open RunCylinder RunJoinSplit RunJoinReplay RunJoinCut RunJoinHighCode RunMITMKey

/-- An explicit finite alphabet; positivity is checked separately. -/
def blockAlphabet (N : ℕ) : List Block := (List.range N).product (List.range N)

/-- All bounded lists of h complete run records, before the span filter. -/
def boundedWords (N : ℕ) : ℕ → List (List Block)
  | 0 => [[]]
  | h+1 => (blockAlphabet N).flatMap fun b =>
      (boundedWords N h).map fun w => b::w

theorem boundedWords_length {N h : ℕ} {w : List Block}
    (hm : w∈boundedWords N h) : w.length=h := by
  induction h generalizing w with
  | zero =>
    simp only [boundedWords,List.mem_singleton] at hm
    subst w
    rfl
  | succ h ih =>
    obtain ⟨b,_hb,hmem⟩:=List.mem_flatMap.mp hm
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hmem
    simpa only [List.length_cons] using congrArg Nat.succ (ih hu)

theorem boundedWords_complete {N : ℕ} (w : List Block)
    (hw : ∀ b∈w,b.1<N ∧ b.2<N) : w∈boundedWords N w.length := by
  revert hw
  induction w with
  | nil => intro _;simp [boundedWords]
  | cons b w ih =>
    intro hw
    have hb:=hw b (by simp)
    have ht:=ih (fun c hc => hw c (by simp [hc]))
    apply List.mem_flatMap.mpr
    refine ⟨b,?_,List.mem_map.mpr ⟨w,ht,rfl⟩⟩
    exact List.mem_product.mpr ⟨List.mem_range.mpr hb.1,List.mem_range.mpr hb.2⟩

theorem block_span_le {b : Block} {w : List Block} (hb : b∈w) :
    b.1+b.2≤ span w := by
  revert hb
  induction w with
  | nil => intro hb;simp at hb
  | cons c w ih =>
    intro hb
    simp only [List.mem_cons] at hb
    simp only [span,List.map_cons,List.sum_cons]
    rcases hb with rfl | hb
    · omega
    · have hh:=ih hb
      simp only [span] at hh
      omega

/-- The actual low table domain: exactly h positive complete runs whose
full parity span is strictly below N. -/
def lowWords (N h : ℕ) : List (List Block) :=
  (boundedWords N h).filter fun w =>
    decide ((∀ b∈w,0<b.1 ∧ 0<b.2) ∧ span w<N)

theorem lowWords_sound {N h : ℕ} {w : List Block} (hm : w∈lowWords N h) :
    w.length=h ∧ (∀ b∈w,0<b.1 ∧ 0<b.2) ∧ span w<N := by
  simp only [lowWords,List.mem_filter,decide_eq_true_eq] at hm
  exact ⟨boundedWords_length hm.1,hm.2.1,hm.2.2⟩

theorem lowWords_complete {N h : ℕ} {w : List Block}
    (hlen : w.length=h) (hpos : ∀ b∈w,0<b.1 ∧ 0<b.2) (hs : span w<N) :
    w∈lowWords N h := by
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · rw [←hlen]
    apply boundedWords_complete
    intro b hb
    have hl:=block_span_le hb
    omega
  · simp only [decide_eq_true_eq]
    exact ⟨hpos,hs⟩

/-- Low cut strings have fewer than 2h transitions, separately from the
complete low table. The empty string retains the all-odd boundary. -/
def cutCheck (N h n : ℕ) (ps : List ℕ) : Bool := decide
  (ps∈candidateWords N h ∧ ps.length<2*h ∧ sourceDecode N ps=n)

def precision (N W : ℕ) (w : List Block) : ℕ := N+falls w+W

def joinLow (N W : ℕ) (w : List Block) : ZMod (2^(precision N W w)) :=
  low (invThree (precision N W w)) w

def joinHigh (N W : ℕ) (w : List Block) (ps : List ℕ) :
    ZMod (2^(precision N W w)) :=
  evalBits (invThree (precision N W w)) 0 0 true ps

def joinDecode (N W : ℕ) (w : List Block) (ps : List ℕ) : ℕ :=
  (joinLow N W w+2^(falls w)*joinHigh N W w ps).val

def entryDistance (N W : ℕ) (w : List Block) (ps : List ℕ) : ℕ :=
  cyclic (2^64) (key (N+W) (joinHigh N W w ps).val)
    (key (N+W) (lowKeyResidue (N+W) (falls w) (joinLow N W w).val))

/-- Every acceptance field is a finite or concrete integer test. The
high first-rise sentinel is exactly the published 1<<20 convention. -/
def joinCheck (N W h g db n : ℕ) (w : List Block) (ps : List ℕ) : Bool := decide
  (w∈lowWords N h ∧ ps∈candidateWords (N+W) g ∧
    (∀ p∈ps,rises w<p) ∧ rises w<ps.headD (2^20) ∧
    joinDecode N W w ps=n ∧
    exactResidue N W (falls w) (joinLow N W w).val (joinHigh N W w ps).val<2^N ∧
    entryDistance N W w ps≤bound W (falls w) ∧
    entryDistance N W w ps≤bound W h ∧
    scannedBucket db (key (N+W) (joinHigh N W w ps).val) (bound W h)
      (key (N+W) (lowKeyResidue (N+W) (falls w) (joinLow N W w).val)))

theorem exactResidue_eq_joinDecode (N W : ℕ) (w : List Block) (ps : List ℕ) :
    exactResidue N W (falls w) (joinLow N W w).val (joinHigh N W w ps).val=
      joinDecode N W w ps := by
  unfold exactResidue joinDecode
  rw [show N+W+falls w=precision N W w by unfold precision;omega]
  exact (zmod_add_pow_mul_val _ _ (joinLow N W w) (joinHigh N W w ps)).symm

/-- A reconstructed bounded source necessarily passes every real filter;
the coarse key and bucket scan are consequences, not substitutes for the
full exact window. -/
theorem joinCheck_of_decode {N W h g db n : ℕ} {w : List Block} {ps : List ℕ}
    (hN : N≤2^20) (hW : 1≤W) (hh : 1≤h) (hdb : db≤64)
    (hlow : w∈lowWords N h) (hhigh : ps∈candidateWords (N+W) g)
    (habove : ∀ p∈ps,rises w<p) (hdecode : joinDecode N W w ps=n)
    (hn : n<2^N) : joinCheck N W h g db n w ps=true := by
  obtain ⟨hlen,hpos,hspan⟩:=lowWords_sound hlow
  have hE : falls w≤N := by
    have hs:=span_eq_rises_add_falls w
    omega
  have hhE : h≤falls w := by
    rw [←hlen]
    exact length_le_falls (fun b hb => (hpos b hb).2)
  have hsentinel : rises w<ps.headD (2^20) := by
    cases ps with
    | nil =>
      have hs:=rises_le_span w
      simpa only [List.headD_nil] using (show rises w<2^20 by omega)
    | cons p ps => simpa only [List.headD_cons] using habove p (by simp)
  have hw : exactResidue N W (falls w) (joinLow N W w).val
      (joinHigh N W w ps).val<2^N := by
    rw [exactResidue_eq_joinDecode,hdecode]
    exact hn
  have he := exact_window_passes_entry hE hw
  have hp := he.trans (bound_mono hhE)
  have hb := exact_window_bucket_scanned hE hhE hW hh hdb hw
  simp only [joinCheck,decide_eq_true_eq]
  exact ⟨hlow,hhigh,habove,hsentinel,hdecode,hw,he,hp,hb⟩

/-- A finite candidate code, before the exact trajectory replay. -/
def Candidate (r N _T h W db n : ℕ) : Prop :=
  (∃ ps,cutCheck N h n ps=true) ∨
    ∃ w ps,joinCheck N W h (r-1-h) db n w ps=true

/-- A returned record is accepted only after the final exact arithmetic
replay, including every returned run parameter and the threshold. -/
def Accepted (r N T h W db n : ℕ) (full : List Block) : Prop :=
  Candidate r N T h W db n ∧ rowHitCheck r N T n full=true

theorem exists_append_singleton {α : Type*} {w : List α} (hw : w≠[]) :
    ∃ u b,w=u++[b] := by
  revert hw
  induction w with
  | nil => intro hw;exact (hw rfl).elim
  | cons b w ih =>
    intro hw
    by_cases ht : w=[]
    · exact ⟨[],b,by simp [ht]⟩
    · obtain ⟨u,c,hu⟩:=ih ht
      exact ⟨b::u,c,by simp only [hu,List.cons_append]⟩

/-- Every exact violating record is visited either through the separate
low-cut domain or through a complete low half and finite high code.
The proof constructs codes; actual-run evidence is never an acceptance
field. This is mathematical algorithm completeness, not a finite census. -/
theorem candidate_of_hit {r N T h W db n : ℕ} {full : List Block}
    (hN : 0<N) (hmax : N≤2^20) (hW : 1≤W) (hh : 1≤h)
    (hhr : h<r) (hdb : db≤64) (hwindow : N+W≤T+(r-1-h))
    (hhit : rowHitCheck r N T n full=true) : Candidate r N T h W db n := by
  obtain ⟨hn,_hpos,_hodd,hlen,hscore,y,hpath⟩:=(rowHitCheck_iff _ _ _ _ _).mp hhit
  have hnonempty : full≠[] := by intro he;subst full;simp at hlen;omega
  obtain ⟨pref,b,hfull⟩:=exists_append_singleton hnonempty
  obtain ⟨a,e⟩:=b
  subst full
  obtain ⟨x,hpref,htail⟩:=(ActualRuns.split).mp hpath
  cases htail with
  | cons last hnil =>
    cases hnil
    let w:=pref.take h
    let u:=pref.drop h
    have hwu : w++u=pref := List.take_append_drop h pref
    have hlenpref : pref.length+1=r := by
      simpa only [List.length_append,List.length_singleton] using hlen
    have hwlen : w.length=h := by
      simp only [w,List.length_take]
      omega
    have hulen : u.length=r-1-h := by
      simp only [u,List.length_drop]
      omega
    have hpp : ActualRuns (w++u) n x := by simpa only [hwu] using hpref
    obtain ⟨mid,hwpath,_hupath⟩:=(ActualRuns.split).mp hpp
    by_cases hcut : N≤ span w
    · obtain ⟨ps,hps,hshort,hdecode⟩:=actual_cut_coverage hwpath.chain hN hcut hn
      left
      refine ⟨ps,?_⟩
      simp only [cutCheck,decide_eq_true_eq]
      exact ⟨by simpa only [hwlen] using hps,
        by simpa only [hwlen] using hshort,hdecode⟩
    · have hspan : span w<N := by omega
      have hlow:=lowWords_complete hwlen hwpath.chain.positive hspan
      have hs : T≤rises (w++u)+a := by
        rw [hwu]
        simpa [rises,List.map_append,List.sum_append] using hscore
      have hw : N+W≤T+u.length := by simpa only [hulen] using hwindow
      obtain ⟨ps,hps,habove,hdecode⟩:=
        actual_split_finite_code_val hpp.chain last hs hw hn
      right
      refine ⟨w,ps,joinCheck_of_decode hmax hW hh hdb hlow ?_ habove ?_ hn⟩
      · simpa only [hulen] using hps
      · exact hdecode

/-- Soundness and completeness of the finite cut-or-join mathematical
visitor followed by the executable arithmetic record checker. -/
theorem accepted_iff {r N T h W db n : ℕ} {full : List Block}
    (hN : 0<N) (hmax : N≤2^20) (hW : 1≤W) (hh : 1≤h)
    (hhr : h<r) (hdb : db≤64) (hwindow : N+W≤T+(r-1-h)) :
    Accepted r N T h W db n full ↔
      n<2^N ∧ 0<n ∧ n%2=1 ∧ full.length=r ∧ T≤rises full ∧
        ∃ y,ActualRuns full n y := by
  constructor
  · intro h
    exact (rowHitCheck_iff _ _ _ _ _).mp h.2
  · intro h
    have hhits:=(rowHitCheck_iff _ _ _ _ _).mpr h
    exact ⟨candidate_of_hit hN hmax hW hh hhr hdb hwindow hhits,hhits⟩

/-- The real smallest published row and split, with every source and
every returned full record quantified. No row validity is asserted. -/
theorem smallest_row_accepted_iff (n : ℕ) (full : List Block) :
    Accepted 5 82 98 2 18 20 n full ↔
      n<2^82 ∧ 0<n ∧ n%2=1 ∧ full.length=5 ∧ 98≤rises full ∧
        ∃ y,ActualRuns full n y := by
  exact accepted_iff (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- All five exact published configurations satisfy the same proved
visitor correspondence, at their actual logged directory widths. -/
theorem frozen_row_accepted_iff {p : RunMITMKey.FrozenRows.Params}
    (hp : p∈RunMITMKey.FrozenRows.frozenParams) (n : ℕ) (full : List Block) :
    Accepted p.r p.N p.T p.h p.W p.db n full ↔
      n<2^p.N ∧ 0<n ∧ n%2=1 ∧ full.length=p.r ∧ p.T≤rises full ∧
        ∃ y,ActualRuns full n y := by
  have hg := RunMITMKey.FrozenRows.frozen_guards hp
  unfold RunMITMKey.FrozenRows.guards at hg
  exact accepted_iff (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- The original actual-run array API supplies accepted records for
every frozen row. In cycle applications the existing chronological API
already supplies phase-wrapped runs; no new cycle closure guard appears. -/
theorem frozen_actual_profile_accepted {p : RunMITMKey.FrozenRows.Params}
    (hp : p∈RunMITMKey.FrozenRows.frozenParams) (a e x : ℕ→ℕ)
    (hr : ∀ i<p.r,ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)))
    (hheight : x 0+1≤2^p.N)
    (hscore : p.T≤((List.range p.r).map a).sum) :
    Accepted p.r p.N p.T p.h p.W p.db (x 0)
      ((List.range p.r).map fun i => (a i,e i)) := by
  have hg := RunMITMKey.FrozenRows.frozen_guards hp
  unfold RunMITMKey.FrozenRows.guards at hg
  have hr0 := hr 0 (by omega)
  have hhit := rowHitCheck_of_actual_profile a e x p.r p.N p.T hr
    (run_source_pos hr0) (Nat.odd_iff.mp (run_source_odd hr0)) (by omega) hscore
  exact (frozen_row_accepted_iff hp _ _).mpr
    ((rowHitCheck_iff _ _ _ _ _).mp hhit)

theorem smallest_row_sample_accepted :
    Accepted 5 82 98 2 18 20 sampleStart sampleParameters := by
  exact (smallest_row_accepted_iff _ _).mpr
    ((rowHitCheck_iff _ _ _ _ _).mp sample_hit)

theorem smallest_row_sample_threshold_mutation :
    ¬Accepted 5 82 99 2 18 20 sampleStart sampleParameters := by
  intro h
  have ht:=h.2
  rw [sample_threshold_mutation] at ht
  contradiction

#print axioms boundedWords_complete
#print axioms lowWords_complete
#print axioms joinCheck_of_decode
#print axioms candidate_of_hit
#print axioms accepted_iff
#print axioms smallest_row_accepted_iff
#print axioms frozen_row_accepted_iff
#print axioms frozen_actual_profile_accepted
#print axioms smallest_row_sample_accepted
end CollatzConjecture.RunJoinCompleteness

/- END RunJoinCompleteness.lean -/
