import Collatz.Community.Ledger.FiniteDescentCertificates
import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.ProtectedShortcutClocks
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Order

set_option Elab.async false

/-!
# Generic engine for the completed long-odd finite branch

This source preserves the generic components of the fully locally replayed
NativeLongOddBranch.lean (SHA-256 1673ac38b8574a0119e91be81a34c507f74502d06cac0518bc800969baad22c8).
All original component proofs, credit, and isolated namespaces are retained.
The 749 population shards, complete coverage assembly, actual-window wrapper,
and final branch alias are deliberately separate downstream dependencies.
This engine alone asserts no population coverage or convergence theorem.
-/

/-! Component 1/760: Jump8Data
Original source SHA-256: 39c6f2a5307a00ac8c6396f78cab76a348417a5feb3e512a910e891c897fdf3c. Proof bodies unchanged exceptnamespace isolation. -/

/-!
A certified binary lookup for eight shortcut steps. The table is untrusted
producer data; table_correct is proved by the Lean kernel on all 256 residues.
No start or trajectory population is enumerated by that certificate.
Canonical shortcut/affine translation authors retain credit.
-/
namespace CollatzConjecture.NativeLongBranch.VerifiedJump8
open Function
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

def step (n : ℕ) : ℕ :=
  if Even n then n/2 else (3*n+1)/2

def slope : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,n => (if Even n then 1 else 3)*slope k (step n)

inductive Tree where
  | leaf : ℕ → ℕ → Tree
  | node : Tree → Tree → Tree

def lookup : Tree → ℕ → ℕ × ℕ
  | .leaf e m,_ => (e,m)
  | .node l r,k => if k%2=0 then lookup l (k/2) else lookup r (k/2)

/-- Fused evaluation avoids evaluating the same lookup twice for the two
projections. The table still branches on only eight low residue bits. -/
def evalTree : Tree → ℕ → ℕ → ℕ
  | .leaf e m,_,q => e+m*q
  | .node l r,k,q => if k%2=0 then evalTree l (k/2) q else evalTree r (k/2) q

def table : Tree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0 1) (.leaf 2 3)) (.node (.leaf 1 3) (.leaf 8 9))) (.node (.node (.leaf 2 9) (.leaf 2 3)) (.node (.leaf 4 9) (.leaf 26 27)))) (.node (.node (.node (.leaf 1 9) (.leaf 17 27)) (.node (.leaf 1 3) (.leaf 8 9))) (.node (.node (.leaf 2 9) (.leaf 20 27)) (.node (.leaf 13 27) (.leaf 80 81))))) (.node (.node (.node (.node (.leaf 2 27) (.leaf 5 9)) (.node (.leaf 26 81) (.leaf 22 27))) (.node (.node (.leaf 2 9) (.leaf 2 3)) (.node (.leaf 4 9) (.leaf 26 27)))) (.node (.node (.node (.leaf 1 9) (.leaf 17 27)) (.node (.leaf 10 27) (.leaf 71 81))) (.node (.node (.leaf 20 81) (.leaf 20 27)) (.node (.leaf 40 81) (.leaf 242 243)))))) (.node (.node (.node (.node (.node (.leaf 1 27) (.leaf 44 81)) (.node (.leaf 8 27) (.leaf 7 9))) (.node (.node (.leaf 13 81) (.leaf 161 243)) (.node (.leaf 11 27) (.leaf 74 81)))) (.node (.node (.node (.leaf 1 9) (.leaf 17 27)) (.node (.leaf 1 3) (.leaf 8 9))) (.node (.node (.leaf 2 9) (.leaf 20 27)) (.node (.leaf 13 27) (.leaf 80 81))))) (.node (.node (.node (.node (.leaf 2 27) (.leaf 5 9)) (.node (.leaf 26 81) (.leaf 22 27))) (.node (.node (.leaf 5 27) (.leaf 56 81)) (.node (.leaf 107 243) (.leaf 76 81)))) (.node (.node (.node (.leaf 10 81) (.leaf 152 243)) (.node (.leaf 10 27) (.leaf 71 81))) (.node (.node (.leaf 20 81) (.leaf 182 243)) (.node (.leaf 121 243) (.leaf 728 729))))))) (.node (.node (.node (.node (.node (.node (.leaf 2 81) (.leaf 14 27)) (.node (.leaf 22 81) (.leaf 188 243))) (.node (.node (.leaf 4 27) (.leaf 53 81)) (.node (.leaf 11 27) (.leaf 8 9)))) (.node (.node (.node (.leaf 20 243) (.leaf 47 81)) (.node (.leaf 242 729) (.leaf 202 243))) (.node (.node (.leaf 17 81) (.leaf 19 27)) (.node (.leaf 37 81) (.leaf 233 243))))) (.node (.node (.node (.node (.leaf 2 27) (.leaf 5 9)) (.node (.leaf 26 81) (.leaf 22 27))) (.node (.node (.leaf 2 9) (.leaf 2 3)) (.node (.leaf 4 9) (.leaf 26 27)))) (.node (.node (.node (.leaf 1 9) (.leaf 17 27)) (.node (.leaf 10 27) (.leaf 71 81))) (.node (.node (.leaf 20 81) (.leaf 20 27)) (.node (.leaf 40 81) (.leaf 242 243)))))) (.node (.node (.node (.node (.node (.leaf 1 27) (.leaf 44 81)) (.node (.leaf 8 27) (.leaf 7 9))) (.node (.node (.leaf 13 81) (.leaf 161 243)) (.node (.leaf 11 27) (.leaf 74 81)))) (.node (.node (.node (.leaf 8 81) (.leaf 16 27)) (.node (.leaf 28 81) (.leaf 206 243))) (.node (.node (.leaf 161 729) (.leaf 175 243)) (.node (.leaf 38 81) (.leaf 236 243))))) (.node (.node (.node (.node (.leaf 5 81) (.leaf 137 243)) (.node (.leaf 76 243) (.leaf 593 729))) (.node (.node (.leaf 5 27) (.leaf 56 81)) (.node (.leaf 107 243) (.leaf 76 81)))) (.node (.node (.node (.leaf 10 81) (.leaf 152 243)) (.node (.leaf 91 243) (.leaf 638 729))) (.node (.node (.leaf 182 729) (.leaf 182 243)) (.node (.leaf 364 729) (.leaf 2186 2187)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1 81) (.leaf 125 243)) (.node (.leaf 7 27) (.leaf 62 81))) (.node (.node (.leaf 11 81) (.leaf 155 243)) (.node (.leaf 94 243) (.leaf 647 729)))) (.node (.node (.node (.leaf 2 27) (.leaf 47 81)) (.node (.leaf 80 243) (.leaf 67 81))) (.node (.node (.leaf 17 81) (.leaf 19 27)) (.node (.leaf 4 9) (.leaf 26 27))))) (.node (.node (.node (.node (.leaf 10 243) (.leaf 395 729)) (.node (.leaf 71 243) (.leaf 64 81))) (.node (.node (.leaf 121 729) (.leaf 1457 2187)) (.node (.leaf 101 243) (.leaf 668 729)))) (.node (.node (.node (.leaf 26 243) (.leaf 49 81)) (.node (.leaf 29 81) (.leaf 23 27))) (.node (.node (.leaf 56 243) (.leaf 59 81)) (.node (.leaf 350 729) (.leaf 238 243)))))) (.node (.node (.node (.node (.node (.leaf 1 27) (.leaf 44 81)) (.node (.leaf 8 27) (.leaf 7 9))) (.node (.node (.leaf 13 81) (.leaf 161 243)) (.node (.leaf 11 27) (.leaf 74 81)))) (.node (.node (.node (.leaf 1 9) (.leaf 17 27)) (.node (.leaf 1 3) (.leaf 8 9))) (.node (.node (.leaf 2 9) (.leaf 20 27)) (.node (.leaf 13 27) (.leaf 80 81))))) (.node (.node (.node (.node (.leaf 2 27) (.leaf 5 9)) (.node (.leaf 26 81) (.leaf 22 27))) (.node (.node (.leaf 5 27) (.leaf 56 81)) (.node (.leaf 107 243) (.leaf 76 81)))) (.node (.node (.node (.leaf 10 81) (.leaf 152 243)) (.node (.leaf 10 27) (.leaf 71 81))) (.node (.node (.leaf 20 81) (.leaf 182 243)) (.node (.leaf 121 243) (.leaf 728 729))))))) (.node (.node (.node (.node (.node (.node (.leaf 2 81) (.leaf 14 27)) (.node (.leaf 22 81) (.leaf 188 243))) (.node (.node (.leaf 4 27) (.leaf 53 81)) (.node (.leaf 11 27) (.leaf 8 9)))) (.node (.node (.node (.leaf 20 243) (.leaf 47 81)) (.node (.leaf 242 729) (.leaf 202 243))) (.node (.node (.leaf 17 81) (.leaf 19 27)) (.node (.leaf 37 81) (.leaf 233 243))))) (.node (.node (.node (.node (.leaf 4 81) (.leaf 134 243)) (.node (.leaf 8 27) (.leaf 65 81))) (.node (.node (.leaf 14 81) (.leaf 164 243)) (.node (.leaf 103 243) (.leaf 674 729)))) (.node (.node (.node (.leaf 242 2187) (.leaf 445 729)) (.node (.leaf 263 729) (.leaf 209 243))) (.node (.node (.leaf 19 81) (.leaf 179 243)) (.node (.leaf 118 243) (.leaf 719 729)))))) (.node (.node (.node (.node (.node (.leaf 8 243) (.leaf 43 81)) (.node (.leaf 206 729) (.leaf 190 243))) (.node (.node (.leaf 38 243) (.leaf 479 729)) (.node (.leaf 890 2187) (.leaf 661 729)))) (.node (.node (.node (.leaf 8 81) (.leaf 16 27)) (.node (.leaf 28 81) (.leaf 206 243))) (.node (.node (.leaf 161 729) (.leaf 175 243)) (.node (.leaf 38 81) (.leaf 236 243))))) (.node (.node (.node (.node (.leaf 5 81) (.leaf 137 243)) (.node (.leaf 76 243) (.leaf 593 729))) (.node (.node (.leaf 137 729) (.leaf 167 243)) (.node (.leaf 319 729) (.leaf 2051 2187)))) (.node (.node (.node (.leaf 91 729) (.leaf 1367 2187)) (.node (.leaf 91 243) (.leaf 638 729))) (.node (.node (.leaf 182 729) (.leaf 1640 2187)) (.node (.leaf 1093 2187) (.leaf 6560 6561)))))))))

def treeDepth : Tree → ℕ
  | .leaf _ _ => 0
  | .node l r => 1+max (treeDepth l) (treeDepth r)

theorem table_depth : treeDepth table=8 := by decide +kernel

theorem table_correct : ∀ r : Fin 256,
    lookup table r.val=((step^[8]) r.val,slope 8 r.val) := by decide +kernel

theorem evalTree_eq_lookup (t : Tree) (r q : ℕ) :
    evalTree t r q=(lookup t r).1+(lookup t r).2*q := by
  induction t generalizing r with
  | leaf e m => rfl
  | node l h ihl ihr =>
    by_cases he : r%2=0
    · simpa only [evalTree,lookup,ite_eq_left he] using ihl (r/2)
    · simpa only [evalTree,lookup,ite_eq_right he] using ihr (r/2)

def jump (n : ℕ) : ℕ := evalTree table (n%256) (n/256)

theorem jump_eq_lookup (n : ℕ) :
    jump n=(lookup table (n%256)).1+(lookup table (n%256)).2*(n/256) :=
  evalTree_eq_lookup table (n%256) (n/256)

def dropsByJumps : ℕ → ℕ → ℕ → Bool
  | 0,start,n => decide (0<n ∧ n<start)
  | H+1,start,n => decide (0<n ∧ n<start) || dropsByJumps H start (jump n)

/-- Any checker success is a positive strict drop at an eight-step endpoint.
The checker need not detect a drop that occurs only inside a block. -/
theorem dropsByJumps_sound_of_step {f : ℕ → ℕ}
    (hsound : ∀ n,jump n=(f^[8]) n) {H start n : ℕ}
    (h : dropsByJumps H start n=true) :
    ∃ k : ℕ,0<(f^[k]) n ∧ (f^[k]) n<start := by
  induction H generalizing n with
  | zero =>
    exact ⟨0,by simpa only [dropsByJumps,decide_eq_true_eq,iterate_zero_apply] using h⟩
  | succ H ih =>
    simp only [dropsByJumps,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with hd | hrec
    · exact ⟨0,by simpa only [iterate_zero_apply] using hd⟩
    · obtain ⟨k,hk⟩:=ih hrec
      refine ⟨k+8,?_⟩
      rw [iterate_add_apply,←hsound]
      exact hk

end CollatzConjecture.NativeLongBranch.VerifiedJump8


/-! Component 2/760: LongCofactorFullData
Original source SHA-256: 09530445446bd48c9320dc235f74d920be7b9cadf8f9ecbd98bc135a3912d1a9. Proof bodies unchanged exceptnamespace isolation. -/

/-!
Complete CRT progression data for the normalized finite long-odd branch.
The checked jump interpreter has separate actual-map soundness. These
definitions alone assert no descent or coverage theorem.
-/
namespace CollatzConjecture.NativeLongBranch.LongCofactorFull
set_option autoImplicit false

def residue (i : Fin 18) : ℕ :=
  ([1375,1781,1255,1721,2683,977,2311,2249,31,1109,919,1553,2599,2393,103,1145,2395,833]:List ℕ)[i.val]!

def cofactorCount (i : Fin 18) : ℕ :=
  ([184112,92056,46028,23014,11507,5754,2876,1438,720,360,180,90,45,22,12,6,2,2]:List ℕ)[i.val]!

def cofactor (i : Fin 18) (k : ℕ) : ℕ := residue i+2916*k
def source (i : Fin 18) (k : ℕ) : ℕ := 2^(42+i.val)*cofactor i k-1
def peak (i : Fin 18) (k : ℕ) : ℕ := 3^(42+i.val)*cofactor i k-1

def fullCheck (H : ℕ) (i : Fin 18) (lo count : ℕ) : Bool :=
  (List.range count).all fun j =>
    VerifiedJump8.dropsByJumps H (source i (lo+j)) (peak i (lo+j))

end CollatzConjecture.NativeLongBranch.LongCofactorFull


/-! Component 3/760: LongCofactorFullCRT
Original source SHA-256: 9a01e163f4accd697d849e64ed41d02c8d4f5f1ead4a70351242d53f0fd930c7. Proof bodies unchanged exceptnamespace isolation. -/

/-!
The exact cofactor progression for the normalized C5 branch a=42..59.
Only eighteen CRT/height constants are checked finitely here. Cancellation
and the coprime 729/4 CRT prove universal coverage of all normalized
cofactors, including the inclusive cofactor-height boundary. This adapts
C5's published parameter_eq argument without importing any proof stub.
Original normalization, CRT and finite-certificate authors keep credit.
-/
namespace CollatzConjecture.NativeLongBranch.LongCofactorFull
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The residue and exact number of representatives in the height range
are checked symbolically at each of the eighteen first-run exponents. -/
theorem progression_scalar_certificates : ∀ i : Fin 18,
    residue i<2916 ∧ 0<cofactorCount i ∧
    Nat.ModEq 729 (2^(42+i.val)*residue i) 7 ∧
    Nat.ModEq 4 (3^(42+i.val-1)*residue i) 1 ∧
    residue i+2916*(cofactorCount i-1)≤2^(71-(42+i.val)) ∧
    2^(71-(42+i.val))<residue i+2916*cofactorCount i := by decide +kernel

/-- This equivalence proves that the tabulated counts neither omit an
endpoint nor enumerate a cofactor beyond the normalized height range. -/
theorem cofactor_height_iff_index (i : Fin 18) (k : ℕ) :
    residue i+2916*k≤2^(71-(42+i.val)) ↔ k<cofactorCount i := by
  obtain ⟨_,hc,_,_,hlast,hnext⟩ := progression_scalar_certificates i
  omega

theorem cofactor_progression_index (i : Fin 18) {u : ℕ}
    (hu : u≤2^(71-(42+i.val)))
    (h4 : 3^(42+i.val-1)*u%4=1)
    (h729 : 2^(42+i.val)*u%729=7) :
    ∃ k<cofactorCount i, u=residue i+2916*k := by
  obtain ⟨hr,_,hc729,hc4,_,_⟩ := progression_scalar_certificates i
  have hu729 : Nat.ModEq 729 (2^(42+i.val)*u) 7 := h729
  have hu4 : Nat.ModEq 4 (3^(42+i.val-1)*u) 1 := h4
  have hleft : Nat.ModEq 729 u (residue i) :=
    Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 729 2).pow_right (42+i.val))
      (hu729.trans hc729.symm)
  have hright : Nat.ModEq 4 u (residue i) :=
    Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 4 3).pow_right (42+i.val-1))
      (hu4.trans hc4.symm)
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 729 4)).mp ⟨hleft,hright⟩
  have hmod : u%2916=residue i := by
    simpa only [Nat.ModEq,show 729*4=2916 by decide,Nat.mod_eq_of_lt hr] using hboth
  have hdecomp : u=residue i+2916*(u/2916) := by
    have h := Nat.mod_add_div u 2916
    rw [hmod] at h
    exact h.symm
  refine ⟨u/2916,?_,hdecomp⟩
  exact (cofactor_height_iff_index i (u/2916)).mp (by rwa [←hdecomp])

/-- Every normalized cofactor in the complete exponent interval occurs
at a certified index of exactly one of the eighteen progression rows.
No lower bound on u is assumed or needed; the CRT residues are positive. -/
theorem full_progression_complete {a u : ℕ}
    (ha42 : 42≤a) (ha59 : a≤59) (hu : u≤2^(71-a))
    (h4 : 3^(a-1)*u%4=1) (h729 : 2^a*u%729=7) :
    ∃ i : Fin 18, a=42+i.val ∧
      ∃ k<cofactorCount i, u=residue i+2916*k := by
  let i : Fin 18 := ⟨a-42,by omega⟩
  have hai : 42+i.val=a := by dsimp [i];omega
  refine ⟨i,hai.symm,?_⟩
  exact cofactor_progression_index i (by simpa only [hai] using hu)
    (by simpa only [hai] using h4) (by simpa only [hai] using h729)

end CollatzConjecture.NativeLongBranch.LongCofactorFull


/-! Component 4/760: Jump8Sound
Original source SHA-256: 0fa27a5c2a0f25d697ceeff62e86ce766b4dc3481aac1e1e506d58c39e961231. Proof bodies unchanged exceptnamespace isolation. -/

/-!
Actual-map bridge for the certified eight-step binary lookup. The
canonical shortcut affine-translation theorem and its authors retain
credit. Only the table/Boolean interpreter is new; no trajectory,
convergence, or first-drop-capture premise is assumed.
-/
namespace CollatzConjecture.NativeLongBranch.VerifiedJump8
open Function

theorem step_eq_shortcut (n : ℕ) : step n=shortcutStep n := rfl

/-- The checked table computes exactly eight actual shortcut steps. -/
theorem jump_sound (n : ℕ) : jump n=shortcutStep^[8] n := by
  have hr : n%256<256 := Nat.mod_lt n (by decide)
  have he := table_correct ⟨n%256,hr⟩
  calc
    jump n=(lookup table (n%256)).1+(lookup table (n%256)).2*(n/256) :=
      jump_eq_lookup n
    _ = (step^[8]) (n%256)+slope 8 (n%256)*(n/256) := by rw [he]
    _ = shortcutStep^[8] (n%256)+shortcutSlope 8 (n%256)*(n/256) := by rfl
    _ = shortcutStep^[8] (n%256+2^8*(n/256)) :=
      (shortcutIterate_add_pow 8 (n%256) (n/256)).symm
    _ = shortcutStep^[8] n := by
      rw [show (2:ℕ)^8=256 by decide,Nat.mod_add_div]

/-- Every successful Boolean check supplies a positive actual endpoint
strictly below the requested start. No completeness is claimed. -/
theorem dropsByJumps_sound {H start n : ℕ}
    (h : dropsByJumps H start n=true) :
    ∃ k : ℕ,0<shortcutStep^[k] n ∧ shortcutStep^[k] n<start :=
  dropsByJumps_sound_of_step (f:=shortcutStep) jump_sound h

end CollatzConjecture.NativeLongBranch.VerifiedJump8


/-! Component 5/760: LongCofactorFullSemantics
Original source SHA-256: 2633ea12b1724058b082c84ee50a505a17f907cb9d98397cf3c26c21b87999c6. Proof bodies unchanged exceptnamespace isolation. -/

/-!
Actual shortcut/ordinary-map semantics and exact CRT coverage for the
complete finite long-cofactor certificate. No convergence theorem or
trajectory oracle is assumed. The jump table itself is kernel-checked.
-/
namespace CollatzConjecture.NativeLongBranch.LongCofactorFull
open Function
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem fullCheck_spec (H : ℕ) (i : Fin 18) (lo count : ℕ) :
    fullCheck H i lo count=true ↔ ∀ j<count,
      VerifiedJump8.dropsByJumps H (source i (lo+j)) (peak i (lo+j))=true := by
  simp only [fullCheck,List.all_eq_true,List.mem_range]

theorem fullCheck_concat {H : ℕ} {i : Fin 18} {lo a b : ℕ}
    (ha : fullCheck H i lo a=true)
    (hb : fullCheck H i (lo+a) b=true) : fullCheck H i lo (a+b)=true := by
  apply (fullCheck_spec H i lo (a+b)).mpr
  intro j hj
  by_cases hja : j<a
  · exact (fullCheck_spec H i lo a).mp ha j hja
  · have hjb : j-a<b := by omega
    have he : lo+j=lo+a+(j-a) := by omega
    simpa only [he] using (fullCheck_spec H i (lo+a) b).mp hb (j-a) hjb

theorem residue_positive : ∀ i : Fin 18, 0<residue i := by decide +kernel

theorem source_shape (i : Fin 18) (k : ℕ) :
    source i k+1=2^(42+i.val)*cofactor i k := by
  have hu : 0<cofactor i k := by
    unfold cofactor
    exact lt_of_lt_of_le (residue_positive i) (Nat.le_add_right _ _)
  have hp : 0<2^(42+i.val)*cofactor i k := by positivity
  unfold source
  exact Nat.sub_add_cancel hp

theorem initial_peak_eq {a u n : ℕ} (hshape : n+1=2^a*u) :
    shortcutStep^[a] n=3^a*u-1 := by
  have ho := allOddShortcutPrefix_of_dvd_add_one (show 2^a∣n+1 from ⟨u,hshape⟩)
  have he := shortcutIterate_add_one_of_allOdd ho
  rw [hshape] at he
  have hh : shortcutStep^[a] n+1=3^a*u := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^a)
    calc
      _ = 3^a*(2^a*u) := he
      _ = _ := by ring
  omega

theorem point_meetsSmaller {H : ℕ} {i : Fin 18} {k : ℕ}
    (hc : VerifiedJump8.dropsByJumps H (source i k) (peak i k)=true) :
    MeetsSmaller (source i k) := by
  obtain ⟨t,hpos,hlt⟩ := VerifiedJump8.dropsByJumps_sound hc
  have hpeak : shortcutStep^[42+i.val] (source i k)=peak i k :=
    initial_peak_eq (source_shape i k)
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (t+(42+i.val)) (source i k)
  rw [iterate_add_apply,hpeak] at hj
  refine ⟨shortcutStep^[t] (peak i k),j,0,hpos,hlt,?_⟩
  simpa only [iterate_zero,id_eq] using hj

theorem fullCheck_meetsSmaller {H : ℕ} {i : Fin 18} {lo count : ℕ}
    (hc : fullCheck H i lo count=true) {j : ℕ} (hj : j<count) :
    MeetsSmaller (source i (lo+j)) :=
  point_meetsSmaller ((fullCheck_spec H i lo count).mp hc j hj)

/-- A complete internally proved point cover closes precisely this finite
normalized branch. The final point cover will consume every checked shard. -/
theorem normalized_meetsSmaller_of_covered
    (hcovered : ∀ i : Fin 18, ∀ k<cofactorCount i, MeetsSmaller (source i k))
    {a u n : ℕ} (ha42 : 42≤a) (ha59 : a≤59)
    (hu : u≤2^(71-a)) (hshape : n+1=2^a*u)
    (h4 : 3^(a-1)*u%4=1) (h729 : 2^a*u%729=7) : MeetsSmaller n := by
  obtain ⟨i,ha,k,hk,huk⟩ := full_progression_complete ha42 ha59 hu h4 h729
  have hn : n=source i k := by
    unfold source cofactor
    rw [ha,huk] at hshape
    omega
  rw [hn]
  exact hcovered i k hk

end CollatzConjecture.NativeLongBranch.LongCofactorFull


/-! Component 6/760: LongCofactorData
Original source SHA-256: a6370765268d2b71ecb2e235b893badc97dea85e0a5481b26536dfd5f308c530. Proof bodies unchanged exceptnamespace isolation. -/

/-!
Transparent finite strict-descent checker and exact CRT enumeration data.
ordinaryStep and dropsWithin copy the canonical bodies; their equality to
the canonical functions is proved separately in LongCofactorSemantics.
The data alone assert no orbit theorem or full branch coverage.
-/
namespace CollatzConjecture.NativeLongBranch.LongCofactorTail
set_option autoImplicit false

def residue (i : Fin 15) : ℕ :=
  ([1721,2683,977,2311,2249,31,1109,919,1553,2599,2393,103,1145,2395,833]:List ℕ)[i.val]!

def cofactorCount (i : Fin 15) : ℕ :=
  ([23014,11507,5754,2876,1438,720,360,180,90,45,22,12,6,2,2]:List ℕ)[i.val]!

def cofactor (i : Fin 15) (k : ℕ) : ℕ := residue i+2916*k
def source (i : Fin 15) (k : ℕ) : ℕ := 2^(45+i.val)*cofactor i k-1
def peak (i : Fin 15) (k : ℕ) : ℕ := 3^(45+i.val)*cofactor i k-1

def ordinaryStep (n : ℕ) : ℕ :=
  if Even n then n/2 else 3*n+1

def dropsWithin : ℕ → ℕ → ℕ → Bool
  | 0, start, n => decide (0<n ∧ n<start)
  | H+1, start, n => decide (0<n ∧ n<start) || dropsWithin H start (ordinaryStep n)

def tailCheck (H : ℕ) (i : Fin 15) (lo count : ℕ) : Bool :=
  (List.range count).all fun j => dropsWithin H (source i (lo+j)) (peak i (lo+j))

end CollatzConjecture.NativeLongBranch.LongCofactorTail


/-! Component 7/760: LongCofactorCRT
Original source SHA-256: 91467cf6b83fdeb76526db6ea99a59756b439dc314b20a105f38bfb4c2f3b553. Proof bodies unchanged exceptnamespace isolation. -/

/-!
The exact cofactor progression for the normalized C5 branch a=45..59.
Only fifteen CRT/height constants are checked finitely here. Cancellation
and the coprime 729/4 CRT prove universal coverage of all normalized
cofactors, including the inclusive cofactor-height boundary. This adapts
C5's published parameter_eq argument without importing any proof stub.
Original normalization, CRT and finite-certificate authors keep credit.
-/
namespace CollatzConjecture.NativeLongBranch.LongCofactorTail
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The residue and exact number of representatives in the height range
are checked symbolically at each of the fifteen first-run exponents. -/
theorem progression_scalar_certificates : ∀ i : Fin 15,
    residue i<2916 ∧ 0<cofactorCount i ∧
    Nat.ModEq 729 (2^(45+i.val)*residue i) 7 ∧
    Nat.ModEq 4 (3^(45+i.val-1)*residue i) 1 ∧
    residue i+2916*(cofactorCount i-1)≤2^(71-(45+i.val)) ∧
    2^(71-(45+i.val))<residue i+2916*cofactorCount i := by decide +kernel

/-- This equivalence proves that the tabulated counts neither omit an
endpoint nor enumerate a cofactor beyond the normalized height range. -/
theorem cofactor_height_iff_index (i : Fin 15) (k : ℕ) :
    residue i+2916*k≤2^(71-(45+i.val)) ↔ k<cofactorCount i := by
  obtain ⟨_,hc,_,_,hlast,hnext⟩ := progression_scalar_certificates i
  omega

theorem cofactor_progression_index (i : Fin 15) {u : ℕ}
    (hu : u≤2^(71-(45+i.val)))
    (h4 : 3^(45+i.val-1)*u%4=1)
    (h729 : 2^(45+i.val)*u%729=7) :
    ∃ k<cofactorCount i, u=residue i+2916*k := by
  obtain ⟨hr,_,hc729,hc4,_,_⟩ := progression_scalar_certificates i
  have hu729 : Nat.ModEq 729 (2^(45+i.val)*u) 7 := h729
  have hu4 : Nat.ModEq 4 (3^(45+i.val-1)*u) 1 := h4
  have hleft : Nat.ModEq 729 u (residue i) :=
    Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 729 2).pow_right (45+i.val))
      (hu729.trans hc729.symm)
  have hright : Nat.ModEq 4 u (residue i) :=
    Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 4 3).pow_right (45+i.val-1))
      (hu4.trans hc4.symm)
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 729 4)).mp ⟨hleft,hright⟩
  have hmod : u%2916=residue i := by
    simpa only [Nat.ModEq,show 729*4=2916 by decide,Nat.mod_eq_of_lt hr] using hboth
  have hdecomp : u=residue i+2916*(u/2916) := by
    have h := Nat.mod_add_div u 2916
    rw [hmod] at h
    exact h.symm
  refine ⟨u/2916,?_,hdecomp⟩
  exact (cofactor_height_iff_index i (u/2916)).mp (by rwa [←hdecomp])

/-- Every normalized cofactor in the complete exponent interval occurs
at a certified index of exactly one of the fifteen progression rows.
No lower bound on u is assumed or needed; the CRT residues are positive. -/
theorem progression_complete {a u : ℕ}
    (ha45 : 45≤a) (ha59 : a≤59) (hu : u≤2^(71-a))
    (h4 : 3^(a-1)*u%4=1) (h729 : 2^a*u%729=7) :
    ∃ i : Fin 15, a=45+i.val ∧
      ∃ k<cofactorCount i, u=residue i+2916*k := by
  let i : Fin 15 := ⟨a-45,by omega⟩
  have hai : 45+i.val=a := by dsimp [i];omega
  refine ⟨i,hai.symm,?_⟩
  exact cofactor_progression_index i (by simpa only [hai] using hu)
    (by simpa only [hai] using h4) (by simpa only [hai] using h729)

end CollatzConjecture.NativeLongBranch.LongCofactorTail


/-! Component 8/760: LongCofactorSemantics
Original source SHA-256: b405262144fe06b729e187fc65fd491ca2bc50d112c933a9b37d5e041783b19a. Proof bodies unchanged exceptnamespace isolation. -/

/-!
Actual-map semantics for the finite long-cofactor certificate. The finite
checker uses an exact transparent copy of the canonical ordinary map and
checker; the equality and every orbit transport are proved here. This is
an internally verified finite ingredient, not an external F71 assumption.
-/
namespace CollatzConjecture.NativeLongBranch.LongCofactorTail
open Function
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem ordinaryStep_eq (n : ℕ) : ordinaryStep n=collatzStep n := rfl

theorem dropsWithin_eq (H start n : ℕ) :
    dropsWithin H start n=FiniteDescentCertificates.dropsWithin H start n := by
  induction H generalizing n with
  | zero => rfl
  | succ H ih =>
    simp only [dropsWithin,FiniteDescentCertificates.dropsWithin,ordinaryStep_eq,ih]

theorem tailCheck_spec (H : ℕ) (i : Fin 15) (lo count : ℕ) :
    tailCheck H i lo count=true ↔ ∀ j<count,
      FiniteDescentCertificates.dropsWithin H (source i (lo+j)) (peak i (lo+j))=true := by
  simp only [tailCheck,List.all_eq_true,List.mem_range,dropsWithin_eq]

theorem tailCheck_pure_spec (H : ℕ) (i : Fin 15) (lo count : ℕ) :
    tailCheck H i lo count=true ↔ ∀ j<count,
      dropsWithin H (source i (lo+j)) (peak i (lo+j))=true := by
  simp only [tailCheck,List.all_eq_true,List.mem_range]

theorem tailCheck_concat {H : ℕ} {i : Fin 15} {lo a b : ℕ}
    (ha : tailCheck H i lo a=true)
    (hb : tailCheck H i (lo+a) b=true) : tailCheck H i lo (a+b)=true := by
  apply (tailCheck_pure_spec H i lo (a+b)).mpr
  intro j hj
  by_cases hja : j<a
  · exact (tailCheck_pure_spec H i lo a).mp ha j hja
  · have hjb : j-a<b := by omega
    have he : lo+j=lo+a+(j-a) := by omega
    simpa only [he] using (tailCheck_pure_spec H i (lo+a) b).mp hb (j-a) hjb

theorem residue_positive : ∀ i : Fin 15, 0<residue i := by decide +kernel

theorem source_shape (i : Fin 15) (k : ℕ) :
    source i k+1=2^(45+i.val)*cofactor i k := by
  have hu : 0<cofactor i k := by
    unfold cofactor
    exact lt_of_lt_of_le (residue_positive i) (Nat.le_add_right _ _)
  have hp : 0<2^(45+i.val)*cofactor i k := by positivity
  unfold source
  exact Nat.sub_add_cancel hp

/-- The symbolic first-run peak is an actual shortcut iterate. -/
theorem initial_peak_eq {a u n : ℕ} (hshape : n+1=2^a*u) :
    shortcutStep^[a] n=3^a*u-1 := by
  have ho := allOddShortcutPrefix_of_dvd_add_one (show 2^a∣n+1 from ⟨u,hshape⟩)
  have he := shortcutIterate_add_one_of_allOdd ho
  rw [hshape] at he
  have hh : shortcutStep^[a] n+1=3^a*u := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^a)
    calc
      _ = 3^a*(2^a*u) := he
      _ = _ := by ring
  omega

/-- An accepted point check gives an actual smaller-start merger. -/
theorem point_meetsSmaller {H : ℕ} {i : Fin 15} {k : ℕ}
    (hc : dropsWithin H (source i k) (peak i k)=true) : MeetsSmaller (source i k) := by
  have hpeak : shortcutStep^[45+i.val] (source i k)=peak i k :=
    initial_peak_eq (source_shape i k)
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (45+i.val) (source i k)
  rw [hpeak] at hj
  rw [dropsWithin_eq] at hc
  obtain ⟨t,_ht,hpos,hlt⟩ :=
    (FiniteDescentCertificates.dropsWithin_spec H (source i k) (peak i k)).mp hc
  refine ⟨collatzStep^[t] (peak i k),t+j,0,hpos,hlt,?_⟩
  simp only [iterate_add_apply,hj,iterate_zero,id_eq]

theorem tailCheck_meetsSmaller {H : ℕ} {i : Fin 15} {lo count : ℕ}
    (hc : tailCheck H i lo count=true) {j : ℕ} (hj : j<count) :
    MeetsSmaller (source i (lo+j)) := by
  apply point_meetsSmaller (H:=H)
  rw [dropsWithin_eq]
  exact (tailCheck_spec H i lo count).mp hc j hj

/-- Universal CRT coverage plus genuinely checked point descent closes
the selected finite branch. The check premise will be discharged by the
ordinary-kernel shards, never by a trajectory oracle. -/
theorem normalized_meetsSmaller_of_checked
    (hchecked : ∀ i : Fin 15, ∀ k<cofactorCount i,
      dropsWithin 700 (source i k) (peak i k)=true)
    {a u n : ℕ} (ha45 : 45≤a) (ha59 : a≤59)
    (hu : u≤2^(71-a)) (hshape : n+1=2^a*u)
    (h4 : 3^(a-1)*u%4=1) (h729 : 2^a*u%729=7) : MeetsSmaller n := by
  obtain ⟨i,ha,k,hk,huk⟩ := progression_complete ha45 ha59 hu h4 h729
  have hn : n=source i k := by
    unfold source cofactor
    rw [ha,huk] at hshape
    omega
  rw [hn]
  exact point_meetsSmaller (hchecked i k hk)

end CollatzConjecture.NativeLongBranch.LongCofactorTail


/-! Component 759/760: Collatz.Community.Ledger.LongOddResidualNormalizationCore
Original source SHA-256: d253e4051666ff6235e3aac037b2a6e9583cd987b2e689044d5f2c9b4a68cda7. Proof bodies unchanged exceptnamespace isolation. -/

/-!
The actual remaining long-odd branch, normalized before richer visitor search.
The OEE identity below reuses the original proof of author anton in canonical
AllOddExitSwitch.lean SHA27d1232b2852, with its lightweight dependencies only.
It is known mathematics (also Angeltveit2026 Lemma2.9), not a new merger rule.
The contribution here is its finite-height/CRT transfer to the current C9
residual and an exact convergence interface. No trajectory census is used.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.NativeLongBranch.LongOddResidualNormalization
open Function
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem odd_run (a u : ℕ) (hu : 0<u) :
    shortcutStep^[a] (2^a*u-1)=3^a*u-1 := by
  have hp : 0<2^a*u := by positivity
  have hn : 2^a*u-1+1=2^a*u := Nat.sub_add_cancel hp
  have hpre : AllOddShortcutPrefix a (2^a*u-1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have hh := shortcutIterate_add_one_of_allOdd hpre
  rw [hn,show 3^a*(2^a*u)=2^a*(3^a*u) by ring] at hh
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0:ℕ)<2^a) hh
  omega

/-- The original known OEE identity, retained with original author credit. -/
theorem oee_pair {j u : ℕ} (hu : 0<u) (hmod : 3^j*u%4=3) :
    shortcutStep^[3+j] (2^(j+1)*u-1)=shortcutStep^[2+j] (2^j*u-1) := by
  let w := 3^j*u
  let q := w/4
  have hw : w=4*q+3 := by change w%4=3 at hmod; dsimp only [q]; omega
  have ha : shortcutStep^[j] (2^(j+1)*u-1)=5+2^3*q := by
    rw [pow_succ,Nat.mul_assoc,odd_run j (2*u) (by positivity)]
    rw [show 3^j*(2*u)=2*w by dsimp [w]; ring]
    norm_num
    omega
  have hb : shortcutStep^[j] (2^j*u-1)=2+2^2*q := by
    rw [odd_run j u hu]
    change w-1=_
    norm_num
    omega
  rw [iterate_add_apply,iterate_add_apply,ha,hb,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[3] 5=2 by decide,show shortcutStep^[2] 2=2 by decide,
    show shortcutSlope 3 5=3 by decide,show shortcutSlope 2 2=3 by decide]

theorem oee_smaller {j u : ℕ} (hj : 0<j) (hu : 0<u) (hmod : 3^j*u%4=3) :
    MeetsSmaller (2^(j+1)*u-1) := by
  have hp : 2≤(2:ℕ)^j := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj
  have hprod : 2≤2^j*u := by
    exact hp.trans (Nat.le_mul_of_pos_right _ hu)
  have hs : 0<2^j*u-1 := by omega
  have hlt : 2^j*u-1<2^(j+1)*u-1 := by
    rw [pow_succ,show 2^j*2*u=2*(2^j*u) by ring]
    omega
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (3+j) (2^(j+1)*u-1)
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate (2+j) (2^j*u-1)
  exact ⟨2^j*u-1,i,k,hs,hlt,hi.trans ((oee_pair hu hmod).trans hk.symm)⟩

theorem allOdd_iff_divisor {a n : ℕ} : AllOddShortcutPrefix a n ↔ 2^a∣n+1 := by
  constructor
  · intro h
    have hd : 2^a ∣ 3^a*(n+1) := ⟨shortcutStep^[a] n+1,(shortcutIterate_add_one_of_allOdd h).symm⟩
    exact ((by decide : Nat.Coprime 2 3).pow a a).dvd_of_dvd_mul_left hd
  · exact allOddShortcutPrefix_of_dvd_add_one

theorem no_merger_exit {a u n : ℕ} (ha : 2≤a) (hu : Odd u) (hup : 0<u)
    (hshape : n+1=2^a*u) (hno : ¬MeetsSmaller n) : 3^(a-1)*u%4=1 := by
  have ho : Odd (3^(a-1)*u) := ((by decide : Odd (3:ℕ)).pow).mul hu
  have hodd := Nat.odd_iff.mp ho
  have hmod := Nat.mod_mod_of_dvd (3^(a-1)*u) (by decide : 2∣4)
  have hlt := Nat.mod_lt (3^(a-1)*u) (by decide : 0<4)
  by_contra hh
  have h3 : 3^(a-1)*u%4=3 := by omega
  have hn : n=2^((a-1)+1)*u-1 := by rw [show a-1+1=a by omega]; omega
  rw [hn] at hno
  exact hno (oee_smaller (by omega) hup h3)

theorem parameter_bound {a u n : ℕ} (hup : 0<u) (hshape : n+1=2^a*u)
    (hB : n<2^71) : a≤71 ∧ u≤2^(71-a) := by
  have hpow : 2^a≤n+1 := by rw [hshape]; nlinarith
  have ha : a≤71 := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega)
  refine ⟨ha,?_⟩
  have he : (2:ℕ)^71=2^a*2^(71-a) := by rw [←pow_add,Nat.add_sub_of_le ha]
  have hh : 2^a*u≤2^a*2^(71-a) := by rw [←hshape,←he]; omega
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

/-- Twelve scalar exponent cases; no starts, parameters, or trajectories
are enumerated. Congruence and height alone exclude these run lengths. -/
theorem run_length_at_most_59 {a u : ℕ} (ha : a≤71) (hu : u≤2^(71-a))
    (h4 : 3^(a-1)*u%4=1) (h729 : 2^a*u%729=7) : a≤59 := by
  by_contra hh
  have hlo : 60≤a := by omega
  interval_cases a <;> norm_num [Nat.mul_mod] at hu h4 h729 <;> omega

def LongWindow (n : ℕ) : Prop := n%729=6 ∧ AllOddShortcutPrefix 42 n

def Normalized (n : ℕ) : Prop :=
  ∃ a u : ℕ,42≤a ∧ a≤59 ∧ Odd u ∧ 0<u ∧ n+1=2^a*u ∧
    u≤2^(71-a) ∧ 3^(a-1)*u%4=1 ∧ 2^a*u%729=7

theorem no_merger_normalized {n : ℕ} (hB : n<2^71) (hw : LongWindow n)
    (hno : ¬MeetsSmaller n) : Normalized n := by
  obtain ⟨a,u,hu,hshape⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1≠0 by omega)
  have hup : 0<u := by
    by_contra hh
    have hz : u=0 := by omega
    rw [hz,mul_zero] at hshape
    omega
  have h42 : 2^42 ∣ n+1 := allOdd_iff_divisor.mp hw.2
  have ha42 : 42≤a := by
    by_contra hh
    have hd : 2^(a+1) ∣ 2^a*u := by
      rw [←hshape]
      exact (pow_dvd_pow 2 (by omega : a+1≤42)).trans h42
    rw [pow_succ] at hd
    have hd2 : 2∣u := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^a) hd
    have hod := Nat.odd_iff.mp hu
    have hev := Nat.mod_eq_zero_of_dvd hd2
    omega
  obtain ⟨ha71,hub⟩ := parameter_bound hup hshape hB
  have h4 := no_merger_exit (by omega : 2≤a) hu hup hshape hno
  have h729 : 2^a*u%729=7 := by rw [←hshape,Nat.add_mod,hw.1]
  exact ⟨a,u,ha42,run_length_at_most_59 ha71 hub h4 h729,hu,hup,hshape,hub,h4,h729⟩

theorem exact42_parameter {u n : ℕ} (hu : Odd u) (hup : 0<u)
    (hshape : n+1=2^42*u) (hB : n<2^71) (hn729 : n%729=6)
    (hno : ¬MeetsSmaller n) : u%2916=1375 ∧ u≤2^29 := by
  have h4 := no_merger_exit (a:=42) (by decide) hu hup hshape hno
  have h729 : 2^42*u%729=7 := by rw [←hshape,Nat.add_mod,hn729]
  have hc4 : (3:ℕ)^(42-1)%4=3 := by decide +kernel
  have h4u : u%4=3 := by
    clear hshape hB hn729 hno hu hup h729
    rw [Nat.mul_mod,hc4] at h4
    omega
  have h729u : u%729=646 := by
    clear hshape hB hn729 hno hu hup h4 hc4 h4u
    have hl := Nat.mod_lt u (by decide : 0<729)
    norm_num [Nat.mul_mod] at h729
    omega
  have hub := (parameter_bound hup hshape hB).2
  clear hshape hB hn729 hno hu hup h4 h729 hc4
  have hlt := Nat.mod_lt u (by decide : 0<2916)
  have hm4 := Nat.mod_mod_of_dvd u (by decide : 4∣2916)
  have hm729 := Nat.mod_mod_of_dvd u (by decide : 729∣2916)
  refine ⟨by omega,?_⟩
  simpa using hub

end CollatzConjecture.NativeLongBranch.LongOddResidualNormalization



/-! Audit of all public named generic declarations. -/
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.step
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.slope
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.lookup
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.evalTree
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.table
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.treeDepth
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.table_depth
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.table_correct
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.evalTree_eq_lookup
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.jump
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.jump_eq_lookup
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.dropsByJumps
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.dropsByJumps_sound_of_step
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.residue
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.cofactorCount
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.cofactor
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.source
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.peak
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.fullCheck
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.progression_scalar_certificates
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.cofactor_height_iff_index
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.cofactor_progression_index
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.full_progression_complete
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.step_eq_shortcut
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.jump_sound
#print axioms CollatzConjecture.NativeLongBranch.VerifiedJump8.dropsByJumps_sound
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.fullCheck_spec
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.fullCheck_concat
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.residue_positive
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.source_shape
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.initial_peak_eq
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.point_meetsSmaller
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.fullCheck_meetsSmaller
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorFull.normalized_meetsSmaller_of_covered
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.residue
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.cofactorCount
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.cofactor
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.source
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.peak
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.ordinaryStep
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.dropsWithin
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.tailCheck
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.progression_scalar_certificates
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.cofactor_height_iff_index
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.cofactor_progression_index
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.progression_complete
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.ordinaryStep_eq
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.dropsWithin_eq
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.tailCheck_spec
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.tailCheck_pure_spec
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.tailCheck_concat
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.residue_positive
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.source_shape
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.initial_peak_eq
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.point_meetsSmaller
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.tailCheck_meetsSmaller
#print axioms CollatzConjecture.NativeLongBranch.LongCofactorTail.normalized_meetsSmaller_of_checked
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.oee_pair
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.oee_smaller
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.allOdd_iff_divisor
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.no_merger_exit
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.parameter_bound
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.run_length_at_most_59
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.LongWindow
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.Normalized
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.no_merger_normalized
#print axioms CollatzConjecture.NativeLongBranch.LongOddResidualNormalization.exact42_parameter
