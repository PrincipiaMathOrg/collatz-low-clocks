import Collatz.Community.Ledger.WalletPortAtlasTable
import Collatz.Community.Ledger.WalletNestedAtlasTable
import Collatz.Community.Ledger.WalletNestedFresh
namespace CollatzConjecture.WalletPortAtlasFresh
open WalletTernaryPorts (Cell)
open WalletPumpedFresh (row modulus addr Visible distinct injective binary dyad)
open WalletCriticalSampleCheck (axis)
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def separate (a b : Cell) : Bool :=
  decide (a.r % a.m.gcd b.m ≠ b.r % a.m.gcd b.m)
def clean (nested b:Bool) (e:Cell):Bool:=
  (WalletTernaryTables.book b).all (separate e) &&
  (if nested then true else (WalletNestedAtlasTable.table (row b)).all (separate e)) &&
  decide (729∣e.m ∧ e.r%729 ≠ WalletNestedFresh.addr b ∧ modulus b∣e.m ∧ e.r%modulus b≠addr b)
def items (nested b:Bool) : List Cell :=
  (if nested then WalletNestedAtlasTable.table (row b) else WalletPortAtlasTable.table (row b)).filter (clean nested b)

theorem apart {e f:Cell} {R t:ℕ} (ok:separate e f=true) (eq:R=e.r+e.m*t) : R%f.m≠f.r := by
  intro hit
  have base : R % (e.m.gcd f.m) = e.r % (e.m.gcd f.m) := by
    rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left e.m f.m),eq,Nat.add_mul_mod_self_left,
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left e.m f.m)]
  apply of_decide_eq_true ok
  rw [←base,←hit,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right e.m f.m)]
theorem omitted {nested b e t R} (mem:e∈items nested b) (eq:R=e.r+e.m*t) (bi:R%256=0) :
    ¬Visible (axis (row b) R) ∧ ¬WalletPumpedPhysical.location (row b) R ∧
    (∀m,¬WalletNestedSeed.Ball (row b) m R) ∧
    (nested=false → ∀ f∈WalletNestedAtlasTable.table (row b), R%f.m≠f.r) := by
  have h := (List.mem_filter.mp mem).2
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨book,prior⟩,div1,ne1,div2,ne2⟩ := h
  have mod_eq {d} (dv:d∣e.m) : R%d=e.r%d := by
    rw [← Nat.mod_mod_of_dvd _ dv,eq,Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ dv]
  refine ⟨?_,?_,?_,?_⟩
  · rintro (⟨s,u,eq',f,hit,yes⟩|⟨u,eq'⟩|⟨z,f,hit,u,eq'⟩)
    · have tag:=distinct eq'
      have same:b=s:=by cases b <;> cases s <;> first | rfl | contradiction
      subst s
      obtain rfl:=injective _ eq'
      exact apart (List.all_eq_true.mp book f hit) eq yes
    · have same:=distinct eq'
      cases b <;> contradiction
    · have same:=distinct eq'; subst z
      have hit':f∈dyad b:=by cases b <;> exact hit
      exact binary bi hit' u (injective _ eq')
  · intro hit
    have ph:R%modulus b=addr b:=by cases b <;> exact hit
    exact ne2 ((mod_eq div2).symm.trans ph)
  · intro m hit
    exact ne1 ((mod_eq div1).symm.trans (WalletNestedFresh.phase hit))
  · rintro rfl f hit
    exact apart (List.all_eq_true.mp prior f hit) eq

theorem verified {nested b e} (mem:e∈items nested b) : WalletNestedAtlasCore.check (row b) e=true := by
  have h := (List.mem_filter.mp mem).1
  cases nested with
  | true => exact List.all_eq_true.mp (WalletNestedAtlasTable.all _) e h
  | false => exact List.all_eq_true.mp (WalletPortAtlasTable.all _) e h

theorem in_prefix {nested b e} (mem:e∈items nested b) (a h:ℕ) :
    ∃u v:ℕ, ∀t:ℕ, let R:=256*(a+2^h*(u+e.m*t))
      R=e.r+e.m*(v+2^(8+h)*t) ∧ ¬Visible (axis (row b) R) ∧
      ¬WalletPumpedPhysical.location (row b) R ∧ (∀m,¬WalletNestedSeed.Ball (row b) m R) ∧
      (nested=false → ∀f∈WalletNestedAtlasTable.table (row b),R%f.m≠f.r) := by
  obtain ⟨_,par,_,_,_⟩ := WalletNestedAtlasCore.verified (verified mem) 0
  have odd : Odd e.m := Nat.odd_iff.mpr par
  obtain ⟨u,v,eq⟩:=WalletPumpedWords.progressions (2^(8+h)) e.m (256*a) e.r (by positivity)
    odd.pos (odd.coprime_two_right.symm.pow_left _)
  refine ⟨u,v,fun t => ?_⟩
  dsimp only
  have same : 256*(a+2^h*(u+e.m*t))=e.r+e.m*(v+2^(8+h)*t) := by
    rw [←eq];rw [pow_add];ring
  exact ⟨same,omitted mem same (Nat.mul_mod_right _ _)⟩

theorem sizes : ((items true false).length,(items true true).length,
    (items false false).length,(items false true).length)=(16,18,65,82) := by decide +kernel

#print axioms omitted
#print axioms in_prefix
#print axioms sizes
end CollatzConjecture.WalletPortAtlasFresh
