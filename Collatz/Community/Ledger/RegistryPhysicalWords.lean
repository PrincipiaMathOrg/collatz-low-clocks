import Collatz.Community.Ledger.ParityCylinder
import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
import Collatz.Community.Ledger.FullHorizonClassShare

/-! Connect finite Boolean words to the actual shortcut parities,
prefix odd counts, and every dyadic input residue. -/
namespace CollatzConjecture.RegistryPhysicalWords
open Function ParityCylinder FullHorizonOccupancy

def bits : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,n => decide (n%2=1) :: bits k (shortcutStep n)

@[simp] theorem bits_length (k n : ℕ) : (bits k n).length=k := by
  induction k generalizing n <;> simp_all [bits]

theorem bits_get {k n : ℕ} (i : Fin k) :
    (bits k n)[i.val]'(by simp) = decide ((parityCode k n i).val=1) := by
  induction k generalizing n with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [bits,Fin.val_succ,List.getElem_cons_succ]
      rw [ih (n:=shortcutStep n) j]
      apply Bool.eq_iff_iff.mpr
      simp only [parityCode,Fin.val_succ,iterate_succ_apply]
      by_cases v : shortcutStep^[j.val] (shortcutStep n)%2=1 <;> simp [v]

theorem bits_of_code {k n v : ℕ} (e : parityCode k n=parityCode k v) :
    bits k n=bits k v := by
  apply List.ext_getElem (by simp)
  intro i hi hv
  let j : Fin k := ⟨i,by simpa using hi⟩
  rw [bits_get (n:=n) j,bits_get (n:=v) j,e]

theorem code_of_bits {k n v : ℕ} (e : bits k n=bits k v) :
    parityCode k n=parityCode k v := by
  funext i
  apply Fin.ext
  have t := congrArg (fun w : List Bool=>w[i.val]?) e
  rw [List.getElem?_eq_getElem (by simp),List.getElem?_eq_getElem (by simp),
    bits_get (n:=n) i,bits_get (n:=v) i] at t
  have hn := (parityCode k n i).isLt
  have hv := (parityCode k v i).isLt
  by_cases x : (parityCode k n i).val=1 <;> by_cases y : (parityCode k v i).val=1 <;> simp [x,y] at t <;> omega

theorem realizes (w : List Bool) : ∃ r<2^w.length, bits w.length r=w := by
  let f : Fin w.length → Fin 2 := fun i=>if w[i.val] then 1 else 0
  obtain ⟨r,hit⟩ := parityCode_residue_surjective w.length f
  change parityCode w.length r.val=f at hit
  refine ⟨r.val,r.isLt,?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hw
  let j : Fin w.length := ⟨i,hw⟩
  rw [bits_get (n:=r.val) j,hit]
  dsimp [f,j]
  have same (b : Bool) : decide (((if b then 1 else 0 : Fin 2) : ℕ)=1)=b := by cases b <;> decide
  exact same w[i]

theorem take_bits {i k n : ℕ} (le : i≤k) : (bits k n).take i=bits i n := by
  induction i generalizing n k with
  | zero => simp [bits]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [bits,List.take_succ_cons]
      rw [ih (by omega)]

theorem bits_count (k n : ℕ) : (bits k n).count true=shortcutOddCount k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases e : Even n
    · have r : n%2=0 := Nat.even_iff.mp e
      simp [bits,shortcutOddCount,e,r,ih]
    · have r : n%2=1 := by rw [Nat.even_iff] at e;omega
      simp [bits,shortcutOddCount,e,r,ih]

theorem prefix_count {k n i : ℕ} (h : i≤k) :
    ((bits k n).take i).count true=shortcutOddCount i n := by rw [take_bits h,bits_count]

/-- The exact physical word over six inputs for the row-zero source class. -/
theorem six_bits : bits 6 39=[true,true,true,false,true,true] := by decide

end CollatzConjecture.RegistryPhysicalWords
