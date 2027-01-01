import Collatz.Community.Ledger.HeightOneE4TensorSelector
import Collatz.Community.Ledger.OneFamilySparseCofinal243Data

namespace CollatzConjecture.OneFamilySparseCofinal243Client
open OneFamilySparseCofinal243Ports OneFamilySparseCofinal243
open HeightOneE4TensorSelector
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

def readCell (v : ℕ) (x : Chart) : Cell := ⟨10+144*v+x.shift,2+x.depth⟩
def Allowed (v : ℕ) (x : Chart) : Prop := v%3^x.depth=x.residue

private theorem physical_iff {x : Chart} (ok : valid x=true) (v : ℕ) :
    Active (readCell v x) ↔ Allowed v x := by
  obtain ⟨_,lt,mod⟩ := facts ok
  have h := raw_address 10 16 2 v x.residue x.depth x.shift (by decide)
      (show 3^(2+x.depth)∣10+3^2*16*x.residue+x.shift from mod)
  change (3^(2+x.depth)∣10+144*v+x.shift) ↔ v%3^x.depth=x.residue
  change (3^(2+x.depth)∣10+3^2*16*v+x.shift) ↔ _
  rw [h];change (v%3^x.depth=x.residue%3^x.depth) ↔ _
  rw [Nat.mod_eq_of_lt lt]

private theorem lower_prefix {v : ℕ} {x : Chart} (ok : valid x=true) (inCell : Allowed v x) :
    v%243=x.residue%243 := by
  obtain ⟨deep,limited,_⟩ := facts ok
  have H : v ≡ x.residue [MOD 3^x.depth] := by
    change v%3^x.depth=x.residue%3^x.depth
    rw [Nat.mod_eq_of_lt limited];exact inCell
  exact H.of_dvd (show 3^5∣3^x.depth from pow_dvd_pow 3 deep)

private theorem unequal {xs : List Chart} (v : ℕ)
    (ok : ∀ x∈xs,valid x=true)
    (ids : (xs.map (fun x=>x.residue%243)).Nodup) :
    Disjoint (xs.map (readCell v)) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨distinct,rest⟩ := List.nodup_cons.mp ids
    apply List.pairwise_cons.mpr
    constructor
    · intro y hy both
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hy
      have ox := ok x (by simp)
      have oa := ok a (List.mem_cons_of_mem _ mem)
      have xv := lower_prefix ox ((physical_iff ox v).mp both.1)
      have av := lower_prefix oa ((physical_iff oa v).mp both.2)
      apply distinct
      exact List.mem_map.mpr ⟨a,mem,av.symm.trans xv⟩
    · exact ih (fun a h=>ok a (List.mem_cons_of_mem _ h)) rest

private theorem positive (v : ℕ) (y : Cell) (mem : y∈portfolio.map (readCell v)) :
    0<y.degree := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  dsimp [readCell];omega

private theorem licenses (x : Chart) (h : x∈portfolio) : valid x=true :=
  List.all_eq_true.mp all_valid x h

private theorem separate (v : ℕ) : Disjoint (portfolio.map (readCell v)) :=
  unequal v licenses (by rw [all_prefixes];exact List.nodup_range)

/-- The constant selection at the 243 original buyer degrees funds Q at the same Sparse rank. -/
theorem selected_original (v : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (10+144*v))
    (selection : Observed (state (portfolio.map (readCell v)))) : Q P (10+144*v) := by
  apply financed _ (positive v) (separate v) _ selection
  intro y mem sel
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  have ok := licenses x h
  have a := (physical_iff ok v).mp sel
  have ident : v=x.residue+3^x.depth*(v/3^x.depth) := by
    change v%3^x.depth=x.residue at a
    simpa [a] using (Nat.mod_add_div v (3^x.depth)).symm
  have paid := OneFamilySparseCofinal243Ports.original ok (v/3^x.depth) inv
  have cb : TriplingAgreementBelowWith V P (10+144*(x.residue+3^x.depth*(v/3^x.depth))) := by
    simpa only [←ident] using below
  simpa only [←ident] using paid cb

theorem selected_iff (v : ℕ) :
    Observed (state (portfolio.map (readCell v))) ↔ ∃ x∈portfolio, Allowed v x := by
  rw [observed_iff _ (positive v) (separate v)]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,mem,(physical_iff (licenses x mem) v).mp h⟩
  · rintro ⟨x,h,a⟩
    exact ⟨readCell v x,List.mem_map.mpr ⟨x,h,rfl⟩,(physical_iff (licenses x h) v).mpr a⟩

#print axioms selected_iff
#print axioms selected_original
end CollatzConjecture.OneFamilySparseCofinal243Client
