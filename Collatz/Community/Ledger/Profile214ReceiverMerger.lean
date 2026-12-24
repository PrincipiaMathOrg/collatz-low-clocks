import Collatz.Community.Ledger.Profile214WeightedLeaves

namespace CollatzConjecture.Profile214ReceiverMerger
open Function
open Profile214WeightedLeaves (Cell Route covered routes cells)
open TriplingProfile214 (Q unpack look)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 32000
set_option maxHeartbeats 6500000

def first : Route := ⟨⟨18249,124416,4⟩,1455,1456⟩
def second : Route := ⟨⟨225609,373248,4⟩,1455,1456⟩

def Uses (r : Route) (a s : ℕ) : Bool :=
  let allow := fun g : ℕ × ℕ => decide (g=(a,s))
  let k := r.cell.a+r.cell.s
  let l := follow allow (5+72*k,72*r.cell.s) (unpack 64 (look r.left))
  let h := follow allow (101+1458*k,1458*r.cell.s) (unpack 64 (look r.right))
  let reject := follow (fun _ => false) (101+1458*k,1458*r.cell.s) (unpack 64 (look r.right))
  l.isSome && (l==h) && reject.isNone

theorem physical :
    Uses first 64928458 56623104=true ∧ Uses second 272546506 169869312=true := by
  decide +kernel

theorem members : first ∈ routes ∧ second ∈ routes :=
  ⟨List.mem_iff_getElem.mpr ⟨137,by decide +kernel,rfl⟩,
   List.mem_iff_getElem.mpr ⟨138,by decide +kernel,rfl⟩⟩

def misses (a s : ℕ) := cells.all fun r =>
  decide (a % Nat.gcd s r.s ≠ r.a % Nat.gcd s r.s)

theorem outside {a s : ℕ} (pass : misses a s=true) (v : ℕ) :
    covered (a+s*v)=false := by
  by_contra hn
  have hit : covered (a+s*v)=true := Bool.eq_true_of_not_eq_false hn
  obtain ⟨r,mem,h⟩ := List.any_eq_true.mp hit
  have eq : (a+s*v)%r.s=r.a := beq_iff_eq.mp h
  apply of_decide_eq_true (List.all_eq_true.mp pass r mem)
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left s r.s
  calc
    _ = (a+s*v)%Nat.gcd s r.s := by
      have z := congrArg (fun x => (a+x*v)%Nat.gcd s r.s) hu
      exact (z.trans (by rw [Nat.mul_assoc,Nat.add_mul_mod_self_left])).symm
    _ = ((a+s*v)%r.s)%Nat.gcd s r.s := (Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)).symm
    _ = _ := by rw [eq]

theorem full_images (v : ℕ) :
    covered (450892+393216*v)=false ∧ covered (1892684+1179648*v)=false :=
  ⟨outside (by decide +kernel) v, outside (by decide +kernel) v⟩

def Early (c : ℕ) : Prop :=
  ∃ j ≤ 39, shortcutStep^[j] c=shortcutStep^[j] (9*c-1)

private def Test (a j : ℕ) : Prop := 0<a ∧
    shortcutStep^[j] a = shortcutStep^[j] (9*a-1) ∧
    shortcutSlope j a = 9*shortcutSlope j (9*a-1)
private instance (a j : ℕ) : Decidable (Test a j) := by unfold Test; infer_instance

private theorem whole {c a j : ℕ} (small : j≤39) (ok : Test a j) (hit : c%2^j=a) :
    Early c := by
  obtain ⟨pos,head,slope⟩ := ok
  let u := c/2^j
  have eq : c=a+2^j*u := by rw [←hit]; exact (Nat.mod_add_div c _).symm
  have upper : 9*c-1=9*a-1+2^j*(9*u) := by
    rw [eq,mul_add,show 2^j*(9*u)=9*(2^j*u) by ring]
    omega
  refine ⟨j,small,?_⟩
  rw [upper,eq,shortcutIterate_add_pow,shortcutIterate_add_pow,head,slope]
  ring

theorem merge35 {c : ℕ} (phase : c%34359738368=4049517258) : Early c :=
  whole (a:=4049517258) (j:=35) (by decide) (by decide +kernel) phase

theorem merge39 {c : ℕ} (phase : c%549755813888=221738089162) : Early c :=
  whole (a:=221738089162) (j:=39) (by decide) (by decide +kernel) phase

theorem both (u : ℕ) :
    Early (64928458+56623104*(1284+16384*u)) ∧
    Early (272546506+169869312*(9529+16384*u)) :=
  ⟨merge35 (by omega),merge35 (by omega)⟩

theorem conflict_charts (u : ℕ) :
    Early (857651914+120367356051456*(55633+65536*u)) ∧
    Early (442415818+13374150672384*(218+4096*u)) :=
  ⟨merge39 (by omega),merge35 (by omega)⟩

theorem paid {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {c : ℕ} (hit : Early c) : Q P c := by
  have label (n j : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨j,_,eq⟩ := hit
  exact (label c j).trans (eq.symm ▸ (label (9*c-1) j).symm)

def Duty (U : ℕ → Prop) (W : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ k, U k → covered k=false →
    TriplingAgreementBelowWith W P (10+144*k) → Q P (10+144*k)

theorem narrow {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (U : ℕ → Prop) (W : ℕ → ℕ) :
    Duty U W P ↔ Duty (fun k => U k ∧ ¬Early (10+144*k)) W P := by
  constructor
  · exact fun old k h => old k h.1
  · intro rest k mem hc below
    by_cases hit : Early (10+144*k)
    · exact paid inv hit
    · exact rest k ⟨mem,hit⟩ hc below

theorem criterion : (∀ n, 0<n → ReachesOne n) ↔
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
    Duty (fun k => True ∧ ¬Early (10+144*k)) Profile214WeightedLeaves.potentialKey P := by
  rw [Profile214WeightedPaperSource.criterion]
  constructor
  · intro old P inv
    exact (narrow inv (fun _=> True) _).mp (fun k _ => old P inv k)
  · intro rest P inv k
    exact (narrow inv (fun _=> True) _).mpr (rest P inv) k trivial

#print axioms physical
#print axioms full_images
#print axioms both
#print axioms conflict_charts
#print axioms narrow
#print axioms criterion
end CollatzConjecture.Profile214ReceiverMerger
