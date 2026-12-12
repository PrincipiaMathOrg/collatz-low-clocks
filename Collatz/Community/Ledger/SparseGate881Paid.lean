import Collatz.Community.Ledger.SparseGate881
namespace CollatzConjecture.SparseGate881Paid
open Function SparseReverseBlocks SparseGate881
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open OneFamilyBoundedRank (Step)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
set_option maxRecDepth 25000
set_option maxHeartbeats 550000

def Small (b : ℕ) := ∃ i, 0<shortcutStep^[i] b ∧ 196609*shortcutStep^[i] b≤b
def Phase (v : ℕ) := 2^77∣tower (k v)

theorem binary {v : ℕ} (p : Phase v) :
    Small (B v) ∧ Small (c v) := by
  have eq : tower (k v)=214100+531441*v := by unfold tower k;omega
  unfold Phase at p
  rw [eq] at p
  have ct : 214100+531441*v ≡ 214100+531441*77380695180073764524652 [MOD 2^77] :=
    (Nat.modEq_zero_iff_dvd.mpr p).trans (by decide +kernel)
  have cop : Nat.Coprime (2^77) 531441 := by decide +kernel
  have vm : v%2^77=77380695180073764524652 :=
    Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' 214100 ct)
  let a:=v/2^77
  have form : v=77380695180073764524652+2^77*a := by
    have f:=Nat.mod_add_div v (2^77);rw [vm] at f;exact f.symm
  constructor
  · refine ⟨81,?_⟩
    have f : B v=24369347571670270514219731930+2^81*(19683*a) := by
      rw [(chart v).2.2.2,form];ring
    rw [f,shortcutIterate_add_pow,
      show shortcutStep^[81] 24369347571670270514219731930=122536209594023003390554 by decide +kernel,
      show shortcutSlope 81 24369347571670270514219731930=3^40 by decide +kernel]
    clear p eq ct cop vm form; omega
  refine ⟨70,?_⟩
  have f : c v=22820495576945914043494289434+2^70*(37748736*a) := by
    unfold c;rw [form];ring
  rw [f,shortcutIterate_add_pow,
    show shortcutStep^[70] 22820495576945914043494289434=107455037664899993960449 by decide +kernel,
    show shortcutSlope 70 22820495576945914043494289434=3^33 by decide +kernel]
  clear p eq ct cop vm form; omega

theorem use_gate {P : ℕ → Prop} {v : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (lo : Small (B v)) (aux : Small (c v)) (gate : Q P (c v))
    (small : ∀ x, 0<x → 196609*x≤B v → (P x ↔ P 1)) : Q P (B v) := by
  obtain ⟨i,ip,ic⟩:=lo
  obtain ⟨j,jp,jc⟩:=aux
  have lhs:=(label_iterate inv i (B v)).trans (small _ ip ic)
  have rhs:=(label_iterate inv j (c v)).trans (small _ jp (jc.trans (chart v).2.1.le))
  have arm:=label_iterate inv 11 (9*c v-1)
  rw [(bridge v).2.1] at arm
  exact lhs.trans (rhs.symm.trans (gate.trans arm))

theorem bounded {P : ℕ → Prop} {v : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (p : Phase v) : Step P (k v) := by
  intro early small
  obtain ⟨a,b⟩:=binary p
  refine use_gate inv a b ?_ small
  rw [(chart v).1]
  exact early (825+2048*v) (by unfold k;omega)

theorem guard {v : ℕ} (mem : oorWitness (B v)) :
    S (B v) ∧ S (c v) ∧ V (c v)<V (B v) := by
  have l:=support mem
  have r:=support (preserve mem)
  have x : V (c v)=c v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) r
  have y : V (B v)=B v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) l
  exact ⟨l,r,by rw [x,y];exact (chart v).2.1⟩

theorem paid_at {v : ℕ} (mem : oorWitness (B v)) (lo : Small (B v)) (aux : Small (c v)) :
    Paid (B v) := by
  intro P inv below
  obtain ⟨l,_,less⟩:=guard mem
  have y : V (B v)=B v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) l
  refine use_gate inv lo aux ?gate ?cash 
  case cash =>
    intro x xp cash
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq y.symm)
  exact below _ (by unfold c;omega) (by unfold c;omega) less

theorem paid {v : ℕ} (mem : oorWitness (B v)) (p : Phase v) : Paid (B v) :=
  paid_at mem (binary p).1 (binary p).2

#print axioms binary
#print axioms bounded
#print axioms guard
#print axioms paid
end CollatzConjecture.SparseGate881Paid
