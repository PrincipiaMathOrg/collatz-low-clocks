import Collatz.Community.Ledger.WalletCutBuyer
import Collatz.Community.Ledger.WalletGraphPhysicalClocks
namespace CollatzConjecture.WalletPrunedForest
open RayComponentCore (Label Edge norm advance restrict child link)
open NativeUpperPathAPI (Form)
open WalletPersistentCut (All Joined Path)
open WalletCutBuyer (Edges step)

private theorem membership {V : Type} {C : V→Prop} {paid free : V→V→Prop}
    (pe : ∀ i j,paid i j→(C i ↔ C j)) (fe : ∀ i j,free i j→(C i ↔ C j))
    {i j : V} (h : Path paid free i j) : C i ↔ C j :=by
  induction h with
  | rel i j r=>exact r.elim (pe i j) (fe i j)
  | refl i=>rfl
  | symm i j _ ih=>exact ih.symm
  | trans i j k _ _ ih jh=>exact ih.trans jh

private theorem filterPath {V : Type} {C : V→Prop} {paid free kept : V→V→Prop}
    (pe : ∀ i j,paid i j→(C i ↔ C j)) (fe : ∀ i j,free i j→(C i ↔ C j))
    (spec : ∀ i j,kept i j ↔ paid i j ∧ C i) {i j : V} (buyer : C i) :
    Path paid free i j ↔ Path kept free i j :=by
  constructor
  · intro h
    induction h with
    | rel i j r=>exact .rel _ _ (r.imp_left (fun ok=>(spec _ _).mpr ⟨ok,buyer⟩))
    | refl i=>exact .refl _
    | symm i j h ih=>exact .symm _ _ (ih ((membership pe fe h).mpr buyer))
    | trans i j k h _ ih jh=>exact .trans _ _ _ (ih buyer) (jh ((membership pe fe h).mp buyer))
  · intro h
    clear buyer
    induction h with
    | rel i j r=>exact .rel _ _ (r.imp_left (fun ok=>((spec _ _).mp ok).1))
    | refl i=>exact .refl _
    | symm i j _ ih=>exact .symm _ _ ih
    | trans i j k _ _ ih jh=>exact .trans _ _ _ ih jh

theorem horizon {V : Type} {C : V→Prop} {color : Label→Prop}
    (stay : ∀ r q,color (child r q) ↔ color q)
    {paid kept : V→V→Prop} (pe : ∀ i j,paid i j→(C i ↔ C j))
    (spec : ∀ i j,kept i j ↔ paid i j ∧ C i)
    (n : ℕ) (s : V→Label) (shape : ∀ i,C i ↔ color (s i)) {i j : V} (buyer : C i) :
    All step (Joined paid id i j) n s ↔ All step (Joined kept id i j) n s :=by
  induction n generalizing s with
  | zero=>exact filterPath (free:=fun a b=>s a=s b) pe (fun a b e=>by rw [shape a,shape b,e]) spec buyer
  | succ n ih=>
    change (∀ bit,_) ↔ (∀ bit,_)
    exact forall_congr' (fun bit=>ih (step bit s) (fun a=>(shape a).trans (stay bit.toNat (s a)).symm))

variable {K : ℕ→Prop} (double : ∀ s,K (2*s) ↔ K s) (triple : ∀ s,K (3*s) ↔ K s)
include double triple

private theorem advance_slope (a : Label) : K (advance a).2 ↔ K a.2 :=by
  rcases a with ⟨a,s⟩
  unfold advance;dsimp only
  by_cases even:s%2=0
  · rw [ite_eq_left even]
    have eq : s=2*(s/2) :=by omega
    have half : K (s/2) ↔ K s :=by simpa only [←eq] using (double (s/2)).symm
    split
    · exact half
    · exact (triple _).trans half
  · rw [ite_eq_right even]

private theorem norm_slope (a : Label) (h : ℕ) : K (norm a h).2 ↔ K a.2 :=by
  induction h generalizing a with
  | zero=>rfl
  | succ h ih=>exact (ih (advance a)).trans (advance_slope double triple a)

private theorem sides (f : Form) : (K (link f).1.2 ↔ K f.s) ∧ (K (link f).2.2 ↔ K f.s) :=by
  refine ⟨norm_slope double triple (f.a,f.s) f.e,?_⟩
  have upper:=norm_slope double triple ((NativeUpperPathAPI.upper f).a,9*f.s) f.e
  exact upper.trans (by rw [show 9*f.s=3*(3*f.s) by ring,triple,triple])

/-- Removing every helper whose normalized slope cannot enter the buyer's
class preserves exact graph connectivity at each dyadic horizon. -/
theorem original [DecidablePred K] (b : Form) (fs : List Form) (n : ℕ) (yes : K b.s) :
    All step (Joined (Edges (fs.map link)) id (link b).1 (link b).2) n id ↔
    All step (Joined (Edges ((fs.filter (fun f=>decide (K f.s))).map link)) id
      (link b).1 (link b).2) n id :=by
  apply horizon (color:=fun e=>K e.2) (C:=fun e=>K e.2) _ _ _ n id (fun _=>Iff.rfl) ((sides double triple b).1.mpr yes)
  · exact fun r q=>(advance_slope double triple (restrict r q)).trans (double q.2)
  · intro i j hh
    obtain ⟨f,_,h⟩:=List.mem_map.mp hh
    have facts:=sides double triple f
    have eq:=facts.1.trans facts.2.symm
    rwa [h] at eq
  · intro i j
    constructor
    · intro hh
      obtain ⟨f,mem,h⟩:=List.mem_map.mp hh
      obtain ⟨ok,k⟩:=List.mem_filter.mp mem
      have left:K (link f).1.2:=(sides double triple f).1.mpr (of_decide_eq_true k)
      exact ⟨List.mem_map.mpr ⟨f,ok,h⟩,by rwa [h] at left⟩
    · rintro ⟨hh,left⟩
      obtain ⟨f,ok,h⟩:=List.mem_map.mp hh
      refine List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨ok,decide_eq_true ?_⟩,h⟩
      apply (sides double triple f).1.mp
      rwa [h]
#print axioms horizon
#print axioms original
end CollatzConjecture.WalletPrunedForest
