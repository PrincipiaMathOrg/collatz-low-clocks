import Collatz.Community.Ledger.Cell28InteriorMergers
import Collatz.Community.Ledger.Cell28CrossPhases
namespace CollatzConjecture.Cell28HalfPhases
open Function
open Cell28InteriorMergers (Word words start step)
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def Good (w : ℕ) : Prop := w%8=0 ∨ w%32=18 ∨ w%64=10 ∨ w%128=90 ∨ w%256=186 ∨ w%16=14 ∨ w%256=61 ∨ w%4=3
instance (w : ℕ) : Decidable (Good w) := by unfold Good;infer_instance

theorem half : ((List.range 256).filter (fun w=>decide (Good w))).length=128 := by decide +kernel

private theorem later {n m a k : ℕ} (small : a≤k) (same : shortcutStep^[a] n=shortcutStep^[a] m) :
    shortcutStep^[k] n=shortcutStep^[k] m := by
  rw [show k=(k-a)+a by omega]
  simp only [iterate_add_apply,same]

private theorem helper (w : ℕ) (good : Good w) :
    shortcutStep^[33] (Cell28CrossLoop.helper w)=shortcutStep^[33] (9*Cell28CrossLoop.helper w-1) := by
  rcases good with h|h|h|h|h|h|h|h
  · have e:=Cell28InteriorMergers.merger (⟨1,0,3,28⟩ : Word) (show words[0] ∈ words from List.getElem_mem (by decide +kernel)) (w/8)
    change shortcutStep^[28] (571723570+2415919104*(w/8))=shortcutStep^[28] (9*(571723570+2415919104*(w/8))-1) at e
    have addr : Cell28CrossLoop.helper w=571723570+2415919104*(w/8) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=28) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,18,5,30⟩ : Word) (show words[1] ∈ words from List.getElem_mem (by decide +kernel)) (w/32)
    change shortcutStep^[30] (6007541554+9663676416*(w/32))=shortcutStep^[30] (9*(6007541554+9663676416*(w/32))-1) at e
    have addr : Cell28CrossLoop.helper w=6007541554+9663676416*(w/32) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=30) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,10,6,31⟩ : Word) (show words[2] ∈ words from List.getElem_mem (by decide +kernel)) (w/64)
    change shortcutStep^[31] (3591622450+19327352832*(w/64))=shortcutStep^[31] (9*(3591622450+19327352832*(w/64))-1) at e
    have addr : Cell28CrossLoop.helper w=3591622450+19327352832*(w/64) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=31) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,90,7,32⟩ : Word) (show words[3] ∈ words from List.getElem_mem (by decide +kernel)) (w/128)
    change shortcutStep^[32] (27750813490+38654705664*(w/128))=shortcutStep^[32] (9*(27750813490+38654705664*(w/128))-1) at e
    have addr : Cell28CrossLoop.helper w=27750813490+38654705664*(w/128) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=32) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,186,8,33⟩ : Word) (show words[4] ∈ words from List.getElem_mem (by decide +kernel)) (w/256)
    change shortcutStep^[33] (56741842738+77309411328*(w/256))=shortcutStep^[33] (9*(56741842738+77309411328*(w/256))-1) at e
    have addr : Cell28CrossLoop.helper w=56741842738+77309411328*(w/256) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=33) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,14,4,29⟩ : Word) (show words[5] ∈ words from List.getElem_mem (by decide +kernel)) (w/16)
    change shortcutStep^[29] (4799582002+4831838208*(w/16))=shortcutStep^[29] (9*(4799582002+4831838208*(w/16))-1) at e
    have addr : Cell28CrossLoop.helper w=4799582002+4831838208*(w/16) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=29) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,61,8,33⟩ : Word) (show words[6] ∈ words from List.getElem_mem (by decide +kernel)) (w/256)
    change shortcutStep^[33] (18993106738+77309411328*(w/256))=shortcutStep^[33] (9*(18993106738+77309411328*(w/256))-1) at e
    have addr : Cell28CrossLoop.helper w=18993106738+77309411328*(w/256) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=33) (by decide)
    rw [addr]
    exact e
  · have e:=Cell28InteriorMergers.merger (⟨1,3,2,27⟩ : Word) (show words[7] ∈ words from List.getElem_mem (by decide +kernel)) (w/4)
    change shortcutStep^[27] (1477693234+1207959552*(w/4))=shortcutStep^[27] (9*(1477693234+1207959552*(w/4))-1) at e
    have addr : Cell28CrossLoop.helper w=1477693234+1207959552*(w/4) := by unfold Cell28CrossLoop.helper;omega
    apply later (a:=27) (by decide)
    rw [addr]
    exact e

theorem merge_at (j t m w : ℕ) (x : Cell28Triangle.x t=11+Cell28CrossRays.spacing j*m)
    (p : Cell28CrossRays.scale j*m=4065589829+2147483648*w) (good : Good w) :
    let b:=TwoHelperCatalog.B 4 t
    shortcutStep^[33+(61+2*j)] b=shortcutStep^[33+(61+2*j)] (9*b-1) := by
  unfold Cell28CrossRays.spacing at x
  unfold Cell28CrossRays.scale at p
  rw [Nat.mul_assoc] at x p
  obtain ⟨lo,hi⟩:=Cell28CrossLoop.contacts t j m w x p
  dsimp only
  simp only [iterate_add_apply,lo,hi]
  exact (helper w good).symm

theorem each (j r : ℕ) (good : Good r) : ∃ t,∀ z,let b:=TwoHelperCatalog.B 4 (t+Cell28CrossRays.period j*256*z)
    shortcutStep^[33+(61+2*j)] b=shortcutStep^[33+(61+2*j)] (9*b-1) := by
  obtain ⟨t,all⟩:=Cell28CrossPhases.address j 8 r
  refine ⟨t,fun z=>?_⟩
  obtain ⟨m,w,x,p,hr⟩:=all z
  apply merge_at j _ m w x p
  change w%256=r%256 at hr
  unfold Good at good ⊢
  omega

#print axioms half
#print axioms each
end CollatzConjecture.Cell28HalfPhases
