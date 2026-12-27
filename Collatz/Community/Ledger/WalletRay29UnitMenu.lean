import Collatz.Community.Ledger.WalletAffineUnitChain
import Collatz.Community.Ledger.WalletUnitDonorArithmetic
import Collatz.Community.Ledger.WalletAffineRibbonCheck
namespace CollatzConjecture.WalletRay29UnitMenu
open AffineMergeChecker WalletAffineUnitChain WalletAffineTrail
open WalletAffineRibbon (grade score)
set_option maxRecDepth 45000
set_option maxHeartbeats 1500000

def root : Aff :=⟨5004055690642,2^19792⟩
def slope (i : ℕ) :=2^(108-3*i)*3^(9831+2*i)
def H :=menu slope 36

private theorem numbers : ∀ i : Fin 36,9*slope i=8*slope (i+1) ∧
    2^4096*(2+slope i)<2^19792 ∧ slope i%9=0 :=by decide +kernel

theorem upper : Trail H root.nine (unit (slope 0)) :=by
  apply seed H _ _ 120 9782 (9*2^108) (by decide +kernel) (by decide +kernel) rfl
  decide +kernel

theorem lower : Trail H root (unit (slope 36)) :=by
  apply seed H _ _ 258 9767 1 (by decide +kernel) (by decide +kernel) rfl
  decide +kernel

theorem accepted : ∃ c,checkRoot H root c=true :=by
  apply exists_cert lower
  exact append upper (bridge slope 36 (fun i hi=>(numbers ⟨i,hi⟩).1))

theorem cheap {f : Aff} (mem : f∈H) (t : ℕ) (pos : 0<t) :
    0<f.eval t ∧ f.eval t%9=1 ∧ 2^4096*f.eval t<root.eval t :=by
  obtain ⟨i,idx,rfl⟩:=List.mem_map.mp mem
  have idx' : i<36 :=List.mem_range.mp idx
  obtain ⟨_,price,res⟩:=numbers ⟨i,idx'⟩
  change 0<1+slope i*t ∧ (1+slope i*t)%9=1 ∧ 2^4096*(1+slope i*t)<5004055690642+2^19792*t
  refine ⟨by omega,by rw [Nat.add_mod,Nat.mul_mod,res];simp,?_⟩
  have budget:=Nat.mul_lt_mul_of_pos_right price pos
  have l : 2^4096*(1+slope i*t)≤(2^4096*(2+slope i))*t :=by
    rw [Nat.mul_assoc];apply Nat.mul_le_mul_left;rw [Nat.add_mul];omega
  exact (l.trans_lt budget).trans_le (Nat.le_add_left ..)

theorem all_anchor {f : Aff} (mem : f∈H) : f.a=1 :=by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem;rfl

theorem support {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (below : ∀ y, 0<y → y%9=1 → 2^4096*y<root.eval t → (P y ↔ P (9*y-1))) :
    P (root.eval t) ↔ P (9*root.eval t-1) :=by
  obtain ⟨c,ok⟩:=accepted
  apply AffineMergeChecker.sound inv H root (by decide +kernel) c ok t
  intro f mem
  rcases t with _|t
  · simp only [Aff.eval,Nat.mul_zero,Nat.add_zero,all_anchor mem]
    have w:=WalletUnitDonorArithmetic.walk inv 3 8
    exact (show shortcutStep^[3] 8=1 by decide +kernel) ▸ w.symm
  · obtain ⟨p,u,lt⟩:=cheap mem _ (Nat.succ_pos _);exact below _ p u lt

theorem mandatory {fs : List Aff} (c : Cert) (ok : checkRoot fs root c=true)
    (anchors : ∀ f∈fs,0<f.s ∧ f.a=1) (z : ℤ) (low : 19770≤z) (high : z<19806) :
    ∃ f∈fs,grade f.s=z :=by
  apply WalletAffineRibbonCheck.mandatory (B:=root) (j:=258) (k:=120)
    (by decide +kernel) c ok anchors (by decide +kernel) (by decide +kernel) z
  rw [show grade root.s+score 258 root.a=19806 by
    change grade (2^19792)+score 258 5004055690642=19806
    rw [WalletAffineRibbon.grade_pow];decide +kernel,
    show grade root.nine.s+score 120 root.nine.a=19770 by
      change grade (9*2^19792)+score 120 (9*5004055690642-1)=19770
      rw [WalletAffineRibbon.grade_nine (Nat.two_pow_pos _),WalletAffineRibbon.grade_pow];decide +kernel]
  exact fun eq=> (not_le.mpr high) (eq.symm ▸ low)

theorem minimum {fs : List Aff} (c : Cert) (ok : checkRoot fs root c=true)
    (anchors : ∀ f∈fs,0<f.s ∧ f.a=1) : 36≤fs.length :=by
  let gs:=fs.map (fun f=>grade f.s)
  have sub : Finset.Ico (19770:ℤ) 19806⊆gs.toFinset :=by
    intro z hz;obtain ⟨l,h⟩:=Finset.mem_Ico.mp hz
    obtain ⟨f,mem,e⟩:=mandatory c ok anchors z l h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,mem,e⟩)
  have count:=Finset.card_le_card sub
  rw [show (Finset.Ico (19770:ℤ) 19806).card=36 by decide +kernel] at count
  exact count.trans (by simpa [gs] using List.toFinset_card_le gs)

#print axioms accepted
#print axioms support
#print axioms minimum
end CollatzConjecture.WalletRay29UnitMenu
