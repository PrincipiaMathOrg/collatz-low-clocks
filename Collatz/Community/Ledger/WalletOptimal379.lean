import Collatz.Community.Ledger.WalletAffineRibbonCheck
import Collatz.Community.Ledger.WalletUnitDonorStrict
namespace CollatzConjecture.WalletOptimal379
open AffineMergeChecker WalletUnitDonorArithmetic
open WalletAffineRibbon (grade score)
open WalletUnitDonorRank (C)
open WalletUnifiedResidual (V Residual)
local notation "T" => shortcutStep

set_option exponentiation.threshold 2048

def root : Aff :=⟨379,2^408⟩
def slope (i : ℕ) :=2^(39-3*i)*3^(184+2*i)
def D (i t : ℕ) :=1+slope i*t

theorem lower (t : ℕ) : T^[369] (root.eval t)=D 0 t :=by
  have entry : root.eval t=379+2^369*(2^39*t) :=by change 379+2^408*t=_;ring
  rw [entry,shortcutIterate_add_pow,show T^[369] 379=1 by decide +kernel]
  unfold D
  rw [←Nat.mul_assoc,show shortcutSlope 369 379*2^39=slope 0 by decide +kernel]

theorem upper (t : ℕ) : T^[408] (9*root.eval t-1)=D 13 t :=by
  have entry : 9*root.eval t-1=3410+2^408*(9*t) :=by
    change 9*(379+2^408*t)-1=_;rw [Nat.mul_add,Nat.mul_left_comm 9];omega
  rw [entry,shortcutIterate_add_pow,show T^[408] 3410=1 by decide +kernel]
  unfold D
  rw [←Nat.mul_assoc,show shortcutSlope 408 3410*9=slope 13 by decide +kernel]

private theorem numerical : ∀ i : Fin 13,
    9*slope i=8*slope (i+1) ∧ C*(2+slope i)<2^408 ∧ slope i%9=0 :=by decide +kernel

theorem next {i : ℕ} (ok : i<13) (t : ℕ) : T^[3] (9*D i t-1)=D (i+1) t :=by
  obtain ⟨eq,_,_⟩:=numerical ⟨i,ok⟩
  have e : 9*D i t-1=8+2^3*(slope (i+1)*t) :=by
    dsimp only [D]
    rw [Nat.mul_add,←Nat.mul_assoc,show 9*slope i=8*slope (i+1) from eq,Nat.mul_assoc 8];omega
  rw [e,shortcutIterate_add_pow,show T^[3] 8=1 by decide +kernel,
    show shortcutSlope 3 8=1 by decide +kernel,one_mul];rfl

theorem cheap {i : ℕ} (ok : i<13) {t : ℕ} (pos : 0<t) : C*(D i t+1)<root.eval t :=by
  have small:= (numerical ⟨i,ok⟩).2.1
  have room:=Nat.mul_lt_mul_of_pos_right small pos
  have c : C*(D i t+1)≤C*(2+slope i)*t :=by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold D;rw [Nat.add_mul];omega
  exact c.trans_lt (room.trans_le (Nat.le_add_left ..))

theorem sufficient {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n)) (t : ℕ)
    (inputs : ∀ i,i<13→Q P (D i t)) : Q P (root.eval t) :=by
  have chain (i : ℕ) (bound : i≤13) : P (D 0 t) ↔ P (D i t) :=by
    induction i with
    | zero=>rfl
    | succ i ih=>
      have step:=walk inv 3 (9*(D i t)-1)
      rw [next (by omega : i<13) t] at step
      exact (ih (by omega)).trans ((inputs _ (by omega)).trans step)
  have l:=walk inv 369 (root.eval t)
  have r:=walk inv 408 (9*root.eval t-1)
  rw [lower] at l;rw [upper] at r
  exact l.trans ((chain 13 (by decide)).trans r.symm)

theorem pay (J : ℕ→ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n)) (t : ℕ)
    (below : TriplingAgreementBelowWith (V J) P (root.eval t)) : Q P (root.eval t) :=by
  apply sufficient inv
  intro i hi
  rcases t with _|t
  · have edge:=walk inv 3 8
    change P 1 ↔ P 8
    exact (show T^[3] 8=1 by decide +kernel) ▸ edge.symm
  · have res : D i (t+1)%9=1 :=by
      unfold D;rw [Nat.add_mod,Nat.mul_mod,(numerical ⟨i,hi⟩).2.2];simp
    exact below _ (by unfold D;omega) res (WalletUnitDonorRank.price (cheap hi (by omega)) J)

theorem required {H : List Aff} (cert : Cert) (checked : checkRoot H root cert=true)
    (anchors : ∀ f∈H,0<f.s ∧ f.a=1) :
    ∀ cut : ℤ,407≤cut → cut<420 → ∃ f∈H,grade f.s=cut :=by
  intro cut a b
  apply WalletAffineRibbonCheck.mandatory (B:=root) (j:=39) (k:=88)
    (by decide +kernel) cert checked anchors (by decide +kernel) (by decide +kernel) cut
  rw [show grade root.s+score 39 root.a=407 by
    change grade (2^408)+score 39 379=407
    rw [WalletAffineRibbon.grade_pow];decide +kernel,
    show grade root.nine.s+score 88 root.nine.a=420 by
      change grade (9*2^408)+score 88 3410=420
      rw [WalletAffineRibbon.grade_nine (by positivity),WalletAffineRibbon.grade_pow];decide +kernel]
  exact fun eq=> (not_le.mpr b) (eq ▸ a)

theorem minimum {H : List Aff} (cert : Cert) (checked : checkRoot H root cert=true)
    (anchors : ∀ f∈H,0<f.s ∧ f.a=1) : 13≤H.length :=by
  let gs:=H.map (fun f=>grade f.s)
  have sub : Finset.Ico (407:ℤ) 420⊆gs.toFinset :=by
    intro cut h
    have bounds:=Finset.mem_Ico.mp h
    obtain ⟨f,hf,eq⟩:=required cert checked anchors cut bounds.1 bounds.2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,eq⟩)
  have count:=Finset.card_le_card sub
  have card : (Finset.Ico (407:ℤ) 420).card=13 :=by decide +kernel
  rw [card] at count
  exact count.trans (by simpa [gs] using List.toFinset_card_le gs)

#print axioms pay
#print axioms minimum
end CollatzConjecture.WalletOptimal379
