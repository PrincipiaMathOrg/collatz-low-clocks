import Collatz.Community.Ledger.SparseReverseBlocks
import Collatz.Community.Ledger.TriplingSparseFirstContact

namespace CollatzConjecture.SparseReverseObstruction
open Function SparseReverseBlocks Row314ReverseTernary
open TriplingSparseSignedPrefix TriplingSparseWitness TriplingSparseObstruction
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

/-- The two exact first-contact exclusions, retaining the trivial self-edge. -/
def Blocked (H B : ℕ) : Prop :=
  let v := shortcutStep^[3] (9*B-1)
  oorWitness B ∧
    (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B → shortcutStep^[i] v ≠ shortcutStep^[g] y) ∧
    (∀ c y i g : ℕ, 0<c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
      i ≤ H → g ≤ H → shortcutStep^[i] v=shortcutStep^[g] y →
      c=B ∧ y=9*B-1 ∧ g=i+3)

/-- Use the signed contact lemma at depth H but the survival lemma at the independent depth N. -/
theorem blocked {H N k : ℕ} (level : H≤N) (divisible : 3^H ∣ k) (fit : Fits N k) :
    Blocked H (buyer k) := by
  obtain ⟨r,ek⟩:=divisible
  let L := 4*N+100
  let t := 17+243*k
  let B := 10+144*k
  have ht : t=17+243*k := rfl
  have form : t=17+3^(H+5)*r := by unfold t;rw [ek,pow_add];ring
  have div : 2^L ∣ t := fit.1
  have lo : 2^L ≤ t := fit.2.1
  have hi : t < 2*2^L*3^(N+5) := by
    have h : t<2^L*3^(N+5) := fit.2.2
    rw [Nat.mul_assoc];omega
  change Blocked H B
  unfold Blocked
  have p10 : 2^10 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  have pH : 2^(H+2) ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  rw [pow_add] at pH
  have hp : 0<(2:ℕ)^H := by positivity
  have large : 2*2^H<t := by omega
  have strong : 1024 ≤ t := by omega
  have hk : 1 ≤ k := by omega
  have hB : 27*B+2=16*t := by dsimp [B]; omega
  have hR : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast form
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := by
    have e := shortcutIterate_add_pow 3 89 (162*k)
    rw [show 9*B-1=89+2^3*(162*k) by dsimp [B]; omega,e,
        show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega
  have surv := survives N k t ht div hi
  have target (i g y : ℕ) (ih : i ≤ H)
      (meet : shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g] y) :
      (2:ℤ)^i*(step^[g] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    obtain ⟨u,eu⟩ := div
    have hL : i ≤ L := by dsimp [L]; omega
    have hu : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at eu; omega
    rw [early,show 6*t-1=2^L*(6*u)-1 by rw [eu]; ring_nf,
      tower_prefix _ _ _ hL (by omega)] at meet
    rw [cast_iter,←meet]
    have pos : 0<3^i*(2^(L-i)*(6*u)) := by positivity
    have eq : 2^i*(3^i*(2^(L-i)*(6*u))-1+1)=6*t*3^i := by
      rw [Nat.sub_add_cancel pos]
      calc
        _ = 6*(2^(i+(L-i))*u)*3^i := by rw [pow_add]; ring
        _ = _ := by rw [show i+(L-i)=L by omega,←eu]
    exact_mod_cast eq
  refine ⟨?_,?_,?_⟩
  · refine ⟨k-1,by omega,?_,?_⟩
    · have e := shortcutIterate_add_pow 2 39 (144*k)
      rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
        show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
    · rwa [show 615+576*(k-1)=39+576*k by omega]
  · intro y i g ih gh cheap meet
    have h := signed_contact H i g gh B 0 t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by exact_mod_cast (show (27*B:ℤ)=16*t-2 by omega))
      (Or.inl (by exact_mod_cast cheap)) (target i g y ih meet)
    dsimp [B] at h; omega
  · intro c y i g hc cb hr arm ih gh meet
    have hg : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by rcases arm with h|h <;> omega
    have h := signed_contact H i g gh B c t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by omega)
      (Or.inr ⟨by exact_mod_cast cb,by exact_mod_cast hr,hg⟩) (target i g y ih meet)
    omega


theorem delay {H B x g : ℕ} (bad : Blocked H B)
    (fee : 6*x≤B) (hit : shortcutStep^[g] x=9*B-1) : H<g+3 := by
  by_contra! short
  apply bad.2.1 x 0 (3+g) (by omega) (by omega) fee
  rw [iterate_add_apply,hit]
  rfl

theorem both {D H a b : ℕ} (cost : 196609≤D) :
    ∃ M, H+b≤M ∧ ∀ N≥M, ∃ k₀, ∀ j<3^(N-M),
      let k:=k₀+width N*3^M*j
      let B:=buyer k
      Prefix H a b k ∧ Blocked H B ∧ PairSmall D B ∧
        ∃ y g, 0<y ∧ D*y<B ∧ shortcutStep^[g] y=9*B-1 ∧ H<g+3 := by
  obtain ⟨M,hm,all⟩:=blocks H a b D
  refine ⟨M,hm,?_⟩
  intro N hn
  obtain ⟨k₀,hit⟩:=all N hn
  refine ⟨k₀,?_⟩
  intro j hj
  obtain ⟨pre,fit,pair⟩:=hit j hj
  have bad:=blocked (H:=H) (by omega) (by obtain ⟨v,eq⟩:=pre;exact ⟨_,eq⟩) fit
  refine ⟨pre,bad,pair,?_⟩
  obtain ⟨x,y,i,g,_,yp,_,meet,fee⟩:=pair
  have cash:=(Nat.mul_le_mul_left D (le_max_right x y)).trans_lt fee
  exact ⟨y,g,yp,cash,meet,delay bad ((Nat.mul_le_mul_right y (by omega : 6≤D)).trans cash.le) meet⟩

#print axioms blocked
#print axioms delay
#print axioms both
end CollatzConjecture.SparseReverseObstruction
