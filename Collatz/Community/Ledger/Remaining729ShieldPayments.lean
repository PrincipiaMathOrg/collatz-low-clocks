import Collatz.Community.Ledger.Remaining729ShieldClocks
import Collatz.Community.Ledger.DepthEightPowerCallback
import Collatz.Community.Ledger.DepthEightBuyerSpecialization
namespace CollatzConjecture.Remaining729ShieldPayments
open Function DepthEightPowerContacts
open Row314TwoFamilyIndependentFootprints (Shield Checked)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def Cleared (B : ℕ) : Prop := ∃ q j w k r, B=b q ∧ N q/32=2^j*w ∧ 0<w ∧
    0<r ∧ 3^j*w%2^k=r ∧ Remaining729ShieldClocks.accepts k r=true

theorem paid {W : ℕ→ℕ} {h : ℕ} (hit : Cleared (Row314TariffBottom.parent h)) :
    Row314CommonRank.Paid W h := by
  obtain ⟨q,j,w,k,r,eq,coord,pos,rp,modp,ok⟩:=hit
  apply Or.inl
  refine ⟨51+j+k,?_⟩
  change shortcutStep^[51+j+k] (Row314TariffBottom.parent h)=shortcutStep^[51+j+k] (9*Row314TariffBottom.parent h-1)
  rw [eq]
  exact Remaining729ShieldClocks.merged q j w k r coord pos rp modp ok

theorem original_demand (W : ℕ→ℕ) (u n : ℕ) (mem : u∈Remaining729ShieldClocks.book) :
    let q:=Remaining729ShieldClocks.qbase (2*u+1)+4096*n
    let h:=DepthEightPowerCallback.h q
    Row314TariffBottom.parent h=b q ∧ h%2=0 ∧ Shield (b q) ∧ Row314CommonRank.Paid W h := by
  let q:=Remaining729ShieldClocks.qbase (2*u+1)+4096*n
  obtain ⟨par,ev,shield⟩:=DepthEightPowerCallback.demand q
  refine ⟨par,ev,shield,Or.inl ⟨112,?_⟩⟩
  change shortcutStep^[112] (Row314TariffBottom.parent (DepthEightPowerCallback.h q))=
    shortcutStep^[112] (9*Row314TariffBottom.parent (DepthEightPowerCallback.h q)-1)
  rw [par]
  exact Remaining729ShieldClocks.whole u n mem

theorem cofinal (i u : ℕ) (hu : u∈Remaining729ShieldClocks.book) :
    ∃ q0, ∀ n : ℕ, let q:=q0+2^i*4096*n
      let h:=DepthEightPowerCallback.h q
      Row314TariffBottom.parent h=b q ∧ h%2=0 ∧ Shield (b q) ∧ Cleared (b q) ∧
        ∀ W : ℕ→ℕ, Row314CommonRank.Paid W h := by
  obtain ⟨q0,w0,pos,_,all⟩:=Remaining729ShieldClocks.everyHeight i u hu
  refine ⟨q0,?_⟩
  intro n
  let q:=q0+2^i*4096*n
  let w:=w0+205891132094649*4096*n
  obtain ⟨coord,z,_⟩:=all n
  obtain ⟨par,ev,shield⟩:=DepthEightPowerCallback.demand q
  have cleared : Cleared (b q) :=
    ⟨q,49+i,w,12,2*u+1,rfl,coord,Nat.add_pos_left pos _,Nat.succ_pos _,z,(List.mem_filter.mp hu).2⟩
  refine ⟨par,ev,shield,cleared,?_⟩
  intro W
  exact paid (par.symm ▸ cleared)

theorem fullClass (i u : ℕ) (hu : u∈Remaining729ShieldClocks.book) :
    ∃ a<2^i*4096, ∀ q, q ≡ a [MOD 2^i*4096] →
      ∃ w, 0<w ∧ w%2=1 ∧ N q/32=2^(49+i)*w ∧ 3^(49+i)*w%4096=2*u+1 ∧
        Cleared (b q) ∧ ∀ W : ℕ→ℕ, Row314CommonRank.Paid W (DepthEightPowerCallback.h q) := by
  obtain ⟨q0,w0,_,odd,all⟩:=Remaining729ShieldClocks.everyHeight i u hu
  let t:=2^i
  let M:=t*4096
  let f (q : ℕ):=36338670060079+205891132094649*q
  have scale (q : ℕ) : N q/32=2^49*f q := by unfold N f;omega
  obtain ⟨c,z,_⟩:=all 0
  simp only [Nat.mul_zero,Nat.add_zero] at c z
  rw [scale,pow_add,Nat.mul_assoc] at c
  have e : f q0=t*w0 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 49) c
  have tp : 0<t := Nat.two_pow_pos i
  have mp : 0<M := Nat.mul_pos tp (by decide)
  refine ⟨q0%M,Nat.mod_lt _ mp,?_⟩
  intro q hq
  have hm : q ≡ q0 [MOD M] := hq.trans (Nat.mod_mod ..)
  have ef : f q ≡ t*w0 [MOD M] := by
    rw [←e];exact (hm.mul_left 205891132094649).add_left 36338670060079
  have div : t∣f q := (ef.dvd_iff (dvd_mul_right t 4096)).mpr (dvd_mul_right t w0)
  obtain ⟨w,hw⟩:=div
  rw [hw] at ef
  have wm : w ≡ w0 [MOD 4096] := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt tp) ef
  have oddw : w%2=1 := Eq.trans (wm.of_dvd (by decide : 2∣4096)) odd
  have pos : 0<w := by by_contra! hn;have hzero:=Nat.eq_zero_of_le_zero hn;rw [hzero] at oddw;contradiction
  have coord : N q/32=2^(49+i)*w := by rw [scale,hw,pow_add,Nat.mul_assoc]
  have zw : 3^(49+i)*w%4096=2*u+1 := Eq.trans (wm.mul_left _) z
  have clearB : Cleared (b q) := ⟨q,49+i,w,12,2*u+1,rfl,coord,pos,Nat.succ_pos _,zw,(List.mem_filter.mp hu).2⟩
  refine ⟨w,pos,oddw,coord,zw,clearB,?_⟩
  intro W
  exact paid ((DepthEightPowerCallback.demand q).1.symm ▸ clearB)

#print axioms fullClass

private theorem shortPhase (q : ℕ) : (q%256=68 → (333+363*q)%256=185) ∧
    (q%256=82 → (333+363*q)%256=147) := by
  constructor <;> intro e <;> omega

theorem short (q : ℕ) (res : q%256=68 ∨ q%256=82) :
    shortcutStep^[108] (b q)=shortcutStep^[108] (9*b q-1) := by
  let w:=36338670060079+205891132094649*q
  have c : N q/32=2^49*w := by unfold N w;omega
  have pos : 0<w := Nat.add_pos_left (by decide) _
  have fac : 3^49*w%256=(333+363*q)%256 :=
    (Remaining729ShieldClocks.phaseUnit q).of_dvd (by decide : 256∣4096)
  rcases res with e|e
  · exact Remaining729ShieldClocks.merged q 49 w 8 185 c pos (by decide)
      (fac.trans ((shortPhase q).1 e)) (by decide +kernel)
  · exact Remaining729ShieldClocks.merged q 49 w 8 147 c pos (by decide)
      (fac.trans ((shortPhase q).2 e)) (by decide +kernel)

#print axioms cofinal
#print axioms short

theorem different_receipts (q t : ℕ) : b q≠DepthEightShieldContacts.A.b t ∧ b q≠DepthEightShieldContacts.B.b t := by
  have x : b q%81=46 := by unfold b;omega
  have y : DepthEightShieldContacts.A.b t%81=19 := by unfold DepthEightShieldContacts.A.b;omega
  have z : b q%27=19 := by unfold b;omega
  have u : DepthEightShieldContacts.B.b t%27=1 := by unfold DepthEightShieldContacts.B.b;omega
  omega

theorem trim (W : ℕ→ℕ) (F K X P : ℕ→Prop) :
    Row314TariffBottom.Sparse W F K X P ↔
    Row314TariffBottom.Sparse W (fun b=>F b ∧ ¬Cleared b) K X P := by
  constructor
  · intro full h tight late six unpaid extra
    apply full h _ late six unpaid extra
    rcases tight with ⟨even,yes,_⟩|five
    · exact Or.inl ⟨even,yes⟩
    · exact Or.inr five
  · intro narrow h tight late six unpaid extra
    apply narrow h _ late six unpaid extra
    rcases tight with ⟨even,yes⟩|five
    · exact Or.inl ⟨even,yes,fun hit=>unpaid (paid hit)⟩
    · exact Or.inr five

theorem middle {L : ℕ} (large : 2^77<L) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314TariffBottom.Sparse (Row314MiddleFootprints.weight L) (fun b=>Shield b ∧ ¬Cleared b)
      Row314MiddleFootprints.Kept Checked ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining large).trans (trim _ _ _ _ _)

theorem buyer {L : ℕ} (large : 2^77<L) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314TariffBottom.Sparse (Row314BuyerFootprints.weight L) (fun b=>Shield b ∧ ¬Cleared b)
      (Row314BuyerFootprints.Kept L) Checked ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining large).trans (trim _ _ _ _ _)

#print axioms paid
#print axioms original_demand
#print axioms different_receipts
#print axioms middle
#print axioms buyer
end CollatzConjecture.Remaining729ShieldPayments
