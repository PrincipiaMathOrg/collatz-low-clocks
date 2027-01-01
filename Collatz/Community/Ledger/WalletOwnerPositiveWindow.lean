import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.WalletPositiveWindow
namespace CollatzConjecture.WalletOwnerPositiveWindow
open WalletDyadicSourceClassification (owner terminal)
open WalletLastPivotRank (middle_floor stock_floor absent without_mark)
open Row314CommonRank (Paid parent)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314BatchRetainedShield (stock)
open Row314ResidualBuyerRank (Source)
open RayFortyClass1841 (Mark)
open RayPackedStock (Ready interior)
local notation "T" =>shortcutStep
set_option exponentiation.threshold 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem rate (t : ℕ) : stock (owner t)=2^65*owner t :=WalletLastPivotRank.owner_rate t

private theorem centre {t i j h : ℕ} (addr : parent h=owner t)
    (lo : T^[i] (owner t)=1) (hi : T^[j] (9*owner t-1)=1) : Paid stock h :=by
  let c : ℕ:=1579979314
  have ready : Ready c 1207959552 :=interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  obtain ⟨f,p,n,_⟩:=ready 0
  simp only [Nat.mul_zero,Nat.add_zero] at f p n
  have price : stock c=c :=stock_floor p n f
  refine Or.inr (Or.inr (Or.inl ⟨c,by decide,by decide,?_,?_,?_⟩))
  · rw [addr,price,rate];unfold owner c;omega
  · refine ⟨i,118,?_⟩;rw [addr,lo];decide +kernel
  · refine ⟨j,164,?_⟩;rw [addr,hi];decide +kernel

def depth (i j : ℕ) :=max i j - 24
def point (t i j y : ℕ) :=t+4*2^(depth i j)*y
def donor (t i j y : ℕ) :=t+3*2^(depth i j)*y

theorem purchased {t i j : ℕ} (low : T^[i] (owner t)=1) (high : T^[j] (9*owner t-1)=1)
    (y h : ℕ) (addr : parent h=owner (point t i j y)) : Paid stock h :=by
  by_cases yp : y=0
  · subst y;exact centre (by simpa [point] using addr) low high
  let s:=36691771392*2^(depth i j)
  have room : 2^(max i j)∣s :=by
    have e : max i j≤24+depth i j :=by unfold depth;omega
    apply (pow_dvd_pow (2:ℕ) e).trans
    rw [pow_add]
    refine ⟨2187,?_⟩
    dsimp [s];ring
  have dyn:=WalletPositiveWindow.pair (show 0<owner t by unfold owner;omega) room low high y
  have be : owner (point t i j y)=owner t+s*(4*y) :=by unfold owner point s;ring
  have de : owner (donor t i j y)=owner t+s*(3*y) :=by unfold owner donor s;ring
  have lt : donor t i j y<point t i j y :=by
    have k : 0<2^(depth i j)*y:=Nat.mul_pos (by positivity) (by omega)
    unfold donor point;rw [Nat.mul_assoc,Nat.mul_assoc];omega
  have cost : stock (owner (donor t i j y))<stock (parent h) :=by
    rw [addr,rate,rate]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    unfold owner;omega
  refine Or.inr (Or.inr (Or.inl ⟨_,?_,?_,cost,?_,?_⟩))
  · unfold owner;omega
  · unfold owner;omega
  · exact ⟨i+2,i,by rw [addr,be,de];exact dyn.1⟩
  · exact ⟨j+2,j,by rw [addr,be,de];exact dyn.2⟩

theorem unmarked {t i j : ℕ} (low : T^[i] (owner t)=1) (high : T^[j] (9*owner t-1)=1)
    (extra : ℕ→Prop) (y : ℕ) : ¬Mark extra (terminal (point t i j y)) :=
  without_mark (purchased low high y) extra

theorem no_source {t i j : ℕ} (low : T^[i] (owner t)=1) (high : T^[j] (9*owner t-1)=1)
    (y : ℕ) {g : ℕ} (pc : parent g=terminal (point t i j y)) : ¬Source g :=
  absent (purchased low high y) pc
#print axioms rate
#print axioms purchased
#print axioms no_source
end CollatzConjecture.WalletOwnerPositiveWindow
