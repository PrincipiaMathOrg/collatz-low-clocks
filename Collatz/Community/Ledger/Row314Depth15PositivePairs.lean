import Collatz.Community.Ledger.Row314PositiveSeedBundle
import Collatz.Community.Ledger.Row314SeedMergerDichotomy
import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.Row314Depth15PositivePairs

open Function
open Row314PositiveSeedClockDefect (defect shifted)

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 4096

def lower (v : ℕ) : ℕ := 126768278387294290+184884258895036416*v

def upper (v : ℕ) : ℕ := 9*lower v-1

def arm (upperArm : Bool) (v : ℕ) : ℕ := if upperArm then upper v else lower v

def offset (upperArm : Bool) : ℕ := if upperArm then 2 else 0

structure Transfer where
  buyer : ℕ
  helper : ℕ
  depth : ℕ
  helperDepth : ℕ
  crossed : Bool
  buyerLo : ℕ
  buyerHi : ℕ
  helperLo : ℕ
  helperHi : ℕ
  firstLo : ℕ
  firstHi : ℕ

def Contact (r : Transfer) (left right : Bool) (i j : ℕ) : Prop :=
  i≤32+r.depth ∧ j≤32+r.helperDepth ∧
  (shortcutStep^[i]) (arm left r.buyer)=(shortcutStep^[j]) (arm right r.helper) ∧
  32+r.depth-i=32+r.helperDepth-j ∧
  shortcutOddCount i (arm left r.buyer)+offset left = shortcutOddCount j (arm right r.helper)+offset right

instance (r : Transfer) (left right : Bool) (i j : ℕ) : Decidable (Contact r left right i j) := by
  unfold Contact
  infer_instance

def Valid (r : Transfer) : Prop :=
  r.helperDepth<r.depth ∧ r.helper+2^r.helperDepth<r.buyer+2^r.depth ∧
  Contact r false r.crossed r.buyerLo r.helperLo ∧
  Contact r true (!r.crossed) r.buyerHi r.helperHi ∧
  (shortcutStep^[r.firstLo]) (lower r.buyer)=1 ∧ (shortcutStep^[r.firstHi]) (upper r.buyer)=1 ∧
  defect (lower r.buyer) 0 r.firstLo≠defect (upper r.buyer) 2 r.firstHi

instance (r : Transfer) : Decidable (Valid r) := by unfold Valid; infer_instance

private theorem lower_stride (v p w : ℕ) :
    lower (v+2^p*w)=shifted (lower v) 0 (32+p) (3^16) w := by
  unfold lower shifted
  rw [pow_add,pow_zero,one_mul]
  calc
    _ = 126768278387294290+184884258895036416*v+(2^32*3^16)*(2^p*w) := by
      rw [show (2:ℕ)^32*3^16=184884258895036416 by decide]
      ring
    _ = _ := by ring

private theorem upper_form (v : ℕ) : upper v=1140914505485648609+1663958330055327744*v := by
  unfold upper lower
  omega

private theorem upper_stride (v p w : ℕ) :
    upper (v+2^p*w)=shifted (upper v) 2 (32+p) (3^16) w := by
  rw [upper_form,upper_form]
  unfold shifted
  rw [pow_add]
  calc
    _ = 1140914505485648609+1663958330055327744*v+(2^32*3^2*3^16)*(2^p*w) := by
      rw [show (2:ℕ)^32*3^2*3^16=1663958330055327744 by decide]
      ring
    _ = _ := by ring

private theorem arm_stride (side : Bool) (v p w : ℕ) :
    arm side (v+2^p*w)=shifted (arm side v) (offset side) (32+p) (3^16) w := by
  cases side
  · exact lower_stride v p w
  · exact upper_stride v p w

private theorem shifted_iterate {x offset width scale i : ℕ} (fit : i≤ width) (w : ℕ) :
    (shortcutStep^[i]) (shifted x offset width scale w) =
      (shortcutStep^[i]) x+shortcutSlope i x*(2^(width-i)*(3^offset*(scale*w))) := by
  have pow : (2:ℕ)^width=2^i*2^(width-i) := by rw [← pow_add,Nat.add_sub_of_le fit]
  have form : shifted x offset width scale w=x+2^i*(2^(width-i)*(3^offset*(scale*w))) := by
    unfold shifted
    rw [pow,Nat.mul_assoc]
  rw [form,shortcutIterate_add_pow]

private theorem affine_contact_of_match {x y e f P Q i j scale : ℕ}
    (fitX : i≤ P) (fitY : j≤ Q)
    (meet : (shortcutStep^[i]) x=(shortcutStep^[j]) y) (width : P-i=Q-j)
    (gain : shortcutOddCount i x+e=shortcutOddCount j y+f) (w : ℕ) :
    (shortcutStep^[i]) (shifted x e P scale w)=(shortcutStep^[j]) (shifted y f Q scale w) := by
  rw [shifted_iterate fitX,shifted_iterate fitY,meet,width,
    shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  congr 1
  calc
    _ = 2^(Q-j)*3^(shortcutOddCount i x+e)*(scale*w) := by rw [pow_add]; ring
    _ = 2^(Q-j)*3^(shortcutOddCount j y+f)*(scale*w) := by rw [gain]
    _ = _ := by rw [pow_add]; ring

private theorem checked_contact {r : Transfer} {left right : Bool} {i j : ℕ}
    (cert : Contact r left right i j) (w : ℕ) :
    (shortcutStep^[i]) (arm left (r.buyer+2^r.depth*w)) =
      (shortcutStep^[j]) (arm right (r.helper+2^r.helperDepth*w)) := by
  rw [arm_stride,arm_stride]
  obtain ⟨a,b,c,d,e⟩ := cert
  exact affine_contact_of_match a b c d e w

theorem contacts {r : Transfer} (cert : Valid r) (w : ℕ) :
    (shortcutStep^[r.buyerLo]) (lower (r.buyer+2^r.depth*w)) =
      (shortcutStep^[r.helperLo]) (arm r.crossed (r.helper+2^r.helperDepth*w)) ∧
    (shortcutStep^[r.buyerHi]) (upper (r.buyer+2^r.depth*w)) =
      (shortcutStep^[r.helperHi]) (arm (!r.crossed) (r.helper+2^r.helperDepth*w)) :=
  ⟨checked_contact cert.2.2.1 w,checked_contact cert.2.2.2.1 w⟩

theorem helper_smaller {r : Transfer} (cert : Valid r) {w : ℕ} (positive : 0<w) :
    lower (r.helper+2^r.helperDepth*w)<lower (r.buyer+2^r.depth*w) := by
  have wide : (2:ℕ)^r.helperDepth≤2^r.depth := Nat.pow_le_pow_right (by decide) cert.1.le
  obtain ⟨spread,eq⟩ := Nat.exists_eq_add_of_le wide
  have gain : spread≤ spread*w := Nat.le_mul_of_pos_right _ positive
  have first := cert.2.1
  rw [eq] at first
  unfold lower
  rw [eq,Nat.add_mul]
  omega

theorem helper_original_price {W : ℕ → ℕ} {K : ℕ} (positiveK : 0<K)
    (exactPrice : ∀ v,W (lower v)=K*(2^30*lower v))
    {r : Transfer} (cert : Valid r) {w : ℕ} (positive : 0<w) :
    W (lower (r.helper+2^r.helperDepth*w))<W (lower (r.buyer+2^r.depth*w)) := by
  rw [exactPrice,exactPrice]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (helper_smaller cert positive) (by decide)) positiveK

def phaseBank : List Transfer := [
  ⟨3479,426,226,223,true,239,258,236,255,239,258⟩,
  ⟨1502,564,228,227,false,260,198,259,197,260,198⟩,
  ⟨8107,426,232,229,false,264,245,261,242,264,245⟩,
  ⟨4527,6734,232,230,false,229,264,227,262,217,252⟩,
  ⟨4452,426,233,223,true,246,265,236,255,214,233⟩,
  ⟨798,586,235,233,false,240,267,238,265,232,259⟩,
  ⟨6734,7252,236,235,false,233,268,232,267,227,262⟩,
  ⟨426,50,237,231,false,269,250,263,244,255,236⟩,
  ⟨3557,121,237,232,true,258,269,253,264,258,269⟩,
  ⟨390,121,237,236,true,258,269,257,268,258,269⟩,
  ⟨2488,1631,237,236,true,269,231,268,230,267,229⟩,
  ⟨1626,3170,238,237,true,262,270,261,269,252,260⟩,
  ⟨1999,3170,238,237,false,270,262,269,261,262,254⟩,
  ⟨4840,3170,238,237,true,262,270,261,269,260,268⟩,
  ⟨4484,121,239,232,true,260,271,253,264,252,263⟩,
  ⟨977,50,240,237,false,272,253,269,250,272,253⟩,
  ⟨7252,544,241,236,false,238,273,233,268,232,267⟩,
  ⟨1882,50,241,237,true,254,273,250,269,254,273⟩,
  ⟨3595,1571,242,239,true,225,274,222,271,215,266⟩,
  ⟨1310,1924,242,241,true,274,258,273,257,266,250⟩,
  ⟨564,1898,243,241,false,275,213,273,211,257,195⟩,
  ⟨935,121,243,242,false,275,264,274,263,275,264⟩,
  ⟨5216,50,244,239,true,257,276,252,271,257,276⟩,
  ⟨1283,1080,244,240,false,276,246,272,242,258,228⟩]

def earlyBank : List Transfer := [
  ⟨6298,3150,211,210,false,243,226,242,225,327,238⟩,
  ⟨7708,1925,214,212,false,246,228,244,226,302,294⟩,
  ⟨3479,426,216,213,true,223,248,220,245,239,258⟩,
  ⟨8165,1020,219,216,true,251,224,248,221,386,367⟩,
  ⟨1295,39,220,215,false,245,252,240,247,255,312⟩,
  ⟨3058,188,227,223,true,240,259,236,255,291,280⟩,
  ⟨1502,564,227,226,false,259,197,258,196,260,198⟩,
  ⟨3053,188,230,226,true,240,262,236,258,291,280⟩,
  ⟨8107,426,231,228,false,263,244,260,241,264,245⟩,
  ⟨4527,6734,231,229,false,228,263,226,261,217,252⟩,
  ⟨1882,977,231,230,true,244,263,243,262,254,273⟩,
  ⟨6865,3424,231,230,true,226,263,225,262,297,278⟩,
  ⟨4452,426,232,222,true,245,264,235,254,214,233⟩,
  ⟨6626,106,232,226,false,238,264,232,258,251,278⟩,
  ⟨7158,446,233,229,false,258,265,254,261,270,305⟩,
  ⟨7340,935,233,230,true,261,265,258,262,267,278⟩,
  ⟨3557,121,234,229,true,252,266,247,261,258,269⟩,
  ⟨798,586,234,232,false,239,266,237,264,232,259⟩,
  ⟨3856,1870,234,233,false,248,266,247,265,258,331⟩,
  ⟨6734,7252,235,234,false,232,267,231,266,227,262⟩,
  ⟨426,50,236,230,false,268,249,262,243,255,236⟩,
  ⟨390,121,236,235,true,257,268,256,267,258,269⟩,
  ⟨2488,1631,236,235,true,268,230,267,229,267,229⟩,
  ⟨2237,69,237,232,true,250,269,245,264,308,335⟩]

def bank : List Transfer := phaseBank ++ earlyBank

theorem bank_valid {r : Transfer} (member : r∈bank) : Valid r := by
  have all : bank.all (fun x => decide (Valid x))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)


open Row314SeedMergerDichotomy (InCycle Balanced)

def rayIndex (v : ℕ) : ℕ := 440167633289216+641959232274432*v

private theorem arm_lowers (v : ℕ) : Row314SeedMergerDichotomy.lower (rayIndex v)=lower v := by
  unfold Row314SeedMergerDichotomy.lower rayIndex lower
  ring

private theorem arm_uppers (v : ℕ) : Row314SeedMergerDichotomy.upper (rayIndex v)=upper v := by
  unfold Row314SeedMergerDichotomy.upper upper
  rw [arm_lowers]

private theorem cycle_after_one {x j n : ℕ} (hit : (shortcutStep^[j]) x=1) (fit : j≤n) :
    InCycle ((shortcutStep^[n]) x) := by
  have cycle (d : ℕ) : InCycle ((shortcutStep^[d]) 1) := by
    induction d with
    | zero => exact .inl rfl
    | succ d ih =>
      rw [iterate_succ_apply']
      rcases ih with one | two
      · rw [one]; exact .inr (by decide)
      · rw [two]; exact .inl (by decide)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [Nat.add_comm j d,iterate_add_apply,hit]
  exact cycle d

private theorem no_direct_of_ready_width {r : Transfer} (mem : r∈bank) {n w k : ℕ}
    (readyFit : max r.firstLo r.firstHi≤ n+32) (positive : 0<w) (fit : k≤ n+32) :
    (shortcutStep^[k]) (lower (r.buyer+2^n*w)) ≠
      (shortcutStep^[k]) (upper (r.buyer+2^n*w)) := by
  let a := rayIndex r.buyer
  let j := max r.firstLo r.firstHi
  have checked := bank_valid mem
  have firstL : (shortcutStep^[r.firstLo]) (Row314SeedMergerDichotomy.lower a)=1 := by
    rw [arm_lowers]
    exact checked.2.2.2.2.1
  have firstU : (shortcutStep^[r.firstHi]) (Row314SeedMergerDichotomy.upper a)=1 := by
    rw [arm_uppers]
    exact checked.2.2.2.2.2.1
  have lo := cycle_after_one firstL (le_max_left _ r.firstHi)
  have hi := cycle_after_one firstU (le_max_right r.firstLo _)
  have clock : j≤ (n+27)+5 := by dsimp [j]; omega
  have no : ¬Balanced a j := by
    intro bal
    have pair := (Row314PositiveSeedClockDefect.balanced_clock_iff_equal_defects firstL firstU).mp ⟨j,bal⟩
    rw [arm_lowers,arm_uppers] at pair
    exact checked.2.2.2.2.2.2 pair
  have shape : rayIndex (r.buyer+2^n*w)=a+2^(n+27)*(4782969*w) := by
    dsimp [rayIndex,a]
    rw [pow_add]
    calc
      _ = 440167633289216+641959232274432*r.buyer+(2^27*4782969)*(2^n*w) := by
        rw [show (2:ℕ)^27*4782969=641959232274432 by decide]
        ring
      _ = _ := by ring
  have miss := Row314SeedMergerDichotomy.no_direct_through_width clock lo hi no
    (show 0<4782969*w by positivity) (show k≤ (n+27)+5 by omega)
  rw [← shape] at miss
  simpa only [Row314SeedMergerDichotomy.Direct,arm_lowers,arm_uppers] using miss

/-- Each phase-one packet excludes all direct mergers through its own width. -/
theorem phase_bank_no_direct_through_width {r : Transfer} (mem : r∈phaseBank) {w k : ℕ}
    (positive : 0<w) (fit : k≤ 32+r.depth) :
    (shortcutStep^[k]) (lower (r.buyer+2^r.depth*w)) ≠
      (shortcutStep^[k]) (upper (r.buyer+2^r.depth*w)) := by
  have caps : phaseBank.all (fun x => decide (max x.firstLo x.firstHi≤ x.depth+32))=true := by
    decide +kernel
  have ready := of_decide_eq_true (List.all_eq_true.mp caps r mem)
  exact no_direct_of_ready_width (List.mem_append_left _ mem) ready positive (by omega)

/-- Every packet, including the earlier asynchronous contacts, has cofinal
subcylinders avoiding an arbitrarily prescribed direct search horizon. -/
theorem bank_cofinal_no_direct {r : Transfer} (mem : r∈bank) (bound w : ℕ) :
    ∀ k≤ bound,
    (shortcutStep^[k]) (lower (r.buyer+2^(r.depth+max r.firstLo r.firstHi+bound)*(w+1))) ≠
      (shortcutStep^[k]) (upper (r.buyer+2^(r.depth+max r.firstLo r.firstHi+bound)*(w+1))) := by
  intro k fit
  exact no_direct_of_ready_width mem (by omega) (by omega) (by omega)

#print axioms bank_valid
#print axioms contacts
#print axioms helper_smaller
#print axioms helper_original_price
#print axioms phase_bank_no_direct_through_width
#print axioms bank_cofinal_no_direct
end CollatzConjecture.Row314Depth15PositivePairs
