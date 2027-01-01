import Collatz.Ledger.PowerRayTable
import Collatz.Ledger.OddMergerObstruction

/-!
# Eight-step evaluation of the affine path checker

A packed integer contains one pair for each residue and each clock
from zero to eight. The kernel verifies every entry. The final
equivalence holds for arbitrary forms, trees and specifications.
-/
namespace CollatzConjecture.PowerRayFast
open ThreeHeightSixGateCertificates (Form endpoint upper)
open PowerRayTable (Spec check allowed)
open PowerHalfTable (Tree child path)
open AffineHelperChain (Chain Hop chainOK)
set_option maxHeartbeats 420000000
set_option maxRecDepth 70000
set_option exponentiation.threshold 16384

def cells : ℕ := 0xcd0e68111688a16c8b605b22d816c8b3c1e60f207983b81e60f207983b01e60ec02881400a205007983a41e60e900d80680a2050445a00c0a204c02881300a204c16c8a8803601a16c8a7003601a16c8a540a204a02881280a204a004802001200816c8a1c03601a16c89f85b227e028811c0a204707983440a204700d805c0a204707983381e60ce004802001200807983281e60ca028810c01200816c89445b225100d80580360160288104036016028810003601607982f8012007004801c01200707982f01e60bc02880f801200844599a01e60b607982d81e60b607982cc03601402880ec03601407982bc1e60af00d805003601400d804c03601300d804c036014079829c0a203802880e00a2038079829000600244596c400600216c877c1e60a107982841e60a102880d40a2035079826c006002445955c1e609807982601e609816c86f403601102880c403601100d804003601000d804403601102880bc0a202f02880bc03601107982241e60890048014012005079821801200516c862c01200502880ac0a202c02880b00a202c00d803803600e07981f400600244591145b216c07981e41e607907981d80a202816c85780a202802880980a202600d803403600d02880940a2025004801003600d16c84fc1e606b07981ac1e606b079819c01200407981940120044458de803600b00d802c03600b00d802c03600b0798178012004079816c1e605b00d802803600a16c841c03600a028807403600a02880700a201c001800400600116c83c85b20f2079814000600107981301e604c02880680a201a00d80200a201a079811c0a201a16c833803600800d802003600802880580a201600d801c00600116c82d85b20b602880500a2014028804c0a201407980e00a201416c82845b20a1004800801200202880440a2011028804401200216c822403600500d8014036005028803801200216c81e401200207980980a200d02880340a200d00d8010036004028802c01200216c816c0a200a02880280a200a44583c8012001079806801200102880200a2008004800401200107980501e601400d800801200102880140a200500d800803600202880100360020798028036002079802003600100d800403600102880080a20020288004002000445a2285b22d807983c81e60f207983b00a205007983a40a205002881300a204c00d806803601a02881280a204a004802003601a16c89f80a2047028811c0a20470798338012008079832801200816c894403601600d8058036016004801c01200707982f001200807982d81e60b600d805003601407982bc03601400d804c03601402880e00a2038001800800600207982841e60a102880d400600207982601e609800d804403601100d804003601102880bc0360110798224012005004801401200502880b00a202c00d803800600216c85b01e607902880a00a2028028809803600d028809403600d07981ac1e606b004801001200400d802c03600b00d802c012004079816c03600a00d802803600a028807000600116c83c800600107981300a201a02880680a201a00d8020036008028805800600116c82d80a201402880500a201416c8284012002028804401200200d8014036005004800801200202880340a200d00d801001200202880280a200a004800401200102880200120010798050012001028801403600200d800803600200d8004036001028800800200016c8b601e60f202881400a2050028813003601a028812803601a028811c0a2047004802001200800d8058036016004801c01200807982d803601400d805003601402880e00060020798284006002079826003601100d8044036011004801401200502880b000600207981e40a202800d803403600d07981ac01200400d802c01200400d802803600a001800400600102880680a201a00d802000600102880500a2014004800801200200d801401200202880340120020288028012001004800401200100d800803600200d800400200007983c80a205000d806803601a028811c01200800d805801200800d8050036014001800800600200d8044036011004801400600202880a003600d004801001200400d8028006001028806800600102880500120020048008012002004800401200100d8008002000028814003601a004802001200800d805000600200d804400600200d803401200400180040060010048008012002004800400200000d80680120080018008006002004801000600100480080020000048020006002001800400200000180080020000008000000000

def entry (k r : ℕ) : ℕ × ℕ :=
  let w:=cells >>> (26*(2^k+r))
  (w%8192,(w/8192)%8192)

private theorem checked :
    ((List.range 9).all fun k => (List.range (2^k)).all fun r =>
      decide (entry k r=(shortcutStep^[k] r,shortcutSlope k r)))=true := by decide +kernel

theorem exact_entry {k r : ℕ} (small : k < 9) (p : r < 2^k) :
    entry k r=(shortcutStep^[k] r,shortcutSlope k r) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked k
    (List.mem_range.mpr small)) r (List.mem_range.mpr p))

theorem slope (k r t : ℕ) :
    shortcutSlope k (r+2^k*t)=shortcutSlope k r := by
  have h:=shortcutIterate_add_pow k (r+2^k*t) 1
  rw [show r+2^k*t+2^k*1=r+2^k*(t+1) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,Nat.mul_one,
    Nat.mul_succ] at h
  omega

def block (k a : ℕ) : ℕ × ℕ :=
  let w:=entry k (a%2^k)
  (w.1+w.2*(a/2^k),w.2)

theorem block_eq {k : ℕ} (a : ℕ) (small : k < 9) :
    block k a=(shortcutStep^[k] a,shortcutSlope k a) := by
  unfold block
  rw [exact_entry small (Nat.mod_lt a (by positivity))]
  dsimp only
  rw [←shortcutIterate_add_pow]
  have e:=slope k (a%2^k) (a/2^k)
  rw [Nat.mod_add_div] at e ⊢
  rw [e]

def evalBlocks (r : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,a => block r a
  | n+1,a =>
    let b:=block 8 a
    let c:=evalBlocks r n b.1
    (c.1,b.2*c.2)

theorem eval_eq {r : ℕ} (p : r < 8) (n a : ℕ) :
    evalBlocks r n a=(shortcutStep^[8*n+r] a,shortcutSlope (8*n+r) a) := by
  induction n generalizing a with
  | zero => rw [evalBlocks,Nat.mul_zero,Nat.zero_add,block_eq a (by omega)]
  | succ n ih =>
    rw [evalBlocks,block_eq a (by decide)]
    dsimp only
    rw [ih]
    dsimp only
    rw [show 8*(n+1)+r=8+(8*n+r) by omega,shortcutSlope_add 8 (8*n+r) a]
    rw [Nat.add_comm 8 (8*n+r),show shortcutStep^[8*n+r+8] a=
      shortcutStep^[8*n+r] (shortcutStep^[8] a) from Function.iterate_add_apply _ _ _ _]

def fast (f : Form) (k : ℕ) : Form :=
  let b:=evalBlocks (k%8) (k/8) f.constant
  ⟨b.1,b.2*(f.slope/2^k)⟩

theorem fast_eq (f : Form) (k : ℕ) : fast f k=endpoint f k := by
  unfold fast endpoint
  rw [eval_eq (by omega),show 8*(k/8)+k%8=k by omega]

def start (h : Hop) := fast (if h.backwards then upper h.form else h.form) h.inClock
def finish (h : Hop) := fast (if h.backwards then h.form else upper h.form) h.outClock

def follow : Form → List Hop → Form → Bool
  | x,[],y => decide (x=y)
  | x,h::hs,y => decide (x=start h) && follow (finish h) hs y

theorem follow_eq (x : Form) (p : List Hop) (y : Form) : follow x p y=chainOK x p y := by
  induction p generalizing x with
  | nil => rfl
  | cons h t ih =>
    rw [follow,chainOK,ih]
    have s : start h=h.entry := fast_eq _ _
    have f : finish h=h.exit := fast_eq _ _
    rw [s,f]

def quick (s : Spec) (f : Form) : Tree → Bool
  | .done n r =>
    let p:=path f n r
    decide (0<f.constant ∧ 2^s.clock ∣ f.slope) &&
      p.all (fun h => decide h.Valid) &&
      follow (fast f s.clock) p (fast (upper f) s.clock) &&
      p.all (fun h => decide (allowed s f h.form))
  | .split a b c => quick s (child f 0) a && quick s (child f 1) b && quick s (child f 2) c

theorem equiv (s : Spec) (f : Form) (t : Tree) : quick s f t=check s f t := by
  induction t generalizing f with
  | done n r =>
    rw [quick,check,follow_eq,fast_eq,fast_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Chain.Valid]
    tauto
  | split a b c l m r =>
    rw [quick,check,l,m,r]

theorem verified {s : Spec} {f : Form} {t : Tree} (ok : quick s f t=true) : check s f t=true :=
  (equiv s f t).symm.trans ok

#print axioms exact_entry
#print axioms slope
#print axioms block_eq
#print axioms eval_eq
#print axioms fast_eq
#print axioms follow_eq
#print axioms equiv
#print axioms verified
end CollatzConjecture.PowerRayFast
