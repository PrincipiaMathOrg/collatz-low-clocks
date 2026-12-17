import Collatz.Community.Ledger.TriplingChargedClassRank

namespace CollatzConjecture.TriplingClockTwo235Chunk67
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe gSafe_sound prices rank)

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def marks : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
   (288,262),(288,136),(576,172),(576,280),(576,568)]

private theorem join {l r : NCover} {a s : ℕ}
    (hl : gSafe marks 38 38 l a (2*s) = true)
    (hr : gSafe marks 38 38 r (a+s) (2*s) = true) :
    gSafe marks 38 38 (.two l r) a s = true :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private def treeL : NCover := (
  .two (
  .two (
  .two (
  .two (
  .two (
  .two (
  .word [2,2,2,2,2,2,2,1,2,1,1,2,5]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,1,1,2,2,1,2,1,1,3]) (
  .word [2,2,2,2,2,2,2,1,2,1,1,2,5]))) (
  .fork [2,2,2,2,2,2,2,1,2,1,1,3,0,1,2,2,2,1,1,3,0,3,3,0,3] [] [2,2,1,1,3,0,3,0,0,0,3,3,0,3,3,0,3,5])) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,2,1,1,1,1,3])) (
  .word [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,1,2,1,1,3,0,0,0,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,2,1,2,1])) (
  .word [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,3,0,3,3,0,4,2,1,1,1,2,1,1,1,1,3,0,0,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,2,1,1])) (
  .word [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,1,1,3,0,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,0,0,3,3,0,3,3,0,3,5]))

private theorem treeL_checked : gSafe marks 38 38 treeL 2175 82944 = true := by decide +kernel

private def treeRLL : NCover := (
  .word [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,2,1,1,3,0,3,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,1])

private theorem treeRLL_checked : gSafe marks 38 38 treeRLL 43647 331776 = true := by decide +kernel

private def treeRLRLLL : NCover := (
  .two (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,1,1]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,2,2,1,1,2,1,1,2,1,1,1,1,3]) (
  .two (
  .two (
  .two (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,1,2,1,2,1,2,0,0,3,0,4,2,1,2,0,0,3,3,3,0,0,3,3,0,3,3,3,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1,1]) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,1,2,1,2,1,1])) (
  .word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,2,2,1,1,2,1,1,2,1,1,1,2,1,1,3])) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,1,2,1,1]))))

private theorem treeRLRLLL_checked : gSafe marks 38 38 treeRLRLLL 209535 2654208 = true := by decide +kernel

private def treeRLRLLRL : NCover := (
  .two (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,2,1,1,3]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,2,1,1,1,1]) (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,2,1,1,1,2,0,0,3,3,0,0,0,3,0,0,3,5,1,2,2,2,2,1,1,1,1])))

private theorem treeRLRLLRL_checked : gSafe marks 38 38 treeRLRLLRL 1536639 5308416 = true := by decide +kernel

private def treeRLRLLRR : NCover := (
  .two (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,3,0,3,0,4,2,1,2,1,2,1,1,2,2,1,1,3,0,3,0,0,3,3,3,0,3,0,3,3,0,4,2,1,1,1,2,1,2,2,1,1,1,1,1,1,3]) (
  .two (
  .two (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,2,1,2,2,1,2,0,0,3,5,1,3]) (
  .word [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,2,2,2,1,1,2,1,1,2,1,1,3,0,0,0,3,0,3,3,0,3,0,0,0,3,0,3,3,3,3,0,0,0,3,5,1,2,5])) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,2,1,2,2,1,1,2,0,0,0,0,3,0,0,0,3,3,0,3,3,3,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1,1]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,2,1,2,2,1,1,1,1]) (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,2,1,2,2,1,1,1,2,0,0,3,0,0,3,0,0,0,3,0,0,0,3,3,3,0,3,5,1,2,1,1,2,2,2,2,2,1,2,1,1,1,1,3,3])))) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,2,2,1,1,3,0,3,3,3])))

private theorem treeRLRLLRR_checked : gSafe marks 38 38 treeRLRLLRR 4190847 5308416 = true := by decide +kernel

private def treeRLRLLR : NCover := .two treeRLRLLRL treeRLRLLRR

private theorem treeRLRLLR_checked : gSafe marks 38 38 treeRLRLLR 1536639 2654208 = true := join treeRLRLLRL_checked treeRLRLLRR_checked

private def treeRLRLL : NCover := .two treeRLRLLL treeRLRLLR

private theorem treeRLRLL_checked : gSafe marks 38 38 treeRLRLL 209535 1327104 = true := join treeRLRLLL_checked treeRLRLLR_checked

private def treeRLRLR : NCover := (
  .two (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,1,1]) (
  .two (
  .two (
  .two (
  .two (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,1,2,2,1,1,1,1]) (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,1,2,5])) (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,1,2,5])) (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,1,2,2,1,2,0,0,3,3,3,0,0,3,0,0,3,5,1,2,2,2,2,1,2,1,2,2,1,0,3,3,0,3,0,3,3,0,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1])) (
  .two (
  .two (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,1,2,2,2,1,1,3,0,3,3]) (
  .word [2,2,2,2,2,2,2,1,2,2,1,2,1,1,2,2,2,1,1,3,0,3,3,3,0,0,0,3,0,0,3,3,3,0,3,3,0,3,3,0,3,0,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,2,1,2,1,1,2,5,1])) (
  .word [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,2,1,2,1,1,2,2,1,1,3,0,3,3,0,3,0,3,0,0,0,3,0,3,3,3,3,0,0,0,3,5,1,2,5]))) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,1,2,1])))

private theorem treeRLRLR_checked : gSafe marks 38 38 treeRLRLR 873087 1327104 = true := by decide +kernel

private def treeRLRL : NCover := .two treeRLRLL treeRLRLR

private theorem treeRLRL_checked : gSafe marks 38 38 treeRLRL 209535 663552 = true := join treeRLRLL_checked treeRLRLR_checked

private def treeRLRR : NCover := (.word [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,1,1,1])

private theorem treeRLRR_checked : gSafe marks 38 38 treeRLRR 541311 663552 = true := by decide +kernel

private def treeRLR : NCover := .two treeRLRL treeRLRR

private theorem treeRLR_checked : gSafe marks 38 38 treeRLR 209535 331776 = true := join treeRLRL_checked treeRLRR_checked

private def treeRL : NCover := .two treeRLL treeRLR

private theorem treeRL_checked : gSafe marks 38 38 treeRL 43647 165888 = true := join treeRLL_checked treeRLR_checked

private def treeRRL : NCover := (
  .two (
  .two (
  .word [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,2,1,1,1,1,3]) (
  .two (
  .word [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,3,0,3,3,0,4,2,1,1,1,2,1,2,1,1,2,1,1,3,0,0,0,3,3,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,1]) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,1,1,2,1,1]))) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,1,1,1]))

private theorem treeRRL_checked : gSafe marks 38 38 treeRRL 126591 331776 = true := by decide +kernel

private def treeRRRL : NCover := (
  .two (
  .two (
  .two (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,1,1,3]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,0,0,3,0,0,3,0,3,0,5,2,2,1,2,1,1,1,2,1,2,1,1]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,1,2,1,1,3]) (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,0,0,3,0,0,3,0,3,0,5,2,2,1,2,1,1,1,2,1,2,1,2,1,1]) (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,0,0,3,0,0,3,0,3,0,5,2,2,1,2,1,1,1,2,1,2,1,2,1,2,0,0,3,0,0,3,0,3,3,3,3,0,3,0,5,2,2,1,2,2,1,2,2,1,1]))))) (
  .fork [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3] [3] [2,2,1,1,3,0,3,2,1,2,2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3,3,3,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,2,3,0,0,3,0,0,3,0,3,0,5,2,2,1,2,1,1,1,2,1,1])) (
  .two (
  .word [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,1,2,1,1]) (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,1,1,1,1]))) (
  .word [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,2,2,2,1,1,3,0,3,3,3,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,1]))

private theorem treeRRRL_checked : gSafe marks 38 38 treeRRRL 292479 663552 = true := by decide +kernel

private def treeRRRR : NCover := (
  .two (
  .two (
  .two (
  .two (
  .two (
  .two (
  .two (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,2,1,1,2,1,1,1,2,0,0,3,0,4,3,0,0,3,0,3,0,0,3,3,3,0,3,5,1,2,1,1,2,2,2,1,2,1,1,2,1,1,1]) (
  .word [2,2,2,2,2,2,2,1,2,2,2,1,2,1,1,2,1,1,1,1])) (
  .word [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,2,1,2,1,2,1,1,3])) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,2,1,2,1,1])) (
  .word [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,2,1,2,1,1,3])) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,2,1,1])) (
  .two (
  .word [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,1,1,1,2,2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,1]) (
  .word [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,2,1,1,1]))) (
  .word [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,1,3]))

private theorem treeRRRR_checked : gSafe marks 38 38 treeRRRR 624255 663552 = true := by decide +kernel

private def treeRRR : NCover := .two treeRRRL treeRRRR

private theorem treeRRR_checked : gSafe marks 38 38 treeRRR 292479 331776 = true := join treeRRRL_checked treeRRRR_checked

private def treeRR : NCover := .two treeRRL treeRRR

private theorem treeRR_checked : gSafe marks 38 38 treeRR 126591 165888 = true := join treeRRL_checked treeRRR_checked

private def treeR : NCover := .two treeRL treeRR

private theorem treeR_checked : gSafe marks 38 38 treeR 43647 82944 = true := join treeRL_checked treeRR_checked

def tree : NCover := .two treeL treeR

theorem tree_checked : gSafe marks 38 38 tree 2175 41472 = true := join treeL_checked treeR_checked


theorem descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B k : ℕ} (below : TriplingAgreementBelowWith (rank marks) P B)
    (budget : 38*(2175+41472*k) ≤ rank marks B) :
    ∃ y, 0<y ∧ y<2175+41472*k ∧ (P (2175+41472*k) ↔ P y) := by
  obtain ⟨y, hy, hlt, heq⟩ := gSafe_sound hp (prices marks) below tree 2175 41472 k
    tree_checked budget
  exact ⟨y, hy, by omega, heq⟩

#print axioms tree_checked
#print axioms descent

end CollatzConjecture.TriplingClockTwo235Chunk67
