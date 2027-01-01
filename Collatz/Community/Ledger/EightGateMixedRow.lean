import Collatz.Community.Ledger.TriplingProfile214Core

namespace CollatzConjecture.EightGateMixedRow
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000

def source (q : ℕ) := 298+3456*q
def gates : List Form := [(1342,15552), (2683,31104), (3574,41472), (28594,331776), (50878,589824), (101899,1179648), (101908,1179648), (407764,4718592)]
private def allowed (f : Form) := gates.contains f
private def left := TriplingProfile214.unpack 1000 0x50b8514bb076cd4bd9bcf44ec09ef171939cbb152a524ea707f7db525ebb0b0d537ebe9732bca5838d
private def right := TriplingProfile214.unpack 1000 0x2863c3c189aac84d56cafb695ae061774e05ab5
private def result : Form := (257570,2985984)

/-- Exact replay of the existing seven-row certificate's k=2 mod 24
leaf. It requires only the eight listed affine positive callbacks. -/
theorem cover {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (q : ℕ)
    (pay : ∀ f∈gates, P (value f q) ↔ P (9*value f q-1)) :
    P (source q) ↔ P (9*source q-1) := by
  have use_gate : ∀ f : Form, 0<value f q → value f q%9=1 → allowed f=true →
      (P (value f q) ↔ P (9*value f q-1)) := by
    intro f _ _ good
    exact pay f (List.contains_iff_mem.mp good)
  have low:=walk_label (k:=q) inv use_gate left (149,1728) result (by decide +kernel)
  have high:=walk_label (k:=q) inv use_gate right (3017,34992) result (by decide +kernel)
  have eq : source q=10+144*(2+24*q) := by unfold source;omega
  rw [eq]
  apply (TriplingProfile214.target_iff inv (2+24*q)).mpr
  convert low.trans high.symm using 2 <;> unfold value <;> omega

theorem bounds (q : ℕ) {f : Form} (mem : f∈gates) :
    let n:=value f q
    0<n ∧ n%9=1 ∧ (((n%144=46 ∨ n%288=118) ∧ n≤171*source q) ∨
      ((n%288=244 ∨ n%144=91 ∨ n%288=82) ∧ n≤1369*source q)) := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h <;> subst f <;> unfold value source <;> dsimp <;> omega

#print axioms cover
#print axioms bounds
end CollatzConjecture.EightGateMixedRow
