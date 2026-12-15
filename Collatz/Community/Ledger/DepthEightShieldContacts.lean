import Collatz.Community.Ledger.Original54HeightOneBook
namespace CollatzConjecture.DepthEightShieldContacts
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000


namespace A
def v (q : ℕ) := 6927879068392962654457+96932598327560852471808*q
def k (q : ℕ) := 77063352063880459214+1078244997875852378112*q
def b (q : ℕ) := 97533304955848706194+1364653825436625666048*q
def c (q : ℕ) := 1968374122378152167416114+27540841328095770886275072*q
def origin (q : ℕ) := 244+288*k q

theorem shape (q : ℕ) :
    2048*(origin q+12)=6561*v q+70247 ∧ (56+72*k q)%16=8 ∧
    v q%9=7 ∧ (k q)%2=0 ∧ 0<b q ∧ b q%576=82 ∧ 3*b q<origin q ∧
    0<c q ∧ c q%2304=2098 ∧ c q%9437184≠6010930 ∧
    c q%3057647616=6913073458%3057647616 ∧ b q<c q ∧ c q<2^30*b q := by
  unfold origin v k b c
  omega

theorem direct (q : ℕ) :
    b q=5086988434+4831838208*(20185548595+282429536481*q) := by unfold b;omega

theorem heads (q : ℕ) : shortcutStep^[22] (81*v q-1)=b q ∧
    shortcutStep^[22] (v q-1)=9*b q-1 := by
  have hi:=lift (by decide +kernel : pair 22 0 561158204539829975011016 97533304955848706194 7851540464532429050216448 1364653825436625666048) q
  have lo:=lift (by decide +kernel : pair 22 0 6927879068392962654456 877799744602638355745 96932598327560852471808 12281884428929630994432) q
  rw [show 81*v q-1=561158204539829975011016+7851540464532429050216448*q by unfold v;omega,
      show v q-1=6927879068392962654456+96932598327560852471808*q by unfold v;omega,
      show 9*b q-1=877799744602638355745+12281884428929630994432*q by unfold b;omega]
  exact ⟨hi,lo⟩

theorem floor (q : ℕ) : shortcutStep^[46] (c q)=b q ∧
    shortcutStep^[46] (9*c q-1)=9*b q-1 := by
  have lo:=lift (by decide +kernel : pair 46 0 1968374122378152167416114 97533304955848706194 27540841328095770886275072 1364653825436625666048) q
  have hi:=lift (by decide +kernel : pair 46 0 17715367101403369506745025 877799744602638355745 247867571952861937976475648 12281884428929630994432) q
  rw [show 9*c q-1=17715367101403369506745025+247867571952861937976475648*q by unfold c;omega,
      show 9*b q-1=877799744602638355745+12281884428929630994432*q by unfold b;omega]
  exact ⟨lo,hi⟩

#print axioms shape
#print axioms heads
#print axioms floor
end A

namespace B
def v (q : ℕ) := 15720887436593076895993+2617180154844143016738816*q
def k (q : ℕ) := 174873763142034195818+29112614942648014209024*q
def b (q : ℕ) := 663973819429911087250+110536959860366678949888*q
def c (q : ℕ) := 3350006658479504587571506+557702036893939360447070208*q
def origin (q : ℕ) := 244+288*k q

theorem shape (q : ℕ) :
    2048*(origin q+12)=6561*v q+70247 ∧ (56+72*k q)%16=8 ∧
    v q%9=7 ∧ (k q)%2=0 ∧ 0<b q ∧ b q%576=82 ∧ 3*b q<origin q ∧
    0<c q ∧ c q%2304=2098 ∧ c q%9437184≠6010930 ∧
    c q%123834728448=351164514610%123834728448 ∧ b q<c q ∧ c q<2^30*b q := by
  unfold origin v k b c
  omega

theorem direct (q : ℕ) :
    b q=5086988434+4831838208*(137416401552+22876792454961*q) := by unfold b;omega

theorem heads (q : ℕ) : shortcutStep^[22] (81*v q-1)=b q ∧
    shortcutStep^[22] (v q-1)=9*b q-1 := by
  have hi:=lift (by decide +kernel : pair 22 0 1273391882364039228575432 663973819429911087250 211991592542375584355844096 110536959860366678949888) q
  have lo:=lift (by decide +kernel : pair 22 0 15720887436593076895992 5975764374869199785249 2617180154844143016738816 994832638743300110548992) q
  rw [show 81*v q-1=1273391882364039228575432+211991592542375584355844096*q by unfold v;omega,
      show v q-1=15720887436593076895992+2617180154844143016738816*q by unfold v;omega,
      show 9*b q-1=5975764374869199785249+994832638743300110548992*q by unfold b;omega]
  exact ⟨hi,lo⟩

theorem floor (q : ℕ) : shortcutStep^[44] (c q)=b q ∧
    shortcutStep^[44] (9*c q-1)=9*b q-1 := by
  have lo:=lift (by decide +kernel : pair 44 0 3350006658479504587571506 663973819429911087250 557702036893939360447070208 110536959860366678949888) q
  have hi:=lift (by decide +kernel : pair 44 0 30150059926315541288143553 5975764374869199785249 5019318332045454244023631872 994832638743300110548992) q
  rw [show 9*c q-1=30150059926315541288143553+5019318332045454244023631872*q by unfold c;omega,
      show 9*b q-1=5975764374869199785249+994832638743300110548992*q by unfold b;omega]
  exact ⟨lo,hi⟩

#print axioms shape
#print axioms heads
#print axioms floor
end B
end CollatzConjecture.DepthEightShieldContacts
