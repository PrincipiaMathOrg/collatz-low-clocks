import Collatz.Community.Ledger.WalletZeroTable0
import Collatz.Community.Ledger.WalletZeroTable1
import Collatz.Community.Ledger.WalletZeroTable2
import Collatz.Community.Ledger.WalletZeroTable3
import Collatz.Community.Ledger.WalletZeroTable4
import Collatz.Community.Ledger.WalletZeroTable5
namespace CollatzConjecture.WalletZeroBookExact
open RayPacked WalletPivotBook WalletPivotData RayPackedForms
open RayComponentCore (verify link)
open NativeUpperPathAPI (Form)
set_option maxRecDepth 65000
theorem audit_all : All :=by
  have p0 : batch0.all audit=true :=by
    simp only [batch0,List.all_append,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,Bool.and_self]
  have p1 : batch1.all audit=true :=by
    simp only [batch1,List.all_append,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,c96,c97,c98,c99,c100,c101,c102,c103,c104,c105,c106,c107,Bool.and_self]
  have p2 : batch2.all audit=true :=by
    simp only [batch2,List.all_append,c108,c109,c110,c111,c112,c113,c114,c115,c116,c117,c118,c119,c120,c121,c122,c123,c124,c125,c126,c127,c128,c129,c130,c131,c132,c133,c134,c135,c136,c137,c138,c139,c140,c141,c142,c143,c144,c145,c146,c147,c148,c149,c150,c151,c152,c153,c154,c155,c156,c157,c158,c159,c160,Bool.and_self]
  simp only [All,List.all_append,p0,p1,p2,Bool.and_self]
theorem mandatory {H : List Form} (inside : ∀ f∈H,f∈forms) (n : ℕ) (ok : verify n (link buyer) (H.map link)=true) :
    (∃ f∈H,mark lower f=true) ∧ (∃ f∈H,mark upper f=true) :=both audit_all inside n ok
theorem mandatory_exact {H : List Form} (inside : ∀ f∈H,f∈forms) (n : ℕ)
    (ok : WalletPersistentCut.All WalletCutBuyer.step (WalletPersistentCut.Joined (WalletCutBuyer.Edges (H.map link)) id (link buyer).1 (link buyer).2) n id) :
    (∃ f∈H,mark lower f=true) ∧ (∃ f∈H,mark upper f=true) :=both_exact audit_all inside n ok
#print axioms audit_all
#print axioms mandatory
#print axioms mandatory_exact
end CollatzConjecture.WalletZeroBookExact
