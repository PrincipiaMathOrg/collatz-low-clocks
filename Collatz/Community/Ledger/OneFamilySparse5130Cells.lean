import Collatz.Community.Ledger.OneFamilySparse5130Paths
import Collatz.Community.Ledger.OneFamilySparseTwoSiblings

namespace CollatzConjecture.OneFamilySparse5130
open TriplingOneFamilySparseRequests
open private coeff contact from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private top move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def cells : List (ℕ × ℕ) := [
  (106,10), (107,13), (112,11), (173,11), (216,13), (293,14),
  (420,11), (425,14), (427,13), (467,14), (486,12), (496,9),
  (560,11), (586,12), (602,11), (640,13), (656,14), (672,12),
  (677,14), (685,12), (874,12), (880,10), (932,13), (1190,13),
  (1216,13), (1226,14), (1328,13), (1386,11), (1510,13), (1610,14),
  (1648,12), (1680,12), (1709,14), (1728,11), (1898,13), (1975,13),
  (2022,14), (2054,14), (2138,12), (2155,14), (2240,12), (2473,13),
  (2500,13), (2538,12), (2602,14), (2704,13), (2906,13), (2989,13),
  (3027,12), (3045,13), (3120,12), (3170,14), (3224,14), (3264,14),
  (3288,12), (3499,12), (3524,12), (3744,13), (3749,12), (3978,13),
  (4004,12), (4036,14), (4102,13), (4177,14), (4544,13), (4650,13),
  (4772,13), (4824,14), (4863,13), (4954,14), (5099,14), (5272,13),
  (5280,14), (5533,13), (5610,13), (5621,14), (5844,13), (5869,14),
  (6192,13), (6554,14), (6571,14), (6768,13), (6820,14), (6821,13),
  (6916,13), (7146,14), (7213,14), (7258,13), (7277,13), (7312,14),
  (7424,14), (7754,13), (7853,13), (7898,14), (8119,14), (8147,13),
  (8240,14), (8357,14), (8668,14), (8768,14), (8964,14), (9009,14),
  (9131,14), (9133,14), (9290,14), (9357,14), (9764,14), (10490,14),
  (10688,14), (11007,14), (11430,14), (12356,14), (12740,14), (12912,14),
  (13285,14), (13400,14), (13402,14), (13421,14), (13744,14), (13984,14),
  (14218,14), (14291,14), (14374,14), (14552,14), (14975,14), (14976,14),
  (15133,14), (15268,14), (15307,14), (15433,14), (15444,14), (15664,14),
  (15773,14), (15846,14), (15850,14), (15888,14), (16084,14), (16234,14)]

private def valid (cell : ℕ × ℕ) : Bool :=
  let r := cell.1
  let h := cell.2
  let bs := 80621568*2^h
  let ds := 75497472*2^h
  let bh := 12+h
  let dh := 23+h
  decide (2^bh ∣ bs ∧ 2^dh ∣ ds ∧ 2^bh ∣ 9*bs ∧ 2^dh ∣ 9*ds ∧
    coeff (B r) bs bh = coeff (D r) ds dh ∧
    coeff (9*B r-1) (9*bs) bh = coeff (9*D r-1) (9*ds) dh)

private theorem consCheck {a : ℕ × ℕ} {tail : List (ℕ × ℕ)}
    (ha : valid a = true) (ht : tail.all valid = true) : (a::tail).all valid = true := by
  simp [ha,ht]

private theorem verified : cells.all valid = true := by
  unfold cells
  repeat' apply consCheck (by decide +kernel)
  rfl

theorem census : cells.length = 138 ∧ (cells.map (fun c => 2^(14-c.2))).sum = 336 := by
  decide +kernel

theorem ports {r h : ℕ} (mem : (r,h) ∈ cells) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ) :
    Q P (D (r+2^h*u)) → Q P (B (r+2^h*u)) := by
  have v := List.all_eq_true.mp verified (r,h) mem
  simp only [valid,decide_eq_true_eq] at v
  obtain ⟨db,dd,dub,dud,lower,upper⟩ := v
  have lo := contact db dd lower u
  have hi := contact dub dud upper u
  have bx : B (r+2^h*u) = B r + (80621568*2^h)*u := by unfold B; ring
  have dx : D (r+2^h*u) = D r + (75497472*2^h)*u := by unfold D; ring
  have positiveB : 0 < B r := by unfold B; omega
  have positiveD : 0 < D r := by unfold D; omega
  intro give
  have l : P (B (r+2^h*u)) ↔ P (D (r+2^h*u)) := by
    rw [bx,dx]
    exact move inv lo
  have a : P (9*B (r+2^h*u)-1) ↔ P (9*D (r+2^h*u)-1) := by
    rw [bx,dx,top _ _ positiveB _,top _ _ positiveD _]
    exact move inv hi
  exact l.trans (give.trans a.symm)

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.ports
