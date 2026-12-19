import Collatz.Community.Ledger.Row314Common13TicketDatum

namespace CollatzConjecture.Row314Common13TicketData

def Store.Every {a b n : Nat} (s : Store a b n) (p : Entry → Bool) : Prop :=
  ∀ i : Fin n, p (s.readFin i).val = true

theorem Store.every_leaf {a b n : Nat} (rows : Array Entry)
    (hc : rows.size = n ∧ rows.all (Entry.valid a b) = true)
    (p : Entry → Bool) (ok : rows.all p = true) : (Store.leaf rows n hc).Every p := by
  intro i
  have hi : i.val < rows.size := by rw [hc.1]; exact i.isLt
  exact Array.all_eq_true.mp ok i.val hi

theorem Store.every_join {a b n m : Nat} (left : Store a b n) (right : Store a b m)
    (p : Entry → Bool) (hl : left.Every p) (hr : right.Every p) :
    (Store.join n left right).Every p := by
  intro i
  by_cases side : i.val < n
  · simpa only [Store.readFin, dif_pos side] using hl ⟨i.val, side⟩
  · have j : i.val - n < m := by have := i.isLt; omega
    simpa only [Store.readFin, dif_neg side] using hr ⟨i.val - n, j⟩

theorem Store.every_read {a b n : Nat} (s : Store a b n) {p : Entry → Bool}
    (hp : s.Every p) {i : Nat} {e : Entry} (he : s.read i = some e) : p e = true := by
  by_cases h : i < n
  · have eqn : (s.readFin ⟨i, h⟩).val = e := by simpa [Store.read, h] using he
    exact eqn ▸ hp ⟨i, h⟩
  · simp [Store.read, h] at he

end CollatzConjecture.Row314Common13TicketData
