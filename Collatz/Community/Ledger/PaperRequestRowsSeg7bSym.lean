import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsSeg7aSym

/- Segment Seg7b (450 via 452 chunk segment drop2) (lean-d, lean-5833f2eb395c).  v9 chunk-symbolic:
private-decoder length by generic length_of_rec (rfl recursion),
lengths are chunk-count sums, decide only over segment chunks. -/

namespace CollatzConjecture.PaperRequestRows

open TriplingMersenneSupport (paperRequests)

private theorem length_of_rec {F : ℕ → ℕ → ℕ → List Ray}
    (h0 : ∀ prev bits, F 0 prev bits = [])
    (hsucc : ∀ k prev bits, ∃ head prev' bits',
      F (k + 1) prev bits = head :: F k prev' bits')
    {count prev bits : ℕ} :
    (F count prev bits).length = count := by
  induction count generalizing prev bits with
  | zero => rw [h0]; rfl
  | succ k ih =>
      obtain ⟨head, prev', bits', h⟩ := hsucc k prev bits
      rw [h, List.length_cons, ih]

private theorem flatMap_length_eq_sum_fst {β : Type*}
    (f : (ℕ × ℕ × String) → List β) :
    ∀ (l : List (ℕ × ℕ × String)),
      (∀ r ∈ l, (f r).length = r.1) →
      (l.flatMap f).length = (l.map Prod.fst).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons r l ih =>
      intro h
      have hr : (f r).length = r.1 := h r (by simp)
      have hl : ∀ s ∈ l, (f s).length = s.1 :=
        fun s hs => h s (List.mem_cons_of_mem r hs)
      simp [List.flatMap_cons, List.length_append, hr, ih hl]

private theorem drop_eq_nil_of_length_le {β : Type*} :
    ∀ (n : ℕ) (l : List β), l.length ≤ n → l.drop n = [] := by
  intro n
  induction n with
  | zero => intro l h; simp at h; simp [h]
  | succ n ih =>
      intro l h
      cases l with
      | nil => rfl
      | cons a l => exact ih l (by simpa using h)

private theorem segment_eq {β : Type*} (init : List β)
    (f : (ℕ × ℕ × String) → List β) (l : List (ℕ × ℕ × String))
    {a b c d e : ℕ}
    (hinit : init.length = a)
    (hlen : ∀ r ∈ l, (f r).length = r.1)
    (hpre_sum : ((l.take b).map Prod.fst).sum = c)
    (hseg_sum : (((l.drop b).take d).map Prod.fst).sum = e) :
    ((init ++ l.flatMap f).drop (a + c)).take e =
      ((l.drop b).take d).flatMap f := by
  have hpre : ((l.take b).flatMap f).length = c := by
    rw [flatMap_length_eq_sum_fst f (l.take b)
      (fun r hr => hlen r (List.mem_of_mem_take hr)), hpre_sum]
  have hseg : (((l.drop b).take d).flatMap f).length = e := by
    rw [flatMap_length_eq_sum_fst f ((l.drop b).take d)
      (fun r hr => hlen r
        (List.mem_of_mem_drop (List.mem_of_mem_take hr))), hseg_sum]
  conv_lhs => rw [← List.take_append_drop b l]
  rw [List.flatMap_append, List.drop_append, hinit, List.drop_append, hpre]
  have h1 : List.drop (a + c) init = [] :=
    drop_eq_nil_of_length_le _ _ (by rw [hinit]; omega)
  have h2 : List.drop (a + c - a) ((l.take b).flatMap f) = [] :=
    drop_eq_nil_of_length_le _ _ (by rw [hpre]; omega)
  rw [h1, List.nil_append, h2, List.nil_append]
  have h3 : a + c - a - c = 0 := by omega
  rw [h3, List.drop_zero]
  conv_lhs => rw [← List.take_append_drop d (l.drop b)]
  rw [List.flatMap_append, List.take_append_of_le_length (by omega)]
  exact List.take_of_length_le hseg.le

private theorem take_drop_eq {β : Type*} :
    ∀ (m n : ℕ) (l : List β), (l.drop m).take n = (l.take (n + m)).drop m
  | 0, n, l => by simp
  | m + 1, n, [] => by simp
  | m + 1, n, a :: l => by
      rw [show n + (m + 1) = (n + m) + 1 from by omega,
        List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
      exact take_drop_eq m n l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seg7b :
    ((paperRequests.drop 18372).take 450).filter
      (fun r => decide (above4 r)) = rows30 := by
  have h : ((paperRequests.drop 18370).take 452).drop 2 =
      (paperRequests.drop 18372).take 450 := by
    rw [show (18372 : ℕ) = 18370 + 2 from rfl, ← List.drop_drop,
      ← take_drop_eq]
  rw [← h]
  unfold TriplingMersenneSupport.paperRequests
  rw [segment_eq _ _ _ (a := 2) (b := 287) (c := 18368) (d := 8)
    (e := 452) (by decide) ?hlen (by decide) (by decide)]
  case hlen =>
    intro r _
    apply length_of_rec
    · intro prev bits; rfl
    · intro k prev bits; exact ⟨_, _, _, rfl⟩
  decide


end CollatzConjecture.PaperRequestRows
