import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashFinal

/-!
[lean-h] Stage38 draft, do-not-submit until follow-up taken.
CashFinal package with suffix identified literally:
V = List.replicate V.length false, plus odds/evens/length
identities, padding equation and cash congruence.
Actual ancestor representation remains a caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashReplicate

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashFinal

theorem eq_replicate_false_of_forall {V : List Bool}
    (h : ∀ b ∈ V, b = false) :
    V = List.replicate V.length false := by
  induction V with
  | nil => rfl
  | cons a V ih =>
      have ha : a = false := h a (by simp)
      have hV : ∀ b ∈ V, b = false :=
        fun b hb => h b (List.mem_cons_of_mem a hb)
      rw [ha]
      exact congrArg (List.cons false) (ih hV)

theorem cash_replicate_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d0 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d2 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d4 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d6 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d8 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d10 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d12 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d14 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d16 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d18 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

theorem cash_replicate_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    V = List.replicate V.length false
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + V.length
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨hVall, -, htot, -, hsplit, -, hlen, hlb, hq, hx, hcong⟩ :=
    cash_final_d20 hU hW hodds
  exact ⟨eq_replicate_false_of_forall hVall, htot, hsplit, hlen,
    hlb, hq, hx, hcong⟩

end CollatzConjecture.F319CashReplicate
