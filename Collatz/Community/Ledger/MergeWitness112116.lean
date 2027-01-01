import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witnesses for `τ = 112` (length 863) and `τ = 116` (length 902)

Witnesses from n-92d5fb0207 and n-ee2ad91ecd, checked by `decide +kernel`, fed into `MergeExtension.J_ge_W`:

* `J112_ge`: `W_{H-863} ≤ J_H(112)` for `H ≥ 863` (`o = o' = 545`).
* `J116_ge`: `W_{H-902} ≤ J_H(116)` for `H ≥ 902` (`o = o' = 570`).
-/

namespace CollatzConjecture.MergeWitness112116

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 112` merging pair (length 863, `o = 545`). -/
def a112 : ℕ :=
  41075745702602716999691121511581738951868507715090630798327362583099388466386345109557567140348019774934167134840455827572084594714277875436799997682138454744318173468042283967530447370464806913895597350384852162644153208897070952460266496901615998116403796015

/-- Common value `T^863(a112) = T^863(a112 + 112)`. -/
def X112 : ℕ :=
  71743576127257138774307900093350070018113458359152711387362579326308546771346381293113691394699764076498742451617675322584123118416014127517036701390237691935014723149304672532810997087558560753931083480893230722241841282238007822491815953189774309412129461613

theorem merge112 :
    shortcutStep^[863] a112 = X112 ∧ shortcutStep^[863] (a112 + 112) = X112 ∧
      odd 863 a112 = 545 ∧ odd 863 (a112 + 112) = 545 := by
  decide +kernel

theorem a112_mem : a112 ∈ A 863 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a112_add_mem : a112 + 112 ∈ A 863 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J112_ge {H : ℕ} (hH : 863 ≤ H) : W (H - 863) ≤ J H 112 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge112
  exact J_ge_W hH a112_mem a112_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 116` merging pair (length 902, `o = 570`). -/
def a116 : ℕ :=
  23156325187373571893026691708306805706623613351782364633623594138676194486553780132933770163632112327165792937767302030373905246043788009301617219039011186938869230279963848379932445690767287144767121339395951950997183523663683858818491450786746451251045714269163408048123

/-- Common value `T^902(a116) = T^902(a116 + 116)`. -/
def X116 : ℕ :=
  62334537438871355983184074034188301666979290849322739106158557618004514531802443695359886581374927275768086140309641304053184295255394023380825996091700789375416463176295276737320789760535881285331999140293865393009386784489422449288108111716327961518981559947012013683560

theorem merge116 :
    shortcutStep^[902] a116 = X116 ∧ shortcutStep^[902] (a116 + 116) = X116 ∧
      odd 902 a116 = 570 ∧ odd 902 (a116 + 116) = 570 := by
  decide +kernel

theorem a116_mem : a116 ∈ A 902 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a116_add_mem : a116 + 116 ∈ A 902 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J116_ge {H : ℕ} (hH : 902 ≤ H) : W (H - 902) ≤ J H 116 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge116
  exact J_ge_W hH a116_mem a116_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness112116
