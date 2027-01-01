import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314CrossBranch3247Ordinary
open Function
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private abbrev caller (t : ℕ) := 3897238274136643644007641497808658+4158527794048706551609934865235968*t
private abbrev helper1 (t : ℕ) := 25087698316976875874568537490+26769697770909089301459369984*t
private abbrev helper2 (t : ℕ) := 866052949808143032001698110624146+924117287566379233691096636719104*t

private theorem affine_run (i a s b d t : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*t)=b+d*t := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*t=a+2^i*(u*t) by rw [hu];ring,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

private theorem meet0 (t : ℕ) : shortcutStep^[50] (caller t) = shortcutStep^[28] (helper1 t) := by
  have left : shortcutStep^[50] (caller t) = 49667922710152372314246665+52997898135593896088961024*t := by
    exact affine_run 50 3897238274136643644007641497808658 4158527794048706551609934865235968 49667922710152372314246665 52997898135593896088961024 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : shortcutStep^[28] (helper1 t) = 49667922710152372314246665+52997898135593896088961024*t := by
    exact affine_run 28 25087698316976875874568537490 26769697770909089301459369984 49667922710152372314246665 52997898135593896088961024 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact left.trans right.symm

private theorem meet1 (t : ℕ) : shortcutStep^[40] (9*helper1 t-1) = shortcutStep^[63] (helper2 t) := by
  have left : shortcutStep^[40] (9*helper1 t-1) = 8839823158130146342061969+9432487241417956603723776*t := by
    rw [show 9*helper1 t-1=225789284852791882871116837409+240927279938181803713134329856*t by dsimp [helper1];omega]
    exact affine_run 40 225789284852791882871116837409 240927279938181803713134329856 8839823158130146342061969 9432487241417956603723776 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : shortcutStep^[63] (helper2 t) = 8839823158130146342061969+9432487241417956603723776*t := by
    exact affine_run 63 866052949808143032001698110624146 924117287566379233691096636719104 8839823158130146342061969 9432487241417956603723776 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact left.trans right.symm

private theorem meet2 (t : ℕ) : shortcutStep^[15] (9*helper2 t-1) = shortcutStep^[14] (9*caller t-1) := by
  have left : shortcutStep^[15] (9*helper2 t-1) = 1560655536902497494405159659858558+1665289358932712627265184487964672*t := by
    rw [show 9*helper2 t-1=7794476548273287288015282995617313+8317055588097413103219869730471936*t by dsimp [helper2];omega]
    exact affine_run 15 7794476548273287288015282995617313 8317055588097413103219869730471936 1560655536902497494405159659858558 1665289358932712627265184487964672 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : shortcutStep^[14] (9*caller t-1) = 1560655536902497494405159659858558+1665289358932712627265184487964672*t := by
    rw [show 9*caller t-1=35075144467229792796068773480277921+37426750146438358964489413787123712*t by dsimp [caller];omega]
    exact affine_run 14 35075144467229792796068773480277921 37426750146438358964489413787123712 1560655536902497494405159659858558 1665289358932712627265184487964672 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact left.trans right.symm

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem label_meet {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {i j a b : ℕ} (hit : shortcutStep^[i] a=shortcutStep^[j] b) : P a ↔ P b := by
  have fromA := label_iterate inv i a
  rw [hit] at fromA
  exact fromA.trans (label_iterate inv j b).symm

/-- The same fixed two-comparison chain works at every original source parameter.
    This is ordinary transport only; paying its two helpers is a separate obligation. -/
theorem comparison {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (first : P (25087698316976875874568537490+26769697770909089301459369984*t) ↔ P (9*(25087698316976875874568537490+26769697770909089301459369984*t)-1))
    (second : P (866052949808143032001698110624146+924117287566379233691096636719104*t) ↔ P (9*(866052949808143032001698110624146+924117287566379233691096636719104*t)-1))
    : P (3897238274136643644007641497808658+4158527794048706551609934865235968*t) ↔ P (9*(3897238274136643644007641497808658+4158527794048706551609934865235968*t)-1) := by
  exact (label_meet inv (meet0 t)).trans
    (first.trans ((label_meet inv (meet1 t)).trans
      (second.trans (label_meet inv (meet2 t)))))

#print axioms comparison
end CollatzConjecture.Row314CrossBranch3247Ordinary
