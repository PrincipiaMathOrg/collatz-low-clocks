import Collatz.Community.Ledger.TriplingTiedUniformInterval

/-! # Fixed-height certificates for the tied width-six long reset

The rational centre and depth survey are due to Sven Ullrich. A common physical
clock and a single two-adic inverse computation certify every permitted reset
and cofactor in the stated finite height range. -/

namespace CollatzConjecture.TriplingTiedUniformInterval

private def inverseStep (m d x : ℕ) : ℕ := x * (2 + m - (d * x) % m) % m

private def representative (h : ℕ) : ℕ :=
  (inverseStep (2^(h+69)) (3^h))^[13] 1

private def inspected (h : ℕ) : Prop :=
  h > 1504 ∨ h ∈ [48, 57, 59, 66, 72] ∨
    Certified h (h+69) (representative h) (2*h+64)

private instance (h : ℕ) : Decidable (inspected h) := by
  unfold inspected
  infer_instance

private def consecutive : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len+1 => decide (inspected start) && consecutive (start+1) len

private theorem inspected_of_consecutive (start len j : ℕ)
    (done_ : consecutive start len = true) (inRange : j < len) :
    inspected (start+j) := by
  induction len generalizing start j with
  | zero => omega
  | succ len ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp done_
    cases j with
    | zero => simpa using (of_decide_eq_true first)
    | succ j =>
      have r := ih (start+1) j rest (by omega)
      rwa [show start + 1 + j = start + (j+1) by omega] at r

set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private theorem block0 : consecutive 40 16 = true := by decide +kernel
private theorem block1 : consecutive 56 16 = true := by decide +kernel
private theorem block2 : consecutive 72 16 = true := by decide +kernel
private theorem block3 : consecutive 88 16 = true := by decide +kernel
private theorem block4 : consecutive 104 16 = true := by decide +kernel
private theorem block5 : consecutive 120 16 = true := by decide +kernel
private theorem block6 : consecutive 136 16 = true := by decide +kernel
private theorem block7 : consecutive 152 16 = true := by decide +kernel
private theorem block8 : consecutive 168 16 = true := by decide +kernel
private theorem block9 : consecutive 184 16 = true := by decide +kernel
private theorem block10 : consecutive 200 16 = true := by decide +kernel
private theorem block11 : consecutive 216 16 = true := by decide +kernel
private theorem block12 : consecutive 232 16 = true := by decide +kernel
private theorem block13 : consecutive 248 16 = true := by decide +kernel
private theorem block14 : consecutive 264 16 = true := by decide +kernel
private theorem block15 : consecutive 280 16 = true := by decide +kernel
private theorem block16 : consecutive 296 16 = true := by decide +kernel
private theorem block17 : consecutive 312 16 = true := by decide +kernel
private theorem block18 : consecutive 328 16 = true := by decide +kernel
private theorem block19 : consecutive 344 16 = true := by decide +kernel
private theorem block20 : consecutive 360 16 = true := by decide +kernel
private theorem block21 : consecutive 376 16 = true := by decide +kernel
private theorem block22 : consecutive 392 16 = true := by decide +kernel
private theorem block23 : consecutive 408 16 = true := by decide +kernel
private theorem block24 : consecutive 424 16 = true := by decide +kernel
private theorem block25 : consecutive 440 16 = true := by decide +kernel
private theorem block26 : consecutive 456 16 = true := by decide +kernel
private theorem block27 : consecutive 472 16 = true := by decide +kernel
private theorem block28 : consecutive 488 16 = true := by decide +kernel
private theorem block29 : consecutive 504 16 = true := by decide +kernel
private theorem block30 : consecutive 520 16 = true := by decide +kernel
private theorem block31 : consecutive 536 16 = true := by decide +kernel
private theorem block32 : consecutive 552 16 = true := by decide +kernel
private theorem block33 : consecutive 568 16 = true := by decide +kernel
private theorem block34 : consecutive 584 16 = true := by decide +kernel
private theorem block35 : consecutive 600 16 = true := by decide +kernel
private theorem block36 : consecutive 616 16 = true := by decide +kernel
private theorem block37 : consecutive 632 16 = true := by decide +kernel
private theorem block38 : consecutive 648 16 = true := by decide +kernel
private theorem block39 : consecutive 664 16 = true := by decide +kernel
private theorem block40 : consecutive 680 16 = true := by decide +kernel
private theorem block41 : consecutive 696 16 = true := by decide +kernel
private theorem block42 : consecutive 712 16 = true := by decide +kernel
private theorem block43 : consecutive 728 16 = true := by decide +kernel
private theorem block44 : consecutive 744 16 = true := by decide +kernel
private theorem block45 : consecutive 760 16 = true := by decide +kernel
private theorem block46 : consecutive 776 16 = true := by decide +kernel
private theorem block47 : consecutive 792 16 = true := by decide +kernel
private theorem block48 : consecutive 808 16 = true := by decide +kernel
private theorem block49 : consecutive 824 16 = true := by decide +kernel
private theorem block50 : consecutive 840 16 = true := by decide +kernel
private theorem block51 : consecutive 856 16 = true := by decide +kernel
private theorem block52 : consecutive 872 16 = true := by decide +kernel
private theorem block53 : consecutive 888 16 = true := by decide +kernel
private theorem block54 : consecutive 904 16 = true := by decide +kernel
private theorem block55 : consecutive 920 16 = true := by decide +kernel
private theorem block56 : consecutive 936 16 = true := by decide +kernel
private theorem block57 : consecutive 952 16 = true := by decide +kernel
private theorem block58 : consecutive 968 16 = true := by decide +kernel
private theorem block59 : consecutive 984 16 = true := by decide +kernel
private theorem block60 : consecutive 1000 16 = true := by decide +kernel
private theorem block61 : consecutive 1016 16 = true := by decide +kernel
private theorem block62 : consecutive 1032 16 = true := by decide +kernel
private theorem block63 : consecutive 1048 16 = true := by decide +kernel
private theorem block64 : consecutive 1064 16 = true := by decide +kernel
private theorem block65 : consecutive 1080 16 = true := by decide +kernel
private theorem block66 : consecutive 1096 16 = true := by decide +kernel
private theorem block67 : consecutive 1112 16 = true := by decide +kernel
private theorem block68 : consecutive 1128 16 = true := by decide +kernel
private theorem block69 : consecutive 1144 16 = true := by decide +kernel
private theorem block70 : consecutive 1160 16 = true := by decide +kernel
private theorem block71 : consecutive 1176 16 = true := by decide +kernel
private theorem block72 : consecutive 1192 16 = true := by decide +kernel
private theorem block73 : consecutive 1208 16 = true := by decide +kernel
private theorem block74 : consecutive 1224 16 = true := by decide +kernel
private theorem block75 : consecutive 1240 16 = true := by decide +kernel
private theorem block76 : consecutive 1256 16 = true := by decide +kernel
private theorem block77 : consecutive 1272 16 = true := by decide +kernel
private theorem block78 : consecutive 1288 16 = true := by decide +kernel
private theorem block79 : consecutive 1304 16 = true := by decide +kernel
private theorem block80 : consecutive 1320 16 = true := by decide +kernel
private theorem block81 : consecutive 1336 16 = true := by decide +kernel
private theorem block82 : consecutive 1352 16 = true := by decide +kernel
private theorem block83 : consecutive 1368 16 = true := by decide +kernel
private theorem block84 : consecutive 1384 16 = true := by decide +kernel
private theorem block85 : consecutive 1400 16 = true := by decide +kernel
private theorem block86 : consecutive 1416 16 = true := by decide +kernel
private theorem block87 : consecutive 1432 16 = true := by decide +kernel
private theorem block88 : consecutive 1448 16 = true := by decide +kernel
private theorem block89 : consecutive 1464 16 = true := by decide +kernel
private theorem block90 : consecutive 1480 16 = true := by decide +kernel
private theorem block91 : consecutive 1496 16 = true := by decide +kernel

private theorem checkedBlock (j : ℕ) (bound : j < 92) :
    consecutive (40 + 16*j) 16 = true := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91

/-- Throughout the surveyed height range, aside from the five exceptions, one
clock provides an affine interval certificate with exact original-parent fees. -/
theorem certifiedHeight {h : ℕ} (lo : 40 ≤ h) (hi : h ≤ 1504)
    (good : h ∉ [48, 57, 59, 66, 72]) :
    ∃ v, Certified h (h+69) v (2*h+64) := by
  have bound : (h-40)/16 < 92 := by omega
  have checked_ := inspected_of_consecutive _ _ ((h-40)%16) (checkedBlock _ bound) (by omega)
  rw [show 40 + 16*((h-40)/16) + (h-40)%16 = h by omega] at checked_
  exact ⟨_, ((checked_.resolve_left (by omega)).resolve_left good)⟩

/-- The tied width-six comparison under its original ranked hypothesis, for all
long resets and cofactors at the certified heights. -/
theorem surveyedAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {b h v k s : ℕ} (lo : 40 ≤ h) (hi : h ≤ 1504)
    (good : h ∉ [48, 57, 59, 66, 72]) (shape : 2+18*b=2^h*v)
    (reset : 3^h*v=1+2^k*s) (odd : Odd s) (long : 3*h≤k)
    (below : TriplingAgreementBelowWith W P (3+64*b)) :
    P (3+64*b) ↔ P (9*(3+64*b)-1) := by
  obtain ⟨r, cert⟩ := certifiedHeight lo hi good
  exact agreement hp hw lo shape reset odd long cert below

#print axioms surveyedAgreement
#print axioms certifiedHeight
end CollatzConjecture.TriplingTiedUniformInterval
