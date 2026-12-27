import Collatz.Community.Ledger.Row314RunFive16Origins
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314RunFive16Keep

open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (Foot CompanionBook)
open Row314RunFive16Origins (sourceRays)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private inductive Cut where
  | tip (r m : ℕ)
  | branch (r m : ℕ) (left right : Cut)

private def member (x : ℕ) : Cut → Prop
  | .tip r m => x%m=r
  | .branch r m l u => x%m=r ∧ (member x l ∨ member x u)

private def covers (a d : ℕ) : Cut → Bool
  | .tip r m => decide (a%m=r ∧ d%m=0)
  | .branch r m l u => decide (a%m=r ∧ d%m=0) && (covers a d l || covers a d u)

private theorem affine_mod {a d m r : ℕ} (h : a%m=r ∧ d%m=0) (k : ℕ) :
    (a+d*k)%m=r := by
  have hz : (d*k)%m=0 := by rw [Nat.mul_mod,h.2,zero_mul,Nat.zero_mod]
  rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod,h.1]

private theorem covers_at {a d : ℕ} (k : ℕ) (tr : Cut) :
    covers a d tr=true → member (a+d*k) tr := by
  induction tr with
  | tip r m => intro ok; exact affine_mod (of_decide_eq_true ok) k
  | branch r m l u il iu =>
    intro ok
    obtain ⟨phase,bs⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨affine_mod (of_decide_eq_true phase) k, ?_⟩
    rcases Bool.or_eq_true_iff.mp bs with h | h
    · exact Or.inl (il h)
    · exact Or.inr (iu h)

private def separated (a d r m : ℕ) : Bool :=
  decide (r%Nat.gcd m d ≠ a%Nat.gcd m d)

private def avoids (a d : ℕ) : Cut → Bool
  | .tip r m => separated a d r m
  | .branch r m l u => separated a d r m || (avoids a d l && avoids a d u)

private theorem hull_apart {m r b s a : ℕ}
    (apart : r % Nat.gcd m s ≠ a % Nat.gcd m s)
    (phase : b % m=r) (hit : b % s=a % s) : False := by
  have eq₁ : b % Nat.gcd m s=r % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m s)] at e
    exact e
  have eq₂ : b % Nat.gcd m s=a % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem excludes {x a d : ℕ} (tr : Cut) :
    avoids a d tr=true → member x tr → x%d=a%d → False := by
  induction tr with
  | tip r m =>
    intro ok hx eq
    exact hull_apart (of_decide_eq_true ok) hx eq
  | branch r m l u il iu =>
    intro ok hx eq
    obtain ⟨phase,lr⟩ := hx
    rcases Bool.or_eq_true_iff.mp ok with sep | both
    · exact hull_apart (of_decide_eq_true sep) phase eq
    · obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp both
      rcases lr with hh | hh
      · exact il hl hh eq
      · exact iu hu hh eq

private def screen : Cut := (.branch 82 288 (.tip 62103223954 65229815808) (.branch 2098 2304 (.tip 1957805980210 7044820107264) (.branch 53231410 150994944 (.branch 355221298 452984832 (.branch 355221298 1358954496 (.branch 28893265714 36691771392 (.branch 28893265714 110075314176 (.tip 28893265714 330225942528) (.branch 28893265714 110075314176 (.branch 138968579890 330225942528 (.tip 138968579890 990677827584) (.branch 138968579890 330225942528 (.tip 469194522418 990677827584) (.tip 799420464946 990677827584))) (.branch 249043894066 330225942528 (.tip 249043894066 990677827584) (.branch 249043894066 330225942528 (.tip 579269836594 990677827584) (.tip 909495779122 990677827584))))) (.branch 28893265714 36691771392 (.tip 65585037106 110075314176) (.branch 102276808498 110075314176 (.tip 102276808498 330225942528) (.branch 102276808498 110075314176 (.branch 212352122674 330225942528 (.tip 212352122674 990677827584) (.branch 212352122674 330225942528 (.branch 542578065202 990677827584 (.tip 542578065202 2972033482752) (.branch 542578065202 990677827584 (.tip 1533255892786 2972033482752) (.tip 2523933720370 2972033482752))) (.branch 872804007730 990677827584 (.tip 872804007730 2972033482752) (.branch 872804007730 990677827584 (.tip 1863481835314 2972033482752) (.tip 2854159662898 2972033482752))))) (.tip 322427436850 330225942528))))) (.branch 355221298 1358954496 (.tip 914931597106 990677827584) (.tip 15303720754 36691771392))) (.branch 355221298 452984832 (.branch 6244024114 12230590464 (.tip 6244024114 36691771392) (.tip 30705205042 36691771392)) (.tip 14850735922 36691771392))) (.branch 53231410 150994944 (.branch 53231410 452984832 (.branch 53231410 1358954496 (.branch 53231410 4076863488 (.branch 4130094898 12230590464 (.tip 4130094898 36691771392) (.tip 16360685362 36691771392)) (.tip 32668139314 36691771392)) (.branch 53231410 1358954496 (.tip 1412185906 36691771392) (.branch 10924867378 12230590464 (.tip 10924867378 36691771392) (.tip 35386048306 36691771392)))) (.branch 53231410 452984832 (.branch 506216242 1358954496 (.branch 3224125234 4076863488 (.branch 3224125234 12230590464 (.tip 15454715698 36691771392) (.tip 27685306162 36691771392)) (.branch 11377852210 12230590464 (.tip 11377852210 36691771392) (.branch 35839033138 36691771392 (.tip 72530804530 110075314176) (.tip 109222575922 110075314176)))) (.branch 506216242 1358954496 (.tip 4583079730 36691771392) (.tip 5942034226 12230590464))) (.tip 34933063474 36691771392))) (.branch 204226354 452984832 (.tip 51844497202 110075314176) (.branch 204226354 452984832 (.branch 657211186 1358954496 (.tip 4734074674 36691771392) (.branch 3375120178 4076863488 (.tip 15605710642 36691771392) (.branch 3375120178 4076863488 (.branch 7451983666 12230590464 (.tip 7451983666 12230590464) (.tip 19682574130 36691771392)) (.tip 121604161330 330225942528)))) (.branch 1110196018 1358954496 (.branch 9263922994 12230590464 (.branch 9263922994 36691771392 (.tip 9263922994 110075314176) (.tip 82647465778 110075314176)) (.tip 21494513458 36691771392)) (.tip 92160147250 110075314176))))))))

private def gates (xs : List Gate) : Bool :=
  xs.all fun g => avoids g.form.constant g.form.slope screen

private def receipts (xs : List Row314FootInterior.Receipt) : Bool :=
  xs.all fun g => avoids g.gate.form.constant g.gate.form.slope screen

section
open Row314FootRank

private def fL0 : ℕ → List Gate
  | 0 => b81_69
  | 1 => b81_28
  | 2 => b81_64
  | 3 => b81_52
  | 4 => b81_53
  | 5 => b243_27
  | 6 => b243_108
  | 7 => b243_189
  | 8 => b243_30
  | 9 => b243_201
  | 10 => b243_66
  | 11 => b243_228
  | 12 => b243_102
  | 13 => b243_51
  | 14 => b243_55
  | 15 => b243_217
  | _ => []
private theorem fC0 : ∀ i : Fin 16, gates (fL0 i.val)=true := by decide +kernel

private def fL1 : ℕ → List Gate
  | 0 => b243_22
  | 1 => b243_103
  | 2 => b243_184
  | 3 => b243_130
  | 4 => b243_211
  | 5 => b243_157
  | 6 => b243_97
  | 7 => b243_29
  | 8 => b243_137
  | 9 => b243_119
  | 10 => b243_236
  | 11 => b243_158
  | 12 => b243_239
  | 13 => b243_89
  | 14 => b243_224
  | 15 => b243_206
  | _ => []
private theorem fC1 : ∀ i : Fin 16, gates (fL1 i.val)=true := by decide +kernel

private def fL2 : ℕ → List Gate
  | 0 => b729_297
  | 1 => b729_585
  | 2 => b729_408
  | 3 => b729_255
  | 4 => b729_498
  | 5 => b729_93
  | 6 => b729_417
  | 7 => b729_660
  | 8 => b729_399
  | 9 => b729_330
  | 10 => b729_573
  | 11 => b729_177
  | 12 => b729_420
  | 13 => b729_645
  | 14 => b729_82
  | 15 => b729_325
  | _ => []
private theorem fC2 : ∀ i : Fin 16, gates (fL2 i.val)=true := by decide +kernel

private def fL3 : ℕ → List Gate
  | 0 => b729_568
  | 1 => b729_85
  | 2 => b729_328
  | 3 => b729_238
  | 4 => b729_481
  | 5 => b729_565
  | 6 => b729_241
  | 7 => b729_218
  | 8 => b729_704
  | 9 => b729_47
  | 10 => b729_128
  | 11 => b729_209
  | 12 => b729_452
  | 13 => b729_74
  | 14 => b729_194
  | 15 => b729_680
  | _ => []
private theorem fC3 : ∀ i : Fin 16, gates (fL3 i.val)=true := by decide +kernel

private def fL4 : ℕ → List Gate
  | 0 => b729_383
  | 1 => b729_221
  | 2 => b729_14
  | 3 => b729_251
  | 4 => b729_494
  | 5 => b729_152
  | 6 => b729_269
  | 7 => b2187_828
  | 8 => b2187_1368
  | 9 => b2187_2097
  | 10 => b2187_1380
  | 11 => b2187_138
  | 12 => b2187_741
  | 13 => b2187_372
  | 14 => b2187_1830
  | 15 => b2187_318
  | _ => []
private theorem fC4 : ∀ i : Fin 16, gates (fL4 i.val)=true := by decide +kernel

private def fL5 : ℕ → List Gate
  | 0 => b2187_1776
  | 1 => b2187_1290
  | 2 => b2187_1572
  | 3 => b2187_1329
  | 4 => b2187_15
  | 5 => b2187_744
  | 6 => b2187_1230
  | 7 => b2187_91
  | 8 => b2187_820
  | 9 => b2187_976
  | 10 => b2187_1705
  | 11 => b2187_49
  | 12 => b2187_778
  | 13 => b2187_292
  | 14 => b2187_805
  | 15 => b2187_70
  | _ => []
private theorem fC5 : ∀ i : Fin 16, gates (fL5 i.val)=true := by decide +kernel

private def fL6 : ℕ → List Gate
  | 0 => b2187_646
  | 1 => b2187_1375
  | 2 => b2187_2104
  | 3 => b2187_785
  | 4 => b2187_542
  | 5 => b2187_506
  | 6 => b2187_1964
  | 7 => b2187_1991
  | 8 => b2187_1289
  | 9 => b2187_464
  | 10 => b2187_1922
  | 11 => b2187_1232
  | 12 => b2187_1160
  | 13 => b2187_1889
  | 14 => b6561_1476
  | 15 => b6561_1071
  | _ => []
private theorem fC6 : ∀ i : Fin 16, gates (fL6 i.val)=true := by decide +kernel

private def fL7 : ℕ → List Gate
  | 0 => b6561_1800
  | 1 => b6561_3096
  | 2 => b6561_423
  | 3 => b6561_2610
  | 4 => b6561_4797
  | 5 => b6561_1881
  | 6 => b6561_2826
  | 7 => b6561_5013
  | 8 => b6561_1110
  | 9 => b6561_5844
  | 10 => b6561_5466
  | 11 => b6561_5421
  | 12 => b6561_561
  | 13 => b6561_4632
  | 14 => b6561_5361
  | 15 => b6561_2191
  | _ => []
private theorem fC7 : ∀ i : Fin 16, gates (fL7 i.val)=true := by decide +kernel

private def fL8 : ℕ → List Gate
  | 0 => b6561_3649
  | 1 => b6561_5836
  | 2 => b6561_76
  | 3 => b6561_3721
  | 4 => b6561_5173
  | 5 => b6561_299
  | 6 => b6561_5402
  | 7 => b6561_1757
  | 8 => b6561_3458
  | 9 => b6561_749
  | 10 => b6561_4934
  | 11 => b6561_4205
  | 12 => b6561_2286
  | 13 => b6561_4473
  | 14 => b6561_1470
  | 15 => b6561_987
  | _ => []
private theorem fC8 : ∀ i : Fin 16, gates (fL8 i.val)=true := by decide +kernel

private def fL9 : ℕ → List Gate
  | 0 => b6561_1462
  | 1 => b6561_2986
  | 2 => b6561_5123
  | 3 => b27_9
  | 4 => b27_13
  | 5 => b81_25
  | 6 => b81_37
  | 7 => b81_42
  | 8 => b81_58
  | 9 => b81_68
  | 10 => b81_80
  | 11 => b243_0
  | 12 => b243_1
  | 13 => b243_3
  | 14 => b243_7
  | 15 => b243_10
  | _ => []
private theorem fC9 : ∀ i : Fin 16, gates (fL9 i.val)=true := by decide +kernel

private def fL10 : ℕ → List Gate
  | 0 => b243_11
  | 1 => b243_16
  | 2 => b243_23
  | 3 => b243_31
  | 4 => b243_32
  | 5 => b243_33
  | 6 => b243_38
  | 7 => b243_39
  | 8 => b243_43
  | 9 => b243_44
  | 10 => b243_48
  | 11 => b243_62
  | 12 => b243_77
  | 13 => b243_78
  | 14 => b243_81
  | 15 => b243_83
  | _ => []
private theorem fC10 : ∀ i : Fin 16, gates (fL10 i.val)=true := by decide +kernel

private def fL11 : ℕ → List Gate
  | 0 => b243_84
  | 1 => b243_88
  | 2 => b243_95
  | 3 => b243_101
  | 4 => b243_104
  | 5 => b243_107
  | 6 => b243_112
  | 7 => b243_113
  | 8 => b243_125
  | 9 => b243_126
  | 10 => b243_131
  | 11 => b243_136
  | 12 => b243_142
  | 13 => b243_147
  | 14 => b243_162
  | 15 => b243_164
  | _ => []
private theorem fC11 : ∀ i : Fin 16, gates (fL11 i.val)=true := by decide +kernel

private def fL12 : ℕ → List Gate
  | 0 => b243_167
  | 1 => b243_169
  | 2 => b243_172
  | 3 => b243_178
  | 4 => b243_182
  | 5 => b243_183
  | 6 => b243_185
  | 7 => b243_193
  | 8 => b243_195
  | 9 => b243_200
  | 10 => b243_205
  | 11 => b243_207
  | 12 => b243_210
  | 13 => b243_212
  | 14 => b243_213
  | 15 => b243_223
  | _ => []
private theorem fC12 : ∀ i : Fin 16, gates (fL12 i.val)=true := by decide +kernel

private def fL13 : ℕ → List Gate
  | 0 => b243_234
  | 1 => b243_240
  | 2 => b729_2
  | 3 => b729_6
  | 4 => b729_8
  | 5 => b729_17
  | 6 => b729_26
  | 7 => b729_34
  | 8 => b729_50
  | 9 => b729_54
  | 10 => b729_57
  | 11 => b729_61
  | 12 => b729_71
  | 13 => b729_75
  | 14 => b729_79
  | 15 => b729_87
  | _ => []
private theorem fC13 : ∀ i : Fin 16, gates (fL13 i.val)=true := by decide +kernel

private def fL14 : ℕ → List Gate
  | 0 => b729_96
  | 1 => b729_110
  | 2 => b729_111
  | 3 => b729_132
  | 4 => b729_135
  | 5 => b729_140
  | 6 => b729_143
  | 7 => b729_151
  | 8 => b729_153
  | 9 => b729_156
  | 10 => b729_163
  | 11 => b729_165
  | 12 => b729_168
  | 13 => b729_174
  | 14 => b729_176
  | 15 => b729_179
  | _ => []
private theorem fC14 : ∀ i : Fin 16, gates (fL14 i.val)=true := by decide +kernel

private def fL15 : ℕ → List Gate
  | 0 => b729_188
  | 1 => b729_192
  | 2 => b729_196
  | 3 => b729_216
  | 4 => b729_232
  | 5 => b729_245
  | 6 => b729_249
  | 7 => b729_257
  | 8 => b729_260
  | 9 => b729_261
  | 10 => b729_264
  | 11 => b729_277
  | 12 => b729_293
  | 13 => b729_300
  | 14 => b729_304
  | 15 => b729_313
  | _ => []
private theorem fC15 : ∀ i : Fin 16, gates (fL15 i.val)=true := by decide +kernel

private def fL16 : ℕ → List Gate
  | 0 => b729_314
  | 1 => b729_319
  | 2 => b729_322
  | 3 => b729_334
  | 4 => b729_336
  | 5 => b729_339
  | 6 => b729_353
  | 7 => b729_354
  | 8 => b729_357
  | 9 => b729_378
  | 10 => b729_386
  | 11 => b729_394
  | 12 => b729_395
  | 13 => b729_396
  | 14 => b729_402
  | 15 => b729_403
  | _ => []
private theorem fC16 : ∀ i : Fin 16, gates (fL16 i.val)=true := by decide +kernel

private def fL17 : ℕ → List Gate
  | 0 => b729_406
  | 1 => b729_411
  | 2 => b729_419
  | 3 => b729_422
  | 4 => b729_434
  | 5 => b729_435
  | 6 => b729_437
  | 7 => b729_439
  | 8 => b729_459
  | 9 => b729_461
  | 10 => b729_475
  | 11 => b729_480
  | 12 => b729_484
  | 13 => b729_488
  | 14 => b729_500
  | 15 => b729_504
  | _ => []
private theorem fC17 : ∀ i : Fin 16, gates (fL17 i.val)=true := by decide +kernel

private def fL18 : ℕ → List Gate
  | 0 => b729_507
  | 1 => b729_512
  | 2 => b729_520
  | 3 => b729_535
  | 4 => b729_536
  | 5 => b729_540
  | 6 => b729_543
  | 7 => b729_547
  | 8 => b729_556
  | 9 => b729_557
  | 10 => b729_562
  | 11 => b729_571
  | 12 => b729_577
  | 13 => b729_579
  | 14 => b729_596
  | 15 => b729_597
  | _ => []
private theorem fC18 : ∀ i : Fin 16, gates (fL18 i.val)=true := by decide +kernel

private def fL19 : ℕ → List Gate
  | 0 => b729_606
  | 1 => b729_614
  | 2 => b729_615
  | 3 => b729_618
  | 4 => b729_621
  | 5 => b729_624
  | 6 => b729_626
  | 7 => b729_629
  | 8 => b729_637
  | 9 => b729_638
  | 10 => b729_642
  | 11 => b729_649
  | 12 => b729_654
  | 13 => b729_662
  | 14 => b729_663
  | 15 => b729_665
  | _ => []
private theorem fC19 : ∀ i : Fin 16, gates (fL19 i.val)=true := by decide +kernel

private def fL20 : ℕ → List Gate
  | 0 => b729_677
  | 1 => b729_678
  | 2 => b729_682
  | 3 => b729_695
  | 4 => b729_718
  | 5 => b729_723
  | 6 => b729_727
  | 7 => b2187_12
  | 8 => b2187_18
  | 9 => b2187_20
  | 10 => b2187_114
  | 11 => b2187_129
  | 12 => b2187_159
  | 13 => b2187_237
  | 14 => b2187_247
  | 15 => b2187_363
  | _ => []
private theorem fC20 : ∀ i : Fin 16, gates (fL20 i.val)=true := by decide +kernel

private def fL21 : ℕ → List Gate
  | 0 => b2187_371
  | 1 => b2187_375
  | 2 => b2187_381
  | 3 => b2187_490
  | 4 => b2187_503
  | 5 => b2187_533
  | 6 => b2187_582
  | 7 => b2187_651
  | 8 => b2187_674
  | 9 => b2187_707
  | 10 => b2187_733
  | 11 => b2187_747
  | 12 => b2187_867
  | 13 => b2187_888
  | 14 => b2187_966
  | 15 => b2187_1019
  | _ => []
private theorem fC21 : ∀ i : Fin 16, gates (fL21 i.val)=true := by decide +kernel

private def fL22 : ℕ → List Gate
  | 0 => b2187_1101
  | 1 => b2187_1104
  | 2 => b2187_1152
  | 3 => b2187_1193
  | 4 => b2187_1219
  | 5 => b2187_1235
  | 6 => b2187_1262
  | 7 => b2187_1311
  | 8 => b2187_1403
  | 9 => b2187_1431
  | 10 => b2187_1436
  | 11 => b2187_1473
  | 12 => b2187_1507
  | 13 => b2187_1514
  | 14 => b2187_1528
  | 15 => b2187_1549
  | _ => []
private theorem fC22 : ∀ i : Fin 16, gates (fL22 i.val)=true := by decide +kernel

private def fL23 : ℕ → List Gate
  | 0 => b2187_1557
  | 1 => b2187_1587
  | 2 => b2187_1596
  | 3 => b2187_1638
  | 4 => b2187_1721
  | 5 => b2187_1748
  | 6 => b2187_1750
  | 7 => b2187_1821
  | 8 => b2187_1829
  | 9 => b2187_1833
  | 10 => b2187_1839
  | 11 => b2187_1948
  | 12 => b2187_1961
  | 13 => b2187_2019
  | 14 => b2187_2040
  | 15 => b2187_2058
  | _ => []
private theorem fC23 : ∀ i : Fin 16, gates (fL23 i.val)=true := by decide +kernel

private def fL24 : ℕ → List Gate
  | 0 => b2187_2109
  | 1 => b2187_2132
  | 2 => b2187_2160
  | 3 => b2187_2165
  | 4 => b6561_4
  | 5 => b6561_99
  | 6 => b6561_258
  | 7 => b6561_1021
  | 8 => b6561_1047
  | 9 => b6561_1271
  | 10 => b6561_1534
  | 11 => b6561_2018
  | 12 => b6561_2263
  | 13 => b6561_2445
  | 14 => b6561_2747
  | 15 => b6561_2936
  | _ => []
private theorem fC24 : ∀ i : Fin 16, gates (fL24 i.val)=true := by decide +kernel

private def fL25 : ℕ → List Gate
  | 0 => b6561_3174
  | 1 => b6561_3234
  | 2 => b6561_3297
  | 3 => b6561_3663
  | 4 => b6561_3944
  | 5 => b6561_3987
  | 6 => b6561_4378
  | 7 => b6561_4450
  | 8 => b6561_4805
  | 9 => b6561_4935
  | 10 => b6561_5283
  | 11 => b6561_5395
  | 12 => b6561_5484
  | 13 => b6561_5850
  | 14 => b6561_6131
  | 15 => b6561_6374
  | _ => []
private theorem fC25 : ∀ i : Fin 16, gates (fL25 i.val)=true := by decide +kernel

private def fL26 : ℕ → List Gate
  | 0 => b6561_6392
  | 1 => b81_19
  | 2 => b81_46
  | 3 => b81_73
  | 4 => b243_24
  | 5 => b243_41
  | 6 => b243_65
  | 7 => b243_116
  | 8 => b243_122
  | 9 => b243_146
  | 10 => b243_186
  | 11 => b243_197
  | 12 => b243_203
  | 13 => b243_222
  | 14 => b243_227
  | 15 => b729_5
  | _ => []
private theorem fC26 : ∀ i : Fin 16, gates (fL26 i.val)=true := by decide +kernel

private def fL27 : ℕ → List Gate
  | 0 => b729_45
  | 1 => b729_59
  | 2 => b729_72
  | 3 => b729_86
  | 4 => b729_92
  | 5 => b729_98
  | 6 => b729_124
  | 7 => b729_155
  | 8 => b729_166
  | 9 => b729_170
  | 10 => b729_173
  | 11 => b729_219
  | 12 => b729_233
  | 13 => b729_248
  | 14 => b729_288
  | 15 => b729_302
  | _ => []
private theorem fC27 : ∀ i : Fin 16, gates (fL27 i.val)=true := by decide +kernel

private def fL28 : ℕ → List Gate
  | 0 => b729_315
  | 1 => b729_329
  | 2 => b729_335
  | 3 => b729_341
  | 4 => b729_358
  | 5 => b729_367
  | 6 => b729_398
  | 7 => b729_409
  | 8 => b729_416
  | 9 => b729_462
  | 10 => b729_476
  | 11 => b729_491
  | 12 => b729_531
  | 13 => b729_558
  | 14 => b729_572
  | 15 => b729_578
  | _ => []
private theorem fC28 : ∀ i : Fin 16, gates (fL28 i.val)=true := by decide +kernel

private def fL29 : ℕ → List Gate
  | 0 => b729_584
  | 1 => b729_610
  | 2 => b729_641
  | 3 => b729_652
  | 4 => b729_656
  | 5 => b729_659
  | 6 => b729_705
  | 7 => b729_719
  | 8 => b2187_21
  | 9 => b2187_317
  | 10 => b2187_492
  | 11 => b2187_666
  | 12 => b2187_724
  | 13 => b2187_750
  | 14 => b2187_849
  | 15 => b2187_889
  | _ => []
private theorem fC29 : ∀ i : Fin 16, gates (fL29 i.val)=true := by decide +kernel

private def fL30 : ℕ → List Gate
  | 0 => b2187_920
  | 1 => b2187_1046
  | 2 => b2187_1395
  | 3 => b2187_1453
  | 4 => b2187_1479
  | 5 => b2187_1578
  | 6 => b2187_1618
  | 7 => b2187_1775
  | 8 => b2187_1950
  | 9 => b2187_2124
  | 10 => b2187_2182
  | 11 => b6561_263
  | 12 => b6561_290
  | 13 => b6561_342
  | 14 => b6561_600
  | 15 => b6561_843
  | _ => []
private theorem fC30 : ∀ i : Fin 16, gates (fL30 i.val)=true := by decide +kernel

private def fL31 : ℕ → List Gate
  | 0 => b6561_858
  | 1 => b6561_1100
  | 2 => b6561_1617
  | 3 => b6561_1959
  | 4 => b6561_2367
  | 5 => b6561_2450
  | 6 => b6561_2477
  | 7 => b6561_2529
  | 8 => b6561_2787
  | 9 => b6561_2889
  | 10 => b6561_3045
  | 11 => b6561_3287
  | 12 => b6561_3665
  | 13 => b6561_4637
  | 14 => b6561_4664
  | 15 => b6561_4974
  | _ => []
private theorem fC31 : ∀ i : Fin 16, gates (fL31 i.val)=true := by decide +kernel

private def fL32 : ℕ → List Gate
  | 0 => b6561_5076
  | 1 => b6561_5217
  | 2 => b6561_5232
  | 3 => b6561_5474
  | 4 => b6561_5852
  | 5 => b19683_431
  | 6 => b19683_501
  | 7 => b19683_560
  | 8 => b19683_639
  | 9 => b19683_799
  | 10 => b19683_1028
  | 11 => b19683_1092
  | 12 => b19683_1695
  | 13 => b19683_2243
  | 14 => b19683_2618
  | 15 => b19683_2748
  | _ => []
private theorem fC32 : ∀ i : Fin 16, gates (fL32 i.val)=true := by decide +kernel

private def fL33 : ℕ → List Gate
  | 0 => b19683_3208
  | 1 => b19683_3215
  | 2 => b19683_3258
  | 3 => b19683_3279
  | 4 => b19683_3657
  | 5 => b19683_3882
  | 6 => b19683_3903
  | 7 => b19683_4068
  | 8 => b19683_4430
  | 9 => b19683_4875
  | 10 => b19683_5445
  | 11 => b19683_5645
  | 12 => b19683_5908
  | 13 => b19683_6069
  | 14 => b19683_6174
  | 15 => b19683_6255
  | _ => []
private theorem fC33 : ∀ i : Fin 16, gates (fL33 i.val)=true := by decide +kernel

private def fL34 : ℕ → List Gate
  | 0 => b19683_6617
  | 1 => b19683_6992
  | 2 => b19683_7062
  | 3 => b19683_7121
  | 4 => b19683_7200
  | 5 => b19683_7360
  | 6 => b19683_7470
  | 7 => b19683_7589
  | 8 => b19683_7653
  | 9 => b19683_8256
  | 10 => b19683_8277
  | 11 => b19683_8804
  | 12 => b19683_9179
  | 13 => b19683_9249
  | 14 => b19683_9309
  | 15 => b19683_9776
  | _ => []
private theorem fC34 : ∀ i : Fin 16, gates (fL34 i.val)=true := by decide +kernel

private def fL35 : ℕ → List Gate
  | 0 => b19683_9840
  | 1 => b19683_10218
  | 2 => b19683_10443
  | 3 => b19683_10464
  | 4 => b19683_10629
  | 5 => b19683_10748
  | 6 => b19683_10991
  | 7 => b19683_11436
  | 8 => b19683_12006
  | 9 => b19683_12206
  | 10 => b19683_12469
  | 11 => b19683_12630
  | 12 => b19683_12735
  | 13 => b19683_12816
  | 14 => b19683_13178
  | 15 => b19683_13553
  | _ => []
private theorem fC35 : ∀ i : Fin 16, gates (fL35 i.val)=true := by decide +kernel

private def fL36 : ℕ → List Gate
  | 0 => b19683_13623
  | 1 => b19683_13682
  | 2 => b19683_13921
  | 3 => b19683_14150
  | 4 => b19683_14214
  | 5 => b19683_14817
  | 6 => b19683_15365
  | 7 => b19683_15608
  | 8 => b19683_15740
  | 9 => b19683_15810
  | 10 => b19683_15870
  | 11 => b19683_16337
  | 12 => b19683_16380
  | 13 => b19683_16401
  | 14 => b19683_16779
  | 15 => b19683_17004
  | _ => []
private theorem fC36 : ∀ i : Fin 16, gates (fL36 i.val)=true := by decide +kernel

private def fL37 : ℕ → List Gate
  | 0 => b19683_17190
  | 1 => b19683_17552
  | 2 => b19683_17795
  | 3 => b19683_17997
  | 4 => b19683_18567
  | 5 => b19683_18767
  | 6 => b19683_19030
  | 7 => b19683_19191
  | 8 => b19683_19212
  | 9 => b19683_19296
  | 10 => b19683_19377
  | 11 => b729_35
  | 12 => b729_60
  | 13 => b729_105
  | 14 => b729_141
  | 15 => b729_278
  | _ => []
private theorem fC37 : ∀ i : Fin 16, gates (fL37 i.val)=true := by decide +kernel

private def fL38 : ℕ → List Gate
  | 0 => b729_303
  | 1 => b729_348
  | 2 => b729_384
  | 3 => b729_521
  | 4 => b729_546
  | 5 => b729_591
  | 6 => b729_627
  | 7 => b2187_115
  | 8 => b2187_545
  | 9 => b2187_601
  | 10 => b2187_844
  | 11 => b2187_1142
  | 12 => b2187_1274
  | 13 => b2187_1330
  | 14 => b2187_1573
  | 15 => b2187_2059
  | _ => []
private theorem fC38 : ∀ i : Fin 16, gates (fL38 i.val)=true := by decide +kernel

private def fL39 : ℕ → List Gate
  | 0 => b6561_160
  | 1 => b6561_191
  | 2 => b6561_1649
  | 3 => b6561_2307
  | 4 => b6561_2378
  | 5 => b6561_3408
  | 6 => b6561_3836
  | 7 => b6561_4494
  | 8 => b6561_4534
  | 9 => b6561_4565
  | 10 => b6561_5595
  | 11 => b6561_6023
  | 12 => b19683_180
  | 13 => b19683_702
  | 14 => b19683_992
  | 15 => b19683_1478
  | _ => []
private theorem fC39 : ∀ i : Fin 16, gates (fL39 i.val)=true := by decide +kernel

private def fL40 : ℕ → List Gate
  | 0 => b19683_3030
  | 1 => b19683_3804
  | 2 => b19683_4146
  | 3 => b19683_4554
  | 4 => b19683_4716
  | 5 => b19683_5991
  | 6 => b19683_6333
  | 7 => b19683_6741
  | 8 => b19683_7263
  | 9 => b19683_7553
  | 10 => b19683_8039
  | 11 => b19683_9591
  | 12 => b19683_10365
  | 13 => b19683_10707
  | 14 => b19683_11115
  | 15 => b19683_11277
  | _ => []
private theorem fC40 : ∀ i : Fin 16, gates (fL40 i.val)=true := by decide +kernel

private def fL41 : ℕ → List Gate
  | 0 => b19683_12552
  | 1 => b19683_12894
  | 2 => b19683_13302
  | 3 => b19683_13824
  | 4 => b19683_14114
  | 5 => b19683_16152
  | 6 => b19683_16301
  | 7 => b19683_16926
  | 8 => b19683_17268
  | 9 => b19683_17676
  | 10 => b19683_17838
  | 11 => b19683_18488
  | 12 => b19683_19113
  | 13 => b19683_19455
  | 14 => b59049_56
  | 15 => b59049_909
  | _ => []
private theorem fC41 : ∀ i : Fin 16, gates (fL41 i.val)=true := by decide +kernel

private def fL42 : ℕ → List Gate
  | 0 => b59049_1716
  | 1 => b59049_2000
  | 2 => b59049_2486
  | 3 => b59049_2688
  | 4 => b59049_4187
  | 5 => b59049_4673
  | 6 => b59049_6090
  | 7 => b59049_8561
  | 8 => b59049_9047
  | 9 => b59049_9769
  | 10 => b59049_9819
  | 11 => b59049_11234
  | 12 => b59049_12651
  | 13 => b59049_13761
  | 14 => b59049_14031
  | 15 => b59049_14838
  | _ => []
private theorem fC42 : ∀ i : Fin 16, gates (fL42 i.val)=true := by decide +kernel

private def fL43 : ℕ → List Gate
  | 0 => b59049_15122
  | 1 => b59049_16330
  | 2 => b59049_17025
  | 3 => b59049_17309
  | 4 => b59049_19739
  | 5 => b59049_20592
  | 6 => b59049_21399
  | 7 => b59049_21683
  | 8 => b59049_22169
  | 9 => b59049_22371
  | 10 => b59049_23870
  | 11 => b59049_24356
  | 12 => b59049_25773
  | 13 => b59049_28244
  | 14 => b59049_28730
  | 15 => b59049_29452
  | _ => []
private theorem fC43 : ∀ i : Fin 16, gates (fL43 i.val)=true := by decide +kernel

private def fL44 : ℕ → List Gate
  | 0 => b59049_29502
  | 1 => b59049_30917
  | 2 => b59049_32334
  | 3 => b59049_33444
  | 4 => b59049_33714
  | 5 => b59049_34521
  | 6 => b59049_34805
  | 7 => b59049_36013
  | 8 => b59049_36708
  | 9 => b59049_36992
  | 10 => b59049_39422
  | 11 => b59049_40275
  | 12 => b59049_41082
  | 13 => b59049_41366
  | 14 => b59049_41852
  | 15 => b59049_42054
  | _ => []
private theorem fC44 : ∀ i : Fin 16, gates (fL44 i.val)=true := by decide +kernel

private def fL45 : ℕ → List Gate
  | 0 => b59049_43553
  | 1 => b59049_44039
  | 2 => b59049_45456
  | 3 => b59049_47927
  | 4 => b59049_48413
  | 5 => b59049_49135
  | 6 => b59049_49185
  | 7 => b59049_50600
  | 8 => b59049_52017
  | 9 => b59049_53127
  | 10 => b59049_53397
  | 11 => b59049_54204
  | 12 => b59049_54488
  | 13 => b59049_55696
  | 14 => b59049_56391
  | 15 => b59049_56675
  | _ => []
private theorem fC45 : ∀ i : Fin 16, gates (fL45 i.val)=true := by decide +kernel

private def fL46 : ℕ → List Gate
  | 0 => b6561_2003
  | 1 => b6561_2600
  | 2 => b6561_4058
  | 3 => b6561_4787
  | 4 => b6561_6245
  | 5 => b6561_6377
  | 6 => b19683_120
  | 7 => b19683_1221
  | 8 => b19683_2347
  | 9 => b19683_6681
  | 10 => b19683_7782
  | 11 => b19683_8908
  | 12 => b19683_13242
  | 13 => b19683_14343
  | 14 => b19683_15469
  | 15 => b59049_3179
  | _ => []
private theorem fC46 : ∀ i : Fin 16, gates (fL46 i.val)=true := by decide +kernel

private def fL47 : ℕ → List Gate
  | 0 => b59049_5366
  | 1 => b59049_9740
  | 2 => b59049_11927
  | 3 => b59049_14600
  | 4 => b59049_22862
  | 5 => b59049_25049
  | 6 => b59049_29423
  | 7 => b59049_31610
  | 8 => b59049_34283
  | 9 => b59049_42545
  | 10 => b59049_44732
  | 11 => b59049_49106
  | 12 => b59049_51293
  | 13 => b59049_53966
  | 14 => b19683_413
  | 15 => b19683_10751
  | _ => []
private theorem fC47 : ∀ i : Fin 16, gates (fL47 i.val)=true := by decide +kernel

private def fL48 : ℕ → List Gate
  | 0 => b19683_14993
  | 1 => b59049_1871
  | 2 => b59049_4190
  | 3 => b59049_6974
  | 4 => b59049_8432
  | 5 => b59049_13535
  | 6 => b59049_17312
  | 7 => b59049_21554
  | 8 => b59049_23873
  | 9 => b59049_26657
  | 10 => b59049_28115
  | 11 => b59049_33218
  | 12 => b59049_36995
  | 13 => b59049_41237
  | 14 => b59049_43556
  | 15 => b59049_46340
  | _ => []
private theorem fC48 : ∀ i : Fin 16, gates (fL48 i.val)=true := by decide +kernel

private def fL49 : ℕ → List Gate
  | 0 => b59049_47798
  | 1 => b59049_56678
  | 2 => b59049_52901
  | _ => []
private theorem fC49 : ∀ i : Fin 3, gates (fL49 i.val)=true := by decide +kernel

private theorem fAll {xs : List Gate} (h : Row314FootRank.CompanionBook xs) : gates xs=true := by
  cases h with
  | of81_69 => exact fC0 ⟨0, by decide⟩
  | of81_28 => exact fC0 ⟨1, by decide⟩
  | of81_64 => exact fC0 ⟨2, by decide⟩
  | of81_52 => exact fC0 ⟨3, by decide⟩
  | of81_53 => exact fC0 ⟨4, by decide⟩
  | of243_27 => exact fC0 ⟨5, by decide⟩
  | of243_108 => exact fC0 ⟨6, by decide⟩
  | of243_189 => exact fC0 ⟨7, by decide⟩
  | of243_30 => exact fC0 ⟨8, by decide⟩
  | of243_201 => exact fC0 ⟨9, by decide⟩
  | of243_66 => exact fC0 ⟨10, by decide⟩
  | of243_228 => exact fC0 ⟨11, by decide⟩
  | of243_102 => exact fC0 ⟨12, by decide⟩
  | of243_51 => exact fC0 ⟨13, by decide⟩
  | of243_55 => exact fC0 ⟨14, by decide⟩
  | of243_217 => exact fC0 ⟨15, by decide⟩
  | of243_22 => exact fC1 ⟨0, by decide⟩
  | of243_103 => exact fC1 ⟨1, by decide⟩
  | of243_184 => exact fC1 ⟨2, by decide⟩
  | of243_130 => exact fC1 ⟨3, by decide⟩
  | of243_211 => exact fC1 ⟨4, by decide⟩
  | of243_157 => exact fC1 ⟨5, by decide⟩
  | of243_97 => exact fC1 ⟨6, by decide⟩
  | of243_29 => exact fC1 ⟨7, by decide⟩
  | of243_137 => exact fC1 ⟨8, by decide⟩
  | of243_119 => exact fC1 ⟨9, by decide⟩
  | of243_236 => exact fC1 ⟨10, by decide⟩
  | of243_158 => exact fC1 ⟨11, by decide⟩
  | of243_239 => exact fC1 ⟨12, by decide⟩
  | of243_89 => exact fC1 ⟨13, by decide⟩
  | of243_224 => exact fC1 ⟨14, by decide⟩
  | of243_206 => exact fC1 ⟨15, by decide⟩
  | of729_297 => exact fC2 ⟨0, by decide⟩
  | of729_585 => exact fC2 ⟨1, by decide⟩
  | of729_408 => exact fC2 ⟨2, by decide⟩
  | of729_255 => exact fC2 ⟨3, by decide⟩
  | of729_498 => exact fC2 ⟨4, by decide⟩
  | of729_93 => exact fC2 ⟨5, by decide⟩
  | of729_417 => exact fC2 ⟨6, by decide⟩
  | of729_660 => exact fC2 ⟨7, by decide⟩
  | of729_399 => exact fC2 ⟨8, by decide⟩
  | of729_330 => exact fC2 ⟨9, by decide⟩
  | of729_573 => exact fC2 ⟨10, by decide⟩
  | of729_177 => exact fC2 ⟨11, by decide⟩
  | of729_420 => exact fC2 ⟨12, by decide⟩
  | of729_645 => exact fC2 ⟨13, by decide⟩
  | of729_82 => exact fC2 ⟨14, by decide⟩
  | of729_325 => exact fC2 ⟨15, by decide⟩
  | of729_568 => exact fC3 ⟨0, by decide⟩
  | of729_85 => exact fC3 ⟨1, by decide⟩
  | of729_328 => exact fC3 ⟨2, by decide⟩
  | of729_238 => exact fC3 ⟨3, by decide⟩
  | of729_481 => exact fC3 ⟨4, by decide⟩
  | of729_565 => exact fC3 ⟨5, by decide⟩
  | of729_241 => exact fC3 ⟨6, by decide⟩
  | of729_218 => exact fC3 ⟨7, by decide⟩
  | of729_704 => exact fC3 ⟨8, by decide⟩
  | of729_47 => exact fC3 ⟨9, by decide⟩
  | of729_128 => exact fC3 ⟨10, by decide⟩
  | of729_209 => exact fC3 ⟨11, by decide⟩
  | of729_452 => exact fC3 ⟨12, by decide⟩
  | of729_74 => exact fC3 ⟨13, by decide⟩
  | of729_194 => exact fC3 ⟨14, by decide⟩
  | of729_680 => exact fC3 ⟨15, by decide⟩
  | of729_383 => exact fC4 ⟨0, by decide⟩
  | of729_221 => exact fC4 ⟨1, by decide⟩
  | of729_14 => exact fC4 ⟨2, by decide⟩
  | of729_251 => exact fC4 ⟨3, by decide⟩
  | of729_494 => exact fC4 ⟨4, by decide⟩
  | of729_152 => exact fC4 ⟨5, by decide⟩
  | of729_269 => exact fC4 ⟨6, by decide⟩
  | of2187_828 => exact fC4 ⟨7, by decide⟩
  | of2187_1368 => exact fC4 ⟨8, by decide⟩
  | of2187_2097 => exact fC4 ⟨9, by decide⟩
  | of2187_1380 => exact fC4 ⟨10, by decide⟩
  | of2187_138 => exact fC4 ⟨11, by decide⟩
  | of2187_741 => exact fC4 ⟨12, by decide⟩
  | of2187_372 => exact fC4 ⟨13, by decide⟩
  | of2187_1830 => exact fC4 ⟨14, by decide⟩
  | of2187_318 => exact fC4 ⟨15, by decide⟩
  | of2187_1776 => exact fC5 ⟨0, by decide⟩
  | of2187_1290 => exact fC5 ⟨1, by decide⟩
  | of2187_1572 => exact fC5 ⟨2, by decide⟩
  | of2187_1329 => exact fC5 ⟨3, by decide⟩
  | of2187_15 => exact fC5 ⟨4, by decide⟩
  | of2187_744 => exact fC5 ⟨5, by decide⟩
  | of2187_1230 => exact fC5 ⟨6, by decide⟩
  | of2187_91 => exact fC5 ⟨7, by decide⟩
  | of2187_820 => exact fC5 ⟨8, by decide⟩
  | of2187_976 => exact fC5 ⟨9, by decide⟩
  | of2187_1705 => exact fC5 ⟨10, by decide⟩
  | of2187_49 => exact fC5 ⟨11, by decide⟩
  | of2187_778 => exact fC5 ⟨12, by decide⟩
  | of2187_292 => exact fC5 ⟨13, by decide⟩
  | of2187_805 => exact fC5 ⟨14, by decide⟩
  | of2187_70 => exact fC5 ⟨15, by decide⟩
  | of2187_646 => exact fC6 ⟨0, by decide⟩
  | of2187_1375 => exact fC6 ⟨1, by decide⟩
  | of2187_2104 => exact fC6 ⟨2, by decide⟩
  | of2187_785 => exact fC6 ⟨3, by decide⟩
  | of2187_542 => exact fC6 ⟨4, by decide⟩
  | of2187_506 => exact fC6 ⟨5, by decide⟩
  | of2187_1964 => exact fC6 ⟨6, by decide⟩
  | of2187_1991 => exact fC6 ⟨7, by decide⟩
  | of2187_1289 => exact fC6 ⟨8, by decide⟩
  | of2187_464 => exact fC6 ⟨9, by decide⟩
  | of2187_1922 => exact fC6 ⟨10, by decide⟩
  | of2187_1232 => exact fC6 ⟨11, by decide⟩
  | of2187_1160 => exact fC6 ⟨12, by decide⟩
  | of2187_1889 => exact fC6 ⟨13, by decide⟩
  | of6561_1476 => exact fC6 ⟨14, by decide⟩
  | of6561_1071 => exact fC6 ⟨15, by decide⟩
  | of6561_1800 => exact fC7 ⟨0, by decide⟩
  | of6561_3096 => exact fC7 ⟨1, by decide⟩
  | of6561_423 => exact fC7 ⟨2, by decide⟩
  | of6561_2610 => exact fC7 ⟨3, by decide⟩
  | of6561_4797 => exact fC7 ⟨4, by decide⟩
  | of6561_1881 => exact fC7 ⟨5, by decide⟩
  | of6561_2826 => exact fC7 ⟨6, by decide⟩
  | of6561_5013 => exact fC7 ⟨7, by decide⟩
  | of6561_1110 => exact fC7 ⟨8, by decide⟩
  | of6561_5844 => exact fC7 ⟨9, by decide⟩
  | of6561_5466 => exact fC7 ⟨10, by decide⟩
  | of6561_5421 => exact fC7 ⟨11, by decide⟩
  | of6561_561 => exact fC7 ⟨12, by decide⟩
  | of6561_4632 => exact fC7 ⟨13, by decide⟩
  | of6561_5361 => exact fC7 ⟨14, by decide⟩
  | of6561_2191 => exact fC7 ⟨15, by decide⟩
  | of6561_3649 => exact fC8 ⟨0, by decide⟩
  | of6561_5836 => exact fC8 ⟨1, by decide⟩
  | of6561_76 => exact fC8 ⟨2, by decide⟩
  | of6561_3721 => exact fC8 ⟨3, by decide⟩
  | of6561_5173 => exact fC8 ⟨4, by decide⟩
  | of6561_299 => exact fC8 ⟨5, by decide⟩
  | of6561_5402 => exact fC8 ⟨6, by decide⟩
  | of6561_1757 => exact fC8 ⟨7, by decide⟩
  | of6561_3458 => exact fC8 ⟨8, by decide⟩
  | of6561_749 => exact fC8 ⟨9, by decide⟩
  | of6561_4934 => exact fC8 ⟨10, by decide⟩
  | of6561_4205 => exact fC8 ⟨11, by decide⟩
  | of6561_2286 => exact fC8 ⟨12, by decide⟩
  | of6561_4473 => exact fC8 ⟨13, by decide⟩
  | of6561_1470 => exact fC8 ⟨14, by decide⟩
  | of6561_987 => exact fC8 ⟨15, by decide⟩
  | of6561_1462 => exact fC9 ⟨0, by decide⟩
  | of6561_2986 => exact fC9 ⟨1, by decide⟩
  | of6561_5123 => exact fC9 ⟨2, by decide⟩
  | of27_9 => exact fC9 ⟨3, by decide⟩
  | of27_13 => exact fC9 ⟨4, by decide⟩
  | of81_25 => exact fC9 ⟨5, by decide⟩
  | of81_37 => exact fC9 ⟨6, by decide⟩
  | of81_42 => exact fC9 ⟨7, by decide⟩
  | of81_58 => exact fC9 ⟨8, by decide⟩
  | of81_68 => exact fC9 ⟨9, by decide⟩
  | of81_80 => exact fC9 ⟨10, by decide⟩
  | of243_0 => exact fC9 ⟨11, by decide⟩
  | of243_1 => exact fC9 ⟨12, by decide⟩
  | of243_3 => exact fC9 ⟨13, by decide⟩
  | of243_7 => exact fC9 ⟨14, by decide⟩
  | of243_10 => exact fC9 ⟨15, by decide⟩
  | of243_11 => exact fC10 ⟨0, by decide⟩
  | of243_16 => exact fC10 ⟨1, by decide⟩
  | of243_23 => exact fC10 ⟨2, by decide⟩
  | of243_31 => exact fC10 ⟨3, by decide⟩
  | of243_32 => exact fC10 ⟨4, by decide⟩
  | of243_33 => exact fC10 ⟨5, by decide⟩
  | of243_38 => exact fC10 ⟨6, by decide⟩
  | of243_39 => exact fC10 ⟨7, by decide⟩
  | of243_43 => exact fC10 ⟨8, by decide⟩
  | of243_44 => exact fC10 ⟨9, by decide⟩
  | of243_48 => exact fC10 ⟨10, by decide⟩
  | of243_62 => exact fC10 ⟨11, by decide⟩
  | of243_77 => exact fC10 ⟨12, by decide⟩
  | of243_78 => exact fC10 ⟨13, by decide⟩
  | of243_81 => exact fC10 ⟨14, by decide⟩
  | of243_83 => exact fC10 ⟨15, by decide⟩
  | of243_84 => exact fC11 ⟨0, by decide⟩
  | of243_88 => exact fC11 ⟨1, by decide⟩
  | of243_95 => exact fC11 ⟨2, by decide⟩
  | of243_101 => exact fC11 ⟨3, by decide⟩
  | of243_104 => exact fC11 ⟨4, by decide⟩
  | of243_107 => exact fC11 ⟨5, by decide⟩
  | of243_112 => exact fC11 ⟨6, by decide⟩
  | of243_113 => exact fC11 ⟨7, by decide⟩
  | of243_125 => exact fC11 ⟨8, by decide⟩
  | of243_126 => exact fC11 ⟨9, by decide⟩
  | of243_131 => exact fC11 ⟨10, by decide⟩
  | of243_136 => exact fC11 ⟨11, by decide⟩
  | of243_142 => exact fC11 ⟨12, by decide⟩
  | of243_147 => exact fC11 ⟨13, by decide⟩
  | of243_162 => exact fC11 ⟨14, by decide⟩
  | of243_164 => exact fC11 ⟨15, by decide⟩
  | of243_167 => exact fC12 ⟨0, by decide⟩
  | of243_169 => exact fC12 ⟨1, by decide⟩
  | of243_172 => exact fC12 ⟨2, by decide⟩
  | of243_178 => exact fC12 ⟨3, by decide⟩
  | of243_182 => exact fC12 ⟨4, by decide⟩
  | of243_183 => exact fC12 ⟨5, by decide⟩
  | of243_185 => exact fC12 ⟨6, by decide⟩
  | of243_193 => exact fC12 ⟨7, by decide⟩
  | of243_195 => exact fC12 ⟨8, by decide⟩
  | of243_200 => exact fC12 ⟨9, by decide⟩
  | of243_205 => exact fC12 ⟨10, by decide⟩
  | of243_207 => exact fC12 ⟨11, by decide⟩
  | of243_210 => exact fC12 ⟨12, by decide⟩
  | of243_212 => exact fC12 ⟨13, by decide⟩
  | of243_213 => exact fC12 ⟨14, by decide⟩
  | of243_223 => exact fC12 ⟨15, by decide⟩
  | of243_234 => exact fC13 ⟨0, by decide⟩
  | of243_240 => exact fC13 ⟨1, by decide⟩
  | of729_2 => exact fC13 ⟨2, by decide⟩
  | of729_6 => exact fC13 ⟨3, by decide⟩
  | of729_8 => exact fC13 ⟨4, by decide⟩
  | of729_17 => exact fC13 ⟨5, by decide⟩
  | of729_26 => exact fC13 ⟨6, by decide⟩
  | of729_34 => exact fC13 ⟨7, by decide⟩
  | of729_50 => exact fC13 ⟨8, by decide⟩
  | of729_54 => exact fC13 ⟨9, by decide⟩
  | of729_57 => exact fC13 ⟨10, by decide⟩
  | of729_61 => exact fC13 ⟨11, by decide⟩
  | of729_71 => exact fC13 ⟨12, by decide⟩
  | of729_75 => exact fC13 ⟨13, by decide⟩
  | of729_79 => exact fC13 ⟨14, by decide⟩
  | of729_87 => exact fC13 ⟨15, by decide⟩
  | of729_96 => exact fC14 ⟨0, by decide⟩
  | of729_110 => exact fC14 ⟨1, by decide⟩
  | of729_111 => exact fC14 ⟨2, by decide⟩
  | of729_132 => exact fC14 ⟨3, by decide⟩
  | of729_135 => exact fC14 ⟨4, by decide⟩
  | of729_140 => exact fC14 ⟨5, by decide⟩
  | of729_143 => exact fC14 ⟨6, by decide⟩
  | of729_151 => exact fC14 ⟨7, by decide⟩
  | of729_153 => exact fC14 ⟨8, by decide⟩
  | of729_156 => exact fC14 ⟨9, by decide⟩
  | of729_163 => exact fC14 ⟨10, by decide⟩
  | of729_165 => exact fC14 ⟨11, by decide⟩
  | of729_168 => exact fC14 ⟨12, by decide⟩
  | of729_174 => exact fC14 ⟨13, by decide⟩
  | of729_176 => exact fC14 ⟨14, by decide⟩
  | of729_179 => exact fC14 ⟨15, by decide⟩
  | of729_188 => exact fC15 ⟨0, by decide⟩
  | of729_192 => exact fC15 ⟨1, by decide⟩
  | of729_196 => exact fC15 ⟨2, by decide⟩
  | of729_216 => exact fC15 ⟨3, by decide⟩
  | of729_232 => exact fC15 ⟨4, by decide⟩
  | of729_245 => exact fC15 ⟨5, by decide⟩
  | of729_249 => exact fC15 ⟨6, by decide⟩
  | of729_257 => exact fC15 ⟨7, by decide⟩
  | of729_260 => exact fC15 ⟨8, by decide⟩
  | of729_261 => exact fC15 ⟨9, by decide⟩
  | of729_264 => exact fC15 ⟨10, by decide⟩
  | of729_277 => exact fC15 ⟨11, by decide⟩
  | of729_293 => exact fC15 ⟨12, by decide⟩
  | of729_300 => exact fC15 ⟨13, by decide⟩
  | of729_304 => exact fC15 ⟨14, by decide⟩
  | of729_313 => exact fC15 ⟨15, by decide⟩
  | of729_314 => exact fC16 ⟨0, by decide⟩
  | of729_319 => exact fC16 ⟨1, by decide⟩
  | of729_322 => exact fC16 ⟨2, by decide⟩
  | of729_334 => exact fC16 ⟨3, by decide⟩
  | of729_336 => exact fC16 ⟨4, by decide⟩
  | of729_339 => exact fC16 ⟨5, by decide⟩
  | of729_353 => exact fC16 ⟨6, by decide⟩
  | of729_354 => exact fC16 ⟨7, by decide⟩
  | of729_357 => exact fC16 ⟨8, by decide⟩
  | of729_378 => exact fC16 ⟨9, by decide⟩
  | of729_386 => exact fC16 ⟨10, by decide⟩
  | of729_394 => exact fC16 ⟨11, by decide⟩
  | of729_395 => exact fC16 ⟨12, by decide⟩
  | of729_396 => exact fC16 ⟨13, by decide⟩
  | of729_402 => exact fC16 ⟨14, by decide⟩
  | of729_403 => exact fC16 ⟨15, by decide⟩
  | of729_406 => exact fC17 ⟨0, by decide⟩
  | of729_411 => exact fC17 ⟨1, by decide⟩
  | of729_419 => exact fC17 ⟨2, by decide⟩
  | of729_422 => exact fC17 ⟨3, by decide⟩
  | of729_434 => exact fC17 ⟨4, by decide⟩
  | of729_435 => exact fC17 ⟨5, by decide⟩
  | of729_437 => exact fC17 ⟨6, by decide⟩
  | of729_439 => exact fC17 ⟨7, by decide⟩
  | of729_459 => exact fC17 ⟨8, by decide⟩
  | of729_461 => exact fC17 ⟨9, by decide⟩
  | of729_475 => exact fC17 ⟨10, by decide⟩
  | of729_480 => exact fC17 ⟨11, by decide⟩
  | of729_484 => exact fC17 ⟨12, by decide⟩
  | of729_488 => exact fC17 ⟨13, by decide⟩
  | of729_500 => exact fC17 ⟨14, by decide⟩
  | of729_504 => exact fC17 ⟨15, by decide⟩
  | of729_507 => exact fC18 ⟨0, by decide⟩
  | of729_512 => exact fC18 ⟨1, by decide⟩
  | of729_520 => exact fC18 ⟨2, by decide⟩
  | of729_535 => exact fC18 ⟨3, by decide⟩
  | of729_536 => exact fC18 ⟨4, by decide⟩
  | of729_540 => exact fC18 ⟨5, by decide⟩
  | of729_543 => exact fC18 ⟨6, by decide⟩
  | of729_547 => exact fC18 ⟨7, by decide⟩
  | of729_556 => exact fC18 ⟨8, by decide⟩
  | of729_557 => exact fC18 ⟨9, by decide⟩
  | of729_562 => exact fC18 ⟨10, by decide⟩
  | of729_571 => exact fC18 ⟨11, by decide⟩
  | of729_577 => exact fC18 ⟨12, by decide⟩
  | of729_579 => exact fC18 ⟨13, by decide⟩
  | of729_596 => exact fC18 ⟨14, by decide⟩
  | of729_597 => exact fC18 ⟨15, by decide⟩
  | of729_606 => exact fC19 ⟨0, by decide⟩
  | of729_614 => exact fC19 ⟨1, by decide⟩
  | of729_615 => exact fC19 ⟨2, by decide⟩
  | of729_618 => exact fC19 ⟨3, by decide⟩
  | of729_621 => exact fC19 ⟨4, by decide⟩
  | of729_624 => exact fC19 ⟨5, by decide⟩
  | of729_626 => exact fC19 ⟨6, by decide⟩
  | of729_629 => exact fC19 ⟨7, by decide⟩
  | of729_637 => exact fC19 ⟨8, by decide⟩
  | of729_638 => exact fC19 ⟨9, by decide⟩
  | of729_642 => exact fC19 ⟨10, by decide⟩
  | of729_649 => exact fC19 ⟨11, by decide⟩
  | of729_654 => exact fC19 ⟨12, by decide⟩
  | of729_662 => exact fC19 ⟨13, by decide⟩
  | of729_663 => exact fC19 ⟨14, by decide⟩
  | of729_665 => exact fC19 ⟨15, by decide⟩
  | of729_677 => exact fC20 ⟨0, by decide⟩
  | of729_678 => exact fC20 ⟨1, by decide⟩
  | of729_682 => exact fC20 ⟨2, by decide⟩
  | of729_695 => exact fC20 ⟨3, by decide⟩
  | of729_718 => exact fC20 ⟨4, by decide⟩
  | of729_723 => exact fC20 ⟨5, by decide⟩
  | of729_727 => exact fC20 ⟨6, by decide⟩
  | of2187_12 => exact fC20 ⟨7, by decide⟩
  | of2187_18 => exact fC20 ⟨8, by decide⟩
  | of2187_20 => exact fC20 ⟨9, by decide⟩
  | of2187_114 => exact fC20 ⟨10, by decide⟩
  | of2187_129 => exact fC20 ⟨11, by decide⟩
  | of2187_159 => exact fC20 ⟨12, by decide⟩
  | of2187_237 => exact fC20 ⟨13, by decide⟩
  | of2187_247 => exact fC20 ⟨14, by decide⟩
  | of2187_363 => exact fC20 ⟨15, by decide⟩
  | of2187_371 => exact fC21 ⟨0, by decide⟩
  | of2187_375 => exact fC21 ⟨1, by decide⟩
  | of2187_381 => exact fC21 ⟨2, by decide⟩
  | of2187_490 => exact fC21 ⟨3, by decide⟩
  | of2187_503 => exact fC21 ⟨4, by decide⟩
  | of2187_533 => exact fC21 ⟨5, by decide⟩
  | of2187_582 => exact fC21 ⟨6, by decide⟩
  | of2187_651 => exact fC21 ⟨7, by decide⟩
  | of2187_674 => exact fC21 ⟨8, by decide⟩
  | of2187_707 => exact fC21 ⟨9, by decide⟩
  | of2187_733 => exact fC21 ⟨10, by decide⟩
  | of2187_747 => exact fC21 ⟨11, by decide⟩
  | of2187_867 => exact fC21 ⟨12, by decide⟩
  | of2187_888 => exact fC21 ⟨13, by decide⟩
  | of2187_966 => exact fC21 ⟨14, by decide⟩
  | of2187_1019 => exact fC21 ⟨15, by decide⟩
  | of2187_1101 => exact fC22 ⟨0, by decide⟩
  | of2187_1104 => exact fC22 ⟨1, by decide⟩
  | of2187_1152 => exact fC22 ⟨2, by decide⟩
  | of2187_1193 => exact fC22 ⟨3, by decide⟩
  | of2187_1219 => exact fC22 ⟨4, by decide⟩
  | of2187_1235 => exact fC22 ⟨5, by decide⟩
  | of2187_1262 => exact fC22 ⟨6, by decide⟩
  | of2187_1311 => exact fC22 ⟨7, by decide⟩
  | of2187_1403 => exact fC22 ⟨8, by decide⟩
  | of2187_1431 => exact fC22 ⟨9, by decide⟩
  | of2187_1436 => exact fC22 ⟨10, by decide⟩
  | of2187_1473 => exact fC22 ⟨11, by decide⟩
  | of2187_1507 => exact fC22 ⟨12, by decide⟩
  | of2187_1514 => exact fC22 ⟨13, by decide⟩
  | of2187_1528 => exact fC22 ⟨14, by decide⟩
  | of2187_1549 => exact fC22 ⟨15, by decide⟩
  | of2187_1557 => exact fC23 ⟨0, by decide⟩
  | of2187_1587 => exact fC23 ⟨1, by decide⟩
  | of2187_1596 => exact fC23 ⟨2, by decide⟩
  | of2187_1638 => exact fC23 ⟨3, by decide⟩
  | of2187_1721 => exact fC23 ⟨4, by decide⟩
  | of2187_1748 => exact fC23 ⟨5, by decide⟩
  | of2187_1750 => exact fC23 ⟨6, by decide⟩
  | of2187_1821 => exact fC23 ⟨7, by decide⟩
  | of2187_1829 => exact fC23 ⟨8, by decide⟩
  | of2187_1833 => exact fC23 ⟨9, by decide⟩
  | of2187_1839 => exact fC23 ⟨10, by decide⟩
  | of2187_1948 => exact fC23 ⟨11, by decide⟩
  | of2187_1961 => exact fC23 ⟨12, by decide⟩
  | of2187_2019 => exact fC23 ⟨13, by decide⟩
  | of2187_2040 => exact fC23 ⟨14, by decide⟩
  | of2187_2058 => exact fC23 ⟨15, by decide⟩
  | of2187_2109 => exact fC24 ⟨0, by decide⟩
  | of2187_2132 => exact fC24 ⟨1, by decide⟩
  | of2187_2160 => exact fC24 ⟨2, by decide⟩
  | of2187_2165 => exact fC24 ⟨3, by decide⟩
  | of6561_4 => exact fC24 ⟨4, by decide⟩
  | of6561_99 => exact fC24 ⟨5, by decide⟩
  | of6561_258 => exact fC24 ⟨6, by decide⟩
  | of6561_1021 => exact fC24 ⟨7, by decide⟩
  | of6561_1047 => exact fC24 ⟨8, by decide⟩
  | of6561_1271 => exact fC24 ⟨9, by decide⟩
  | of6561_1534 => exact fC24 ⟨10, by decide⟩
  | of6561_2018 => exact fC24 ⟨11, by decide⟩
  | of6561_2263 => exact fC24 ⟨12, by decide⟩
  | of6561_2445 => exact fC24 ⟨13, by decide⟩
  | of6561_2747 => exact fC24 ⟨14, by decide⟩
  | of6561_2936 => exact fC24 ⟨15, by decide⟩
  | of6561_3174 => exact fC25 ⟨0, by decide⟩
  | of6561_3234 => exact fC25 ⟨1, by decide⟩
  | of6561_3297 => exact fC25 ⟨2, by decide⟩
  | of6561_3663 => exact fC25 ⟨3, by decide⟩
  | of6561_3944 => exact fC25 ⟨4, by decide⟩
  | of6561_3987 => exact fC25 ⟨5, by decide⟩
  | of6561_4378 => exact fC25 ⟨6, by decide⟩
  | of6561_4450 => exact fC25 ⟨7, by decide⟩
  | of6561_4805 => exact fC25 ⟨8, by decide⟩
  | of6561_4935 => exact fC25 ⟨9, by decide⟩
  | of6561_5283 => exact fC25 ⟨10, by decide⟩
  | of6561_5395 => exact fC25 ⟨11, by decide⟩
  | of6561_5484 => exact fC25 ⟨12, by decide⟩
  | of6561_5850 => exact fC25 ⟨13, by decide⟩
  | of6561_6131 => exact fC25 ⟨14, by decide⟩
  | of6561_6374 => exact fC25 ⟨15, by decide⟩
  | of6561_6392 => exact fC26 ⟨0, by decide⟩
  | of81_19 => exact fC26 ⟨1, by decide⟩
  | of81_46 => exact fC26 ⟨2, by decide⟩
  | of81_73 => exact fC26 ⟨3, by decide⟩
  | of243_24 => exact fC26 ⟨4, by decide⟩
  | of243_41 => exact fC26 ⟨5, by decide⟩
  | of243_65 => exact fC26 ⟨6, by decide⟩
  | of243_116 => exact fC26 ⟨7, by decide⟩
  | of243_122 => exact fC26 ⟨8, by decide⟩
  | of243_146 => exact fC26 ⟨9, by decide⟩
  | of243_186 => exact fC26 ⟨10, by decide⟩
  | of243_197 => exact fC26 ⟨11, by decide⟩
  | of243_203 => exact fC26 ⟨12, by decide⟩
  | of243_222 => exact fC26 ⟨13, by decide⟩
  | of243_227 => exact fC26 ⟨14, by decide⟩
  | of729_5 => exact fC26 ⟨15, by decide⟩
  | of729_45 => exact fC27 ⟨0, by decide⟩
  | of729_59 => exact fC27 ⟨1, by decide⟩
  | of729_72 => exact fC27 ⟨2, by decide⟩
  | of729_86 => exact fC27 ⟨3, by decide⟩
  | of729_92 => exact fC27 ⟨4, by decide⟩
  | of729_98 => exact fC27 ⟨5, by decide⟩
  | of729_124 => exact fC27 ⟨6, by decide⟩
  | of729_155 => exact fC27 ⟨7, by decide⟩
  | of729_166 => exact fC27 ⟨8, by decide⟩
  | of729_170 => exact fC27 ⟨9, by decide⟩
  | of729_173 => exact fC27 ⟨10, by decide⟩
  | of729_219 => exact fC27 ⟨11, by decide⟩
  | of729_233 => exact fC27 ⟨12, by decide⟩
  | of729_248 => exact fC27 ⟨13, by decide⟩
  | of729_288 => exact fC27 ⟨14, by decide⟩
  | of729_302 => exact fC27 ⟨15, by decide⟩
  | of729_315 => exact fC28 ⟨0, by decide⟩
  | of729_329 => exact fC28 ⟨1, by decide⟩
  | of729_335 => exact fC28 ⟨2, by decide⟩
  | of729_341 => exact fC28 ⟨3, by decide⟩
  | of729_358 => exact fC28 ⟨4, by decide⟩
  | of729_367 => exact fC28 ⟨5, by decide⟩
  | of729_398 => exact fC28 ⟨6, by decide⟩
  | of729_409 => exact fC28 ⟨7, by decide⟩
  | of729_416 => exact fC28 ⟨8, by decide⟩
  | of729_462 => exact fC28 ⟨9, by decide⟩
  | of729_476 => exact fC28 ⟨10, by decide⟩
  | of729_491 => exact fC28 ⟨11, by decide⟩
  | of729_531 => exact fC28 ⟨12, by decide⟩
  | of729_558 => exact fC28 ⟨13, by decide⟩
  | of729_572 => exact fC28 ⟨14, by decide⟩
  | of729_578 => exact fC28 ⟨15, by decide⟩
  | of729_584 => exact fC29 ⟨0, by decide⟩
  | of729_610 => exact fC29 ⟨1, by decide⟩
  | of729_641 => exact fC29 ⟨2, by decide⟩
  | of729_652 => exact fC29 ⟨3, by decide⟩
  | of729_656 => exact fC29 ⟨4, by decide⟩
  | of729_659 => exact fC29 ⟨5, by decide⟩
  | of729_705 => exact fC29 ⟨6, by decide⟩
  | of729_719 => exact fC29 ⟨7, by decide⟩
  | of2187_21 => exact fC29 ⟨8, by decide⟩
  | of2187_317 => exact fC29 ⟨9, by decide⟩
  | of2187_492 => exact fC29 ⟨10, by decide⟩
  | of2187_666 => exact fC29 ⟨11, by decide⟩
  | of2187_724 => exact fC29 ⟨12, by decide⟩
  | of2187_750 => exact fC29 ⟨13, by decide⟩
  | of2187_849 => exact fC29 ⟨14, by decide⟩
  | of2187_889 => exact fC29 ⟨15, by decide⟩
  | of2187_920 => exact fC30 ⟨0, by decide⟩
  | of2187_1046 => exact fC30 ⟨1, by decide⟩
  | of2187_1395 => exact fC30 ⟨2, by decide⟩
  | of2187_1453 => exact fC30 ⟨3, by decide⟩
  | of2187_1479 => exact fC30 ⟨4, by decide⟩
  | of2187_1578 => exact fC30 ⟨5, by decide⟩
  | of2187_1618 => exact fC30 ⟨6, by decide⟩
  | of2187_1775 => exact fC30 ⟨7, by decide⟩
  | of2187_1950 => exact fC30 ⟨8, by decide⟩
  | of2187_2124 => exact fC30 ⟨9, by decide⟩
  | of2187_2182 => exact fC30 ⟨10, by decide⟩
  | of6561_263 => exact fC30 ⟨11, by decide⟩
  | of6561_290 => exact fC30 ⟨12, by decide⟩
  | of6561_342 => exact fC30 ⟨13, by decide⟩
  | of6561_600 => exact fC30 ⟨14, by decide⟩
  | of6561_843 => exact fC30 ⟨15, by decide⟩
  | of6561_858 => exact fC31 ⟨0, by decide⟩
  | of6561_1100 => exact fC31 ⟨1, by decide⟩
  | of6561_1617 => exact fC31 ⟨2, by decide⟩
  | of6561_1959 => exact fC31 ⟨3, by decide⟩
  | of6561_2367 => exact fC31 ⟨4, by decide⟩
  | of6561_2450 => exact fC31 ⟨5, by decide⟩
  | of6561_2477 => exact fC31 ⟨6, by decide⟩
  | of6561_2529 => exact fC31 ⟨7, by decide⟩
  | of6561_2787 => exact fC31 ⟨8, by decide⟩
  | of6561_2889 => exact fC31 ⟨9, by decide⟩
  | of6561_3045 => exact fC31 ⟨10, by decide⟩
  | of6561_3287 => exact fC31 ⟨11, by decide⟩
  | of6561_3665 => exact fC31 ⟨12, by decide⟩
  | of6561_4637 => exact fC31 ⟨13, by decide⟩
  | of6561_4664 => exact fC31 ⟨14, by decide⟩
  | of6561_4974 => exact fC31 ⟨15, by decide⟩
  | of6561_5076 => exact fC32 ⟨0, by decide⟩
  | of6561_5217 => exact fC32 ⟨1, by decide⟩
  | of6561_5232 => exact fC32 ⟨2, by decide⟩
  | of6561_5474 => exact fC32 ⟨3, by decide⟩
  | of6561_5852 => exact fC32 ⟨4, by decide⟩
  | of19683_431 => exact fC32 ⟨5, by decide⟩
  | of19683_501 => exact fC32 ⟨6, by decide⟩
  | of19683_560 => exact fC32 ⟨7, by decide⟩
  | of19683_639 => exact fC32 ⟨8, by decide⟩
  | of19683_799 => exact fC32 ⟨9, by decide⟩
  | of19683_1028 => exact fC32 ⟨10, by decide⟩
  | of19683_1092 => exact fC32 ⟨11, by decide⟩
  | of19683_1695 => exact fC32 ⟨12, by decide⟩
  | of19683_2243 => exact fC32 ⟨13, by decide⟩
  | of19683_2618 => exact fC32 ⟨14, by decide⟩
  | of19683_2748 => exact fC32 ⟨15, by decide⟩
  | of19683_3208 => exact fC33 ⟨0, by decide⟩
  | of19683_3215 => exact fC33 ⟨1, by decide⟩
  | of19683_3258 => exact fC33 ⟨2, by decide⟩
  | of19683_3279 => exact fC33 ⟨3, by decide⟩
  | of19683_3657 => exact fC33 ⟨4, by decide⟩
  | of19683_3882 => exact fC33 ⟨5, by decide⟩
  | of19683_3903 => exact fC33 ⟨6, by decide⟩
  | of19683_4068 => exact fC33 ⟨7, by decide⟩
  | of19683_4430 => exact fC33 ⟨8, by decide⟩
  | of19683_4875 => exact fC33 ⟨9, by decide⟩
  | of19683_5445 => exact fC33 ⟨10, by decide⟩
  | of19683_5645 => exact fC33 ⟨11, by decide⟩
  | of19683_5908 => exact fC33 ⟨12, by decide⟩
  | of19683_6069 => exact fC33 ⟨13, by decide⟩
  | of19683_6174 => exact fC33 ⟨14, by decide⟩
  | of19683_6255 => exact fC33 ⟨15, by decide⟩
  | of19683_6617 => exact fC34 ⟨0, by decide⟩
  | of19683_6992 => exact fC34 ⟨1, by decide⟩
  | of19683_7062 => exact fC34 ⟨2, by decide⟩
  | of19683_7121 => exact fC34 ⟨3, by decide⟩
  | of19683_7200 => exact fC34 ⟨4, by decide⟩
  | of19683_7360 => exact fC34 ⟨5, by decide⟩
  | of19683_7470 => exact fC34 ⟨6, by decide⟩
  | of19683_7589 => exact fC34 ⟨7, by decide⟩
  | of19683_7653 => exact fC34 ⟨8, by decide⟩
  | of19683_8256 => exact fC34 ⟨9, by decide⟩
  | of19683_8277 => exact fC34 ⟨10, by decide⟩
  | of19683_8804 => exact fC34 ⟨11, by decide⟩
  | of19683_9179 => exact fC34 ⟨12, by decide⟩
  | of19683_9249 => exact fC34 ⟨13, by decide⟩
  | of19683_9309 => exact fC34 ⟨14, by decide⟩
  | of19683_9776 => exact fC34 ⟨15, by decide⟩
  | of19683_9840 => exact fC35 ⟨0, by decide⟩
  | of19683_10218 => exact fC35 ⟨1, by decide⟩
  | of19683_10443 => exact fC35 ⟨2, by decide⟩
  | of19683_10464 => exact fC35 ⟨3, by decide⟩
  | of19683_10629 => exact fC35 ⟨4, by decide⟩
  | of19683_10748 => exact fC35 ⟨5, by decide⟩
  | of19683_10991 => exact fC35 ⟨6, by decide⟩
  | of19683_11436 => exact fC35 ⟨7, by decide⟩
  | of19683_12006 => exact fC35 ⟨8, by decide⟩
  | of19683_12206 => exact fC35 ⟨9, by decide⟩
  | of19683_12469 => exact fC35 ⟨10, by decide⟩
  | of19683_12630 => exact fC35 ⟨11, by decide⟩
  | of19683_12735 => exact fC35 ⟨12, by decide⟩
  | of19683_12816 => exact fC35 ⟨13, by decide⟩
  | of19683_13178 => exact fC35 ⟨14, by decide⟩
  | of19683_13553 => exact fC35 ⟨15, by decide⟩
  | of19683_13623 => exact fC36 ⟨0, by decide⟩
  | of19683_13682 => exact fC36 ⟨1, by decide⟩
  | of19683_13921 => exact fC36 ⟨2, by decide⟩
  | of19683_14150 => exact fC36 ⟨3, by decide⟩
  | of19683_14214 => exact fC36 ⟨4, by decide⟩
  | of19683_14817 => exact fC36 ⟨5, by decide⟩
  | of19683_15365 => exact fC36 ⟨6, by decide⟩
  | of19683_15608 => exact fC36 ⟨7, by decide⟩
  | of19683_15740 => exact fC36 ⟨8, by decide⟩
  | of19683_15810 => exact fC36 ⟨9, by decide⟩
  | of19683_15870 => exact fC36 ⟨10, by decide⟩
  | of19683_16337 => exact fC36 ⟨11, by decide⟩
  | of19683_16380 => exact fC36 ⟨12, by decide⟩
  | of19683_16401 => exact fC36 ⟨13, by decide⟩
  | of19683_16779 => exact fC36 ⟨14, by decide⟩
  | of19683_17004 => exact fC36 ⟨15, by decide⟩
  | of19683_17190 => exact fC37 ⟨0, by decide⟩
  | of19683_17552 => exact fC37 ⟨1, by decide⟩
  | of19683_17795 => exact fC37 ⟨2, by decide⟩
  | of19683_17997 => exact fC37 ⟨3, by decide⟩
  | of19683_18567 => exact fC37 ⟨4, by decide⟩
  | of19683_18767 => exact fC37 ⟨5, by decide⟩
  | of19683_19030 => exact fC37 ⟨6, by decide⟩
  | of19683_19191 => exact fC37 ⟨7, by decide⟩
  | of19683_19212 => exact fC37 ⟨8, by decide⟩
  | of19683_19296 => exact fC37 ⟨9, by decide⟩
  | of19683_19377 => exact fC37 ⟨10, by decide⟩
  | of729_35 => exact fC37 ⟨11, by decide⟩
  | of729_60 => exact fC37 ⟨12, by decide⟩
  | of729_105 => exact fC37 ⟨13, by decide⟩
  | of729_141 => exact fC37 ⟨14, by decide⟩
  | of729_278 => exact fC37 ⟨15, by decide⟩
  | of729_303 => exact fC38 ⟨0, by decide⟩
  | of729_348 => exact fC38 ⟨1, by decide⟩
  | of729_384 => exact fC38 ⟨2, by decide⟩
  | of729_521 => exact fC38 ⟨3, by decide⟩
  | of729_546 => exact fC38 ⟨4, by decide⟩
  | of729_591 => exact fC38 ⟨5, by decide⟩
  | of729_627 => exact fC38 ⟨6, by decide⟩
  | of2187_115 => exact fC38 ⟨7, by decide⟩
  | of2187_545 => exact fC38 ⟨8, by decide⟩
  | of2187_601 => exact fC38 ⟨9, by decide⟩
  | of2187_844 => exact fC38 ⟨10, by decide⟩
  | of2187_1142 => exact fC38 ⟨11, by decide⟩
  | of2187_1274 => exact fC38 ⟨12, by decide⟩
  | of2187_1330 => exact fC38 ⟨13, by decide⟩
  | of2187_1573 => exact fC38 ⟨14, by decide⟩
  | of2187_2059 => exact fC38 ⟨15, by decide⟩
  | of6561_160 => exact fC39 ⟨0, by decide⟩
  | of6561_191 => exact fC39 ⟨1, by decide⟩
  | of6561_1649 => exact fC39 ⟨2, by decide⟩
  | of6561_2307 => exact fC39 ⟨3, by decide⟩
  | of6561_2378 => exact fC39 ⟨4, by decide⟩
  | of6561_3408 => exact fC39 ⟨5, by decide⟩
  | of6561_3836 => exact fC39 ⟨6, by decide⟩
  | of6561_4494 => exact fC39 ⟨7, by decide⟩
  | of6561_4534 => exact fC39 ⟨8, by decide⟩
  | of6561_4565 => exact fC39 ⟨9, by decide⟩
  | of6561_5595 => exact fC39 ⟨10, by decide⟩
  | of6561_6023 => exact fC39 ⟨11, by decide⟩
  | of19683_180 => exact fC39 ⟨12, by decide⟩
  | of19683_702 => exact fC39 ⟨13, by decide⟩
  | of19683_992 => exact fC39 ⟨14, by decide⟩
  | of19683_1478 => exact fC39 ⟨15, by decide⟩
  | of19683_3030 => exact fC40 ⟨0, by decide⟩
  | of19683_3804 => exact fC40 ⟨1, by decide⟩
  | of19683_4146 => exact fC40 ⟨2, by decide⟩
  | of19683_4554 => exact fC40 ⟨3, by decide⟩
  | of19683_4716 => exact fC40 ⟨4, by decide⟩
  | of19683_5991 => exact fC40 ⟨5, by decide⟩
  | of19683_6333 => exact fC40 ⟨6, by decide⟩
  | of19683_6741 => exact fC40 ⟨7, by decide⟩
  | of19683_7263 => exact fC40 ⟨8, by decide⟩
  | of19683_7553 => exact fC40 ⟨9, by decide⟩
  | of19683_8039 => exact fC40 ⟨10, by decide⟩
  | of19683_9591 => exact fC40 ⟨11, by decide⟩
  | of19683_10365 => exact fC40 ⟨12, by decide⟩
  | of19683_10707 => exact fC40 ⟨13, by decide⟩
  | of19683_11115 => exact fC40 ⟨14, by decide⟩
  | of19683_11277 => exact fC40 ⟨15, by decide⟩
  | of19683_12552 => exact fC41 ⟨0, by decide⟩
  | of19683_12894 => exact fC41 ⟨1, by decide⟩
  | of19683_13302 => exact fC41 ⟨2, by decide⟩
  | of19683_13824 => exact fC41 ⟨3, by decide⟩
  | of19683_14114 => exact fC41 ⟨4, by decide⟩
  | of19683_16152 => exact fC41 ⟨5, by decide⟩
  | of19683_16301 => exact fC41 ⟨6, by decide⟩
  | of19683_16926 => exact fC41 ⟨7, by decide⟩
  | of19683_17268 => exact fC41 ⟨8, by decide⟩
  | of19683_17676 => exact fC41 ⟨9, by decide⟩
  | of19683_17838 => exact fC41 ⟨10, by decide⟩
  | of19683_18488 => exact fC41 ⟨11, by decide⟩
  | of19683_19113 => exact fC41 ⟨12, by decide⟩
  | of19683_19455 => exact fC41 ⟨13, by decide⟩
  | of59049_56 => exact fC41 ⟨14, by decide⟩
  | of59049_909 => exact fC41 ⟨15, by decide⟩
  | of59049_1716 => exact fC42 ⟨0, by decide⟩
  | of59049_2000 => exact fC42 ⟨1, by decide⟩
  | of59049_2486 => exact fC42 ⟨2, by decide⟩
  | of59049_2688 => exact fC42 ⟨3, by decide⟩
  | of59049_4187 => exact fC42 ⟨4, by decide⟩
  | of59049_4673 => exact fC42 ⟨5, by decide⟩
  | of59049_6090 => exact fC42 ⟨6, by decide⟩
  | of59049_8561 => exact fC42 ⟨7, by decide⟩
  | of59049_9047 => exact fC42 ⟨8, by decide⟩
  | of59049_9769 => exact fC42 ⟨9, by decide⟩
  | of59049_9819 => exact fC42 ⟨10, by decide⟩
  | of59049_11234 => exact fC42 ⟨11, by decide⟩
  | of59049_12651 => exact fC42 ⟨12, by decide⟩
  | of59049_13761 => exact fC42 ⟨13, by decide⟩
  | of59049_14031 => exact fC42 ⟨14, by decide⟩
  | of59049_14838 => exact fC42 ⟨15, by decide⟩
  | of59049_15122 => exact fC43 ⟨0, by decide⟩
  | of59049_16330 => exact fC43 ⟨1, by decide⟩
  | of59049_17025 => exact fC43 ⟨2, by decide⟩
  | of59049_17309 => exact fC43 ⟨3, by decide⟩
  | of59049_19739 => exact fC43 ⟨4, by decide⟩
  | of59049_20592 => exact fC43 ⟨5, by decide⟩
  | of59049_21399 => exact fC43 ⟨6, by decide⟩
  | of59049_21683 => exact fC43 ⟨7, by decide⟩
  | of59049_22169 => exact fC43 ⟨8, by decide⟩
  | of59049_22371 => exact fC43 ⟨9, by decide⟩
  | of59049_23870 => exact fC43 ⟨10, by decide⟩
  | of59049_24356 => exact fC43 ⟨11, by decide⟩
  | of59049_25773 => exact fC43 ⟨12, by decide⟩
  | of59049_28244 => exact fC43 ⟨13, by decide⟩
  | of59049_28730 => exact fC43 ⟨14, by decide⟩
  | of59049_29452 => exact fC43 ⟨15, by decide⟩
  | of59049_29502 => exact fC44 ⟨0, by decide⟩
  | of59049_30917 => exact fC44 ⟨1, by decide⟩
  | of59049_32334 => exact fC44 ⟨2, by decide⟩
  | of59049_33444 => exact fC44 ⟨3, by decide⟩
  | of59049_33714 => exact fC44 ⟨4, by decide⟩
  | of59049_34521 => exact fC44 ⟨5, by decide⟩
  | of59049_34805 => exact fC44 ⟨6, by decide⟩
  | of59049_36013 => exact fC44 ⟨7, by decide⟩
  | of59049_36708 => exact fC44 ⟨8, by decide⟩
  | of59049_36992 => exact fC44 ⟨9, by decide⟩
  | of59049_39422 => exact fC44 ⟨10, by decide⟩
  | of59049_40275 => exact fC44 ⟨11, by decide⟩
  | of59049_41082 => exact fC44 ⟨12, by decide⟩
  | of59049_41366 => exact fC44 ⟨13, by decide⟩
  | of59049_41852 => exact fC44 ⟨14, by decide⟩
  | of59049_42054 => exact fC44 ⟨15, by decide⟩
  | of59049_43553 => exact fC45 ⟨0, by decide⟩
  | of59049_44039 => exact fC45 ⟨1, by decide⟩
  | of59049_45456 => exact fC45 ⟨2, by decide⟩
  | of59049_47927 => exact fC45 ⟨3, by decide⟩
  | of59049_48413 => exact fC45 ⟨4, by decide⟩
  | of59049_49135 => exact fC45 ⟨5, by decide⟩
  | of59049_49185 => exact fC45 ⟨6, by decide⟩
  | of59049_50600 => exact fC45 ⟨7, by decide⟩
  | of59049_52017 => exact fC45 ⟨8, by decide⟩
  | of59049_53127 => exact fC45 ⟨9, by decide⟩
  | of59049_53397 => exact fC45 ⟨10, by decide⟩
  | of59049_54204 => exact fC45 ⟨11, by decide⟩
  | of59049_54488 => exact fC45 ⟨12, by decide⟩
  | of59049_55696 => exact fC45 ⟨13, by decide⟩
  | of59049_56391 => exact fC45 ⟨14, by decide⟩
  | of59049_56675 => exact fC45 ⟨15, by decide⟩
  | of6561_2003 => exact fC46 ⟨0, by decide⟩
  | of6561_2600 => exact fC46 ⟨1, by decide⟩
  | of6561_4058 => exact fC46 ⟨2, by decide⟩
  | of6561_4787 => exact fC46 ⟨3, by decide⟩
  | of6561_6245 => exact fC46 ⟨4, by decide⟩
  | of6561_6377 => exact fC46 ⟨5, by decide⟩
  | of19683_120 => exact fC46 ⟨6, by decide⟩
  | of19683_1221 => exact fC46 ⟨7, by decide⟩
  | of19683_2347 => exact fC46 ⟨8, by decide⟩
  | of19683_6681 => exact fC46 ⟨9, by decide⟩
  | of19683_7782 => exact fC46 ⟨10, by decide⟩
  | of19683_8908 => exact fC46 ⟨11, by decide⟩
  | of19683_13242 => exact fC46 ⟨12, by decide⟩
  | of19683_14343 => exact fC46 ⟨13, by decide⟩
  | of19683_15469 => exact fC46 ⟨14, by decide⟩
  | of59049_3179 => exact fC46 ⟨15, by decide⟩
  | of59049_5366 => exact fC47 ⟨0, by decide⟩
  | of59049_9740 => exact fC47 ⟨1, by decide⟩
  | of59049_11927 => exact fC47 ⟨2, by decide⟩
  | of59049_14600 => exact fC47 ⟨3, by decide⟩
  | of59049_22862 => exact fC47 ⟨4, by decide⟩
  | of59049_25049 => exact fC47 ⟨5, by decide⟩
  | of59049_29423 => exact fC47 ⟨6, by decide⟩
  | of59049_31610 => exact fC47 ⟨7, by decide⟩
  | of59049_34283 => exact fC47 ⟨8, by decide⟩
  | of59049_42545 => exact fC47 ⟨9, by decide⟩
  | of59049_44732 => exact fC47 ⟨10, by decide⟩
  | of59049_49106 => exact fC47 ⟨11, by decide⟩
  | of59049_51293 => exact fC47 ⟨12, by decide⟩
  | of59049_53966 => exact fC47 ⟨13, by decide⟩
  | of19683_413 => exact fC47 ⟨14, by decide⟩
  | of19683_10751 => exact fC47 ⟨15, by decide⟩
  | of19683_14993 => exact fC48 ⟨0, by decide⟩
  | of59049_1871 => exact fC48 ⟨1, by decide⟩
  | of59049_4190 => exact fC48 ⟨2, by decide⟩
  | of59049_6974 => exact fC48 ⟨3, by decide⟩
  | of59049_8432 => exact fC48 ⟨4, by decide⟩
  | of59049_13535 => exact fC48 ⟨5, by decide⟩
  | of59049_17312 => exact fC48 ⟨6, by decide⟩
  | of59049_21554 => exact fC48 ⟨7, by decide⟩
  | of59049_23873 => exact fC48 ⟨8, by decide⟩
  | of59049_26657 => exact fC48 ⟨9, by decide⟩
  | of59049_28115 => exact fC48 ⟨10, by decide⟩
  | of59049_33218 => exact fC48 ⟨11, by decide⟩
  | of59049_36995 => exact fC48 ⟨12, by decide⟩
  | of59049_41237 => exact fC48 ⟨13, by decide⟩
  | of59049_43556 => exact fC48 ⟨14, by decide⟩
  | of59049_46340 => exact fC48 ⟨15, by decide⟩
  | of59049_47798 => exact fC49 ⟨0, by decide⟩
  | of59049_56678 => exact fC49 ⟨1, by decide⟩
  | of59049_52901 => exact fC49 ⟨2, by decide⟩
end

section
open Row314JointCheap

private def cL0 : ℕ → List Gate
  | 0 => book243_123
  | 1 => book729_13
  | 2 => book729_48
  | 3 => book729_67
  | 4 => book729_76
  | 5 => book729_87
  | 6 => book729_90
  | 7 => book729_114
  | 8 => book729_131
  | 9 => book729_170
  | 10 => book729_185
  | 11 => book729_212
  | 12 => book729_218
  | 13 => book729_220
  | 14 => book729_222
  | 15 => book729_256
  | 16 => book729_259
  | 17 => book729_357
  | 18 => book729_413
  | 19 => book729_548
  | _ => []
private theorem cC0 : ∀ i : Fin 20, gates (cL0 i.val)=true := by decide +kernel

private def cL1 : ℕ → List Gate
  | 0 => book729_600
  | 1 => book729_653
  | 2 => book729_656
  | 3 => book729_110
  | 4 => book6561_3669
  | 5 => book19683_6061
  | 6 => book19683_9545
  | 7 => book19683_11339
  | 8 => book19683_19383
  | 9 => book59049_1907
  | 10 => book59049_11040
  | 11 => book59049_13283
  | 12 => book59049_17342
  | 13 => book59049_28383
  | 14 => book59049_30996
  | 15 => book59049_34558
  | 16 => book59049_35429
  | 17 => book59049_39862
  | 18 => book59049_49315
  | 19 => book59049_49883
  | _ => []
private theorem cC1 : ∀ i : Fin 20, gates (cL1 i.val)=true := by decide +kernel

private def cL2 : ℕ → List Gate
  | 0 => book59049_50163
  | 1 => book177147_1320
  | 2 => book177147_26511
  | 3 => book177147_31299
  | 4 => book177147_31725
  | 5 => book177147_36158
  | 6 => book177147_36368
  | 7 => book177147_40591
  | 8 => book177147_45450
  | 9 => book177147_77120
  | 10 => book177147_90211
  | 11 => book177147_90845
  | 12 => book177147_90950
  | 13 => book177147_95065
  | 14 => book177147_95485
  | 15 => book177147_118716
  | 16 => book177147_125374
  | 17 => book177147_139886
  | 18 => book177147_142709
  | 19 => book177147_161154
  | _ => []
private theorem cC2 : ∀ i : Fin 20, gates (cL2 i.val)=true := by decide +kernel

private def cL3 : ℕ → List Gate
  | 0 => book531441_12771
  | 1 => book531441_39815
  | 2 => book531441_58166
  | 3 => book531441_60007
  | 4 => book531441_70251
  | 5 => book531441_106812
  | 6 => book531441_132630
  | 7 => book531441_139064
  | 8 => book531441_152207
  | 9 => book531441_194351
  | 10 => book531441_234304
  | 11 => book531441_243024
  | 12 => book531441_247398
  | 13 => book531441_258515
  | 14 => book531441_287941
  | 15 => book531441_288392
  | 16 => book531441_301344
  | 17 => book531441_347801
  | 18 => book531441_372923
  | 19 => book531441_375931
  | _ => []
private theorem cC3 : ∀ i : Fin 20, gates (cL3 i.val)=true := by decide +kernel

private def cL4 : ℕ → List Gate
  | 0 => book531441_422386
  | 1 => book531441_469824
  | 2 => book531441_469972
  | 3 => book531441_486890
  | 4 => book531441_508794
  | 5 => book1594323_58757
  | 6 => book1594323_69704
  | 7 => book1594323_125617
  | 8 => book1594323_136727
  | 9 => book1594323_180467
  | 10 => book1594323_190718
  | 11 => book1594323_216465
  | 12 => book1594323_229703
  | 13 => book1594323_240337
  | 14 => book1594323_251573
  | 15 => book1594323_253554
  | 16 => book1594323_306827
  | 17 => book1594323_314753
  | 18 => book1594323_405728
  | 19 => book1594323_541942
  | _ => []
private theorem cC4 : ∀ i : Fin 20, gates (cL4 i.val)=true := by decide +kernel

private def cL5 : ℕ → List Gate
  | 0 => book1594323_617193
  | 1 => book1594323_629924
  | 2 => book1594323_937169
  | 3 => book1594323_1025998
  | 4 => book1594323_1086558
  | 5 => book1594323_1103357
  | 6 => book1594323_1161365
  | 7 => book1594323_1181938
  | 8 => book1594323_1184577
  | 9 => book1594323_1188499
  | 10 => book1594323_1229472
  | 11 => book1594323_1269418
  | 12 => book1594323_1274867
  | 13 => book1594323_1411052
  | 14 => book1594323_1471500
  | 15 => book1594323_1516895
  | 16 => book1594323_1522138
  | 17 => book1594323_1592632
  | 18 => book4782969_57311
  | 19 => book4782969_125118
  | _ => []
private theorem cC5 : ∀ i : Fin 20, gates (cL5 i.val)=true := by decide +kernel

private def cL6 : ℕ → List Gate
  | 0 => book4782969_167965
  | 1 => book4782969_245322
  | 2 => book4782969_290717
  | 3 => book4782969_426902
  | 4 => book4782969_608482
  | 5 => book4782969_944609
  | 6 => book4782969_971487
  | 7 => book4782969_1062834
  | 8 => book4782969_1157301
  | 9 => book4782969_1197733
  | 10 => book4782969_1202696
  | 11 => book4782969_1204686
  | 12 => book4782969_1250081
  | 13 => book4782969_1338881
  | 14 => book4782969_1386266
  | 15 => book4782969_1520461
  | 16 => book4782969_1567846
  | 17 => book4782969_1719441
  | 18 => book4782969_1762288
  | 19 => book4782969_1839645
  | _ => []
private theorem cC6 : ∀ i : Fin 20, gates (cL6 i.val)=true := by decide +kernel

private def cL7 : ℕ → List Gate
  | 0 => book4782969_1885040
  | 1 => book4782969_2021225
  | 2 => book4782969_2202805
  | 3 => book4782969_2270373
  | 4 => book4782969_2425103
  | 5 => book4782969_2447239
  | 6 => book4782969_2536109
  | 7 => book4782969_2766275
  | 8 => book4782969_3023717
  | 9 => book4782969_3050817
  | 10 => book4782969_3116427
  | 11 => book4782969_3160862
  | 12 => book4782969_3305967
  | 13 => book4782969_3532383
  | 14 => book4782969_3553441
  | 15 => book4782969_3577778
  | 16 => book4782969_3586246
  | 17 => book4782969_3612644
  | 18 => book4782969_3681016
  | 19 => book4782969_3713963
  | _ => []
private theorem cC7 : ∀ i : Fin 20, gates (cL7 i.val)=true := by decide +kernel

private def cL8 : ℕ → List Gate
  | 0 => book4782969_3895543
  | 1 => book4782969_4251480
  | 2 => book4782969_4360598
  | 3 => book4782969_4698510
  | 4 => book14348907_1677078
  | 5 => book14348907_1866921
  | 6 => book14348907_3082198
  | 7 => book14348907_3236409
  | 8 => book14348907_4625800
  | 9 => book14348907_5076476
  | 10 => book14348907_6614446
  | 11 => book14348907_6823207
  | 12 => book14348907_7744462
  | 13 => book14348907_8382538
  | 14 => book14348907_9978504
  | 15 => book14348907_10652795
  | 16 => book14348907_11288411
  | 17 => book14348907_11424596
  | 18 => book14348907_11865029
  | 19 => book14348907_12418919
  | _ => []
private theorem cC8 : ∀ i : Fin 20, gates (cL8 i.val)=true := by decide +kernel

private def cL9 : ℕ → List Gate
  | 0 => book14348907_12748091
  | 1 => book14348907_12847742
  | 2 => book14348907_12983927
  | 3 => book14348907_13030595
  | 4 => book43046721_664615
  | 5 => book43046721_3274398
  | 6 => book43046721_3355236
  | 7 => book43046721_5129819
  | 8 => book43046721_5915555
  | 9 => book43046721_6657523
  | 10 => book43046721_7982116
  | 11 => book43046721_13102754
  | 12 => book43046721_16346087
  | 13 => book43046721_22850272
  | 14 => book43046721_24216300
  | 15 => book43046721_27315476
  | 16 => book43046721_28390857
  | 17 => book43046721_31040043
  | 18 => book43046721_33963818
  | _ => []
private theorem cC9 : ∀ i : Fin 19, gates (cL9 i.val)=true := by decide +kernel

private theorem cAll {xs : List Gate} (h : Row314JointCheap.Known xs) : gates xs=true := by
  cases h with
  | of243_123 => exact cC0 ⟨0, by decide⟩
  | of729_13 => exact cC0 ⟨1, by decide⟩
  | of729_48 => exact cC0 ⟨2, by decide⟩
  | of729_67 => exact cC0 ⟨3, by decide⟩
  | of729_76 => exact cC0 ⟨4, by decide⟩
  | of729_87 => exact cC0 ⟨5, by decide⟩
  | of729_90 => exact cC0 ⟨6, by decide⟩
  | of729_114 => exact cC0 ⟨7, by decide⟩
  | of729_131 => exact cC0 ⟨8, by decide⟩
  | of729_170 => exact cC0 ⟨9, by decide⟩
  | of729_185 => exact cC0 ⟨10, by decide⟩
  | of729_212 => exact cC0 ⟨11, by decide⟩
  | of729_218 => exact cC0 ⟨12, by decide⟩
  | of729_220 => exact cC0 ⟨13, by decide⟩
  | of729_222 => exact cC0 ⟨14, by decide⟩
  | of729_256 => exact cC0 ⟨15, by decide⟩
  | of729_259 => exact cC0 ⟨16, by decide⟩
  | of729_357 => exact cC0 ⟨17, by decide⟩
  | of729_413 => exact cC0 ⟨18, by decide⟩
  | of729_548 => exact cC0 ⟨19, by decide⟩
  | of729_600 => exact cC1 ⟨0, by decide⟩
  | of729_653 => exact cC1 ⟨1, by decide⟩
  | of729_656 => exact cC1 ⟨2, by decide⟩
  | of729_110 => exact cC1 ⟨3, by decide⟩
  | of6561_3669 => exact cC1 ⟨4, by decide⟩
  | of19683_6061 => exact cC1 ⟨5, by decide⟩
  | of19683_9545 => exact cC1 ⟨6, by decide⟩
  | of19683_11339 => exact cC1 ⟨7, by decide⟩
  | of19683_19383 => exact cC1 ⟨8, by decide⟩
  | of59049_1907 => exact cC1 ⟨9, by decide⟩
  | of59049_11040 => exact cC1 ⟨10, by decide⟩
  | of59049_13283 => exact cC1 ⟨11, by decide⟩
  | of59049_17342 => exact cC1 ⟨12, by decide⟩
  | of59049_28383 => exact cC1 ⟨13, by decide⟩
  | of59049_30996 => exact cC1 ⟨14, by decide⟩
  | of59049_34558 => exact cC1 ⟨15, by decide⟩
  | of59049_35429 => exact cC1 ⟨16, by decide⟩
  | of59049_39862 => exact cC1 ⟨17, by decide⟩
  | of59049_49315 => exact cC1 ⟨18, by decide⟩
  | of59049_49883 => exact cC1 ⟨19, by decide⟩
  | of59049_50163 => exact cC2 ⟨0, by decide⟩
  | of177147_1320 => exact cC2 ⟨1, by decide⟩
  | of177147_26511 => exact cC2 ⟨2, by decide⟩
  | of177147_31299 => exact cC2 ⟨3, by decide⟩
  | of177147_31725 => exact cC2 ⟨4, by decide⟩
  | of177147_36158 => exact cC2 ⟨5, by decide⟩
  | of177147_36368 => exact cC2 ⟨6, by decide⟩
  | of177147_40591 => exact cC2 ⟨7, by decide⟩
  | of177147_45450 => exact cC2 ⟨8, by decide⟩
  | of177147_77120 => exact cC2 ⟨9, by decide⟩
  | of177147_90211 => exact cC2 ⟨10, by decide⟩
  | of177147_90845 => exact cC2 ⟨11, by decide⟩
  | of177147_90950 => exact cC2 ⟨12, by decide⟩
  | of177147_95065 => exact cC2 ⟨13, by decide⟩
  | of177147_95485 => exact cC2 ⟨14, by decide⟩
  | of177147_118716 => exact cC2 ⟨15, by decide⟩
  | of177147_125374 => exact cC2 ⟨16, by decide⟩
  | of177147_139886 => exact cC2 ⟨17, by decide⟩
  | of177147_142709 => exact cC2 ⟨18, by decide⟩
  | of177147_161154 => exact cC2 ⟨19, by decide⟩
  | of531441_12771 => exact cC3 ⟨0, by decide⟩
  | of531441_39815 => exact cC3 ⟨1, by decide⟩
  | of531441_58166 => exact cC3 ⟨2, by decide⟩
  | of531441_60007 => exact cC3 ⟨3, by decide⟩
  | of531441_70251 => exact cC3 ⟨4, by decide⟩
  | of531441_106812 => exact cC3 ⟨5, by decide⟩
  | of531441_132630 => exact cC3 ⟨6, by decide⟩
  | of531441_139064 => exact cC3 ⟨7, by decide⟩
  | of531441_152207 => exact cC3 ⟨8, by decide⟩
  | of531441_194351 => exact cC3 ⟨9, by decide⟩
  | of531441_234304 => exact cC3 ⟨10, by decide⟩
  | of531441_243024 => exact cC3 ⟨11, by decide⟩
  | of531441_247398 => exact cC3 ⟨12, by decide⟩
  | of531441_258515 => exact cC3 ⟨13, by decide⟩
  | of531441_287941 => exact cC3 ⟨14, by decide⟩
  | of531441_288392 => exact cC3 ⟨15, by decide⟩
  | of531441_301344 => exact cC3 ⟨16, by decide⟩
  | of531441_347801 => exact cC3 ⟨17, by decide⟩
  | of531441_372923 => exact cC3 ⟨18, by decide⟩
  | of531441_375931 => exact cC3 ⟨19, by decide⟩
  | of531441_422386 => exact cC4 ⟨0, by decide⟩
  | of531441_469824 => exact cC4 ⟨1, by decide⟩
  | of531441_469972 => exact cC4 ⟨2, by decide⟩
  | of531441_486890 => exact cC4 ⟨3, by decide⟩
  | of531441_508794 => exact cC4 ⟨4, by decide⟩
  | of1594323_58757 => exact cC4 ⟨5, by decide⟩
  | of1594323_69704 => exact cC4 ⟨6, by decide⟩
  | of1594323_125617 => exact cC4 ⟨7, by decide⟩
  | of1594323_136727 => exact cC4 ⟨8, by decide⟩
  | of1594323_180467 => exact cC4 ⟨9, by decide⟩
  | of1594323_190718 => exact cC4 ⟨10, by decide⟩
  | of1594323_216465 => exact cC4 ⟨11, by decide⟩
  | of1594323_229703 => exact cC4 ⟨12, by decide⟩
  | of1594323_240337 => exact cC4 ⟨13, by decide⟩
  | of1594323_251573 => exact cC4 ⟨14, by decide⟩
  | of1594323_253554 => exact cC4 ⟨15, by decide⟩
  | of1594323_306827 => exact cC4 ⟨16, by decide⟩
  | of1594323_314753 => exact cC4 ⟨17, by decide⟩
  | of1594323_405728 => exact cC4 ⟨18, by decide⟩
  | of1594323_541942 => exact cC4 ⟨19, by decide⟩
  | of1594323_617193 => exact cC5 ⟨0, by decide⟩
  | of1594323_629924 => exact cC5 ⟨1, by decide⟩
  | of1594323_937169 => exact cC5 ⟨2, by decide⟩
  | of1594323_1025998 => exact cC5 ⟨3, by decide⟩
  | of1594323_1086558 => exact cC5 ⟨4, by decide⟩
  | of1594323_1103357 => exact cC5 ⟨5, by decide⟩
  | of1594323_1161365 => exact cC5 ⟨6, by decide⟩
  | of1594323_1181938 => exact cC5 ⟨7, by decide⟩
  | of1594323_1184577 => exact cC5 ⟨8, by decide⟩
  | of1594323_1188499 => exact cC5 ⟨9, by decide⟩
  | of1594323_1229472 => exact cC5 ⟨10, by decide⟩
  | of1594323_1269418 => exact cC5 ⟨11, by decide⟩
  | of1594323_1274867 => exact cC5 ⟨12, by decide⟩
  | of1594323_1411052 => exact cC5 ⟨13, by decide⟩
  | of1594323_1471500 => exact cC5 ⟨14, by decide⟩
  | of1594323_1516895 => exact cC5 ⟨15, by decide⟩
  | of1594323_1522138 => exact cC5 ⟨16, by decide⟩
  | of1594323_1592632 => exact cC5 ⟨17, by decide⟩
  | of4782969_57311 => exact cC5 ⟨18, by decide⟩
  | of4782969_125118 => exact cC5 ⟨19, by decide⟩
  | of4782969_167965 => exact cC6 ⟨0, by decide⟩
  | of4782969_245322 => exact cC6 ⟨1, by decide⟩
  | of4782969_290717 => exact cC6 ⟨2, by decide⟩
  | of4782969_426902 => exact cC6 ⟨3, by decide⟩
  | of4782969_608482 => exact cC6 ⟨4, by decide⟩
  | of4782969_944609 => exact cC6 ⟨5, by decide⟩
  | of4782969_971487 => exact cC6 ⟨6, by decide⟩
  | of4782969_1062834 => exact cC6 ⟨7, by decide⟩
  | of4782969_1157301 => exact cC6 ⟨8, by decide⟩
  | of4782969_1197733 => exact cC6 ⟨9, by decide⟩
  | of4782969_1202696 => exact cC6 ⟨10, by decide⟩
  | of4782969_1204686 => exact cC6 ⟨11, by decide⟩
  | of4782969_1250081 => exact cC6 ⟨12, by decide⟩
  | of4782969_1338881 => exact cC6 ⟨13, by decide⟩
  | of4782969_1386266 => exact cC6 ⟨14, by decide⟩
  | of4782969_1520461 => exact cC6 ⟨15, by decide⟩
  | of4782969_1567846 => exact cC6 ⟨16, by decide⟩
  | of4782969_1719441 => exact cC6 ⟨17, by decide⟩
  | of4782969_1762288 => exact cC6 ⟨18, by decide⟩
  | of4782969_1839645 => exact cC6 ⟨19, by decide⟩
  | of4782969_1885040 => exact cC7 ⟨0, by decide⟩
  | of4782969_2021225 => exact cC7 ⟨1, by decide⟩
  | of4782969_2202805 => exact cC7 ⟨2, by decide⟩
  | of4782969_2270373 => exact cC7 ⟨3, by decide⟩
  | of4782969_2425103 => exact cC7 ⟨4, by decide⟩
  | of4782969_2447239 => exact cC7 ⟨5, by decide⟩
  | of4782969_2536109 => exact cC7 ⟨6, by decide⟩
  | of4782969_2766275 => exact cC7 ⟨7, by decide⟩
  | of4782969_3023717 => exact cC7 ⟨8, by decide⟩
  | of4782969_3050817 => exact cC7 ⟨9, by decide⟩
  | of4782969_3116427 => exact cC7 ⟨10, by decide⟩
  | of4782969_3160862 => exact cC7 ⟨11, by decide⟩
  | of4782969_3305967 => exact cC7 ⟨12, by decide⟩
  | of4782969_3532383 => exact cC7 ⟨13, by decide⟩
  | of4782969_3553441 => exact cC7 ⟨14, by decide⟩
  | of4782969_3577778 => exact cC7 ⟨15, by decide⟩
  | of4782969_3586246 => exact cC7 ⟨16, by decide⟩
  | of4782969_3612644 => exact cC7 ⟨17, by decide⟩
  | of4782969_3681016 => exact cC7 ⟨18, by decide⟩
  | of4782969_3713963 => exact cC7 ⟨19, by decide⟩
  | of4782969_3895543 => exact cC8 ⟨0, by decide⟩
  | of4782969_4251480 => exact cC8 ⟨1, by decide⟩
  | of4782969_4360598 => exact cC8 ⟨2, by decide⟩
  | of4782969_4698510 => exact cC8 ⟨3, by decide⟩
  | of14348907_1677078 => exact cC8 ⟨4, by decide⟩
  | of14348907_1866921 => exact cC8 ⟨5, by decide⟩
  | of14348907_3082198 => exact cC8 ⟨6, by decide⟩
  | of14348907_3236409 => exact cC8 ⟨7, by decide⟩
  | of14348907_4625800 => exact cC8 ⟨8, by decide⟩
  | of14348907_5076476 => exact cC8 ⟨9, by decide⟩
  | of14348907_6614446 => exact cC8 ⟨10, by decide⟩
  | of14348907_6823207 => exact cC8 ⟨11, by decide⟩
  | of14348907_7744462 => exact cC8 ⟨12, by decide⟩
  | of14348907_8382538 => exact cC8 ⟨13, by decide⟩
  | of14348907_9978504 => exact cC8 ⟨14, by decide⟩
  | of14348907_10652795 => exact cC8 ⟨15, by decide⟩
  | of14348907_11288411 => exact cC8 ⟨16, by decide⟩
  | of14348907_11424596 => exact cC8 ⟨17, by decide⟩
  | of14348907_11865029 => exact cC8 ⟨18, by decide⟩
  | of14348907_12418919 => exact cC8 ⟨19, by decide⟩
  | of14348907_12748091 => exact cC9 ⟨0, by decide⟩
  | of14348907_12847742 => exact cC9 ⟨1, by decide⟩
  | of14348907_12983927 => exact cC9 ⟨2, by decide⟩
  | of14348907_13030595 => exact cC9 ⟨3, by decide⟩
  | of43046721_664615 => exact cC9 ⟨4, by decide⟩
  | of43046721_3274398 => exact cC9 ⟨5, by decide⟩
  | of43046721_3355236 => exact cC9 ⟨6, by decide⟩
  | of43046721_5129819 => exact cC9 ⟨7, by decide⟩
  | of43046721_5915555 => exact cC9 ⟨8, by decide⟩
  | of43046721_6657523 => exact cC9 ⟨9, by decide⟩
  | of43046721_7982116 => exact cC9 ⟨10, by decide⟩
  | of43046721_13102754 => exact cC9 ⟨11, by decide⟩
  | of43046721_16346087 => exact cC9 ⟨12, by decide⟩
  | of43046721_22850272 => exact cC9 ⟨13, by decide⟩
  | of43046721_24216300 => exact cC9 ⟨14, by decide⟩
  | of43046721_27315476 => exact cC9 ⟨15, by decide⟩
  | of43046721_28390857 => exact cC9 ⟨16, by decide⟩
  | of43046721_31040043 => exact cC9 ⟨17, by decide⟩
  | of43046721_33963818 => exact cC9 ⟨18, by decide⟩
end

section
open Row314JointInterior

private def iL0 : ℕ → List Row314FootInterior.Receipt
  | 0 => b4608_1202
  | 1 => b4608_2738
  | 2 => b13824_178
  | 3 => b13824_10930
  | 4 => b13824_12466
  | 5 => b13824_11442
  | 6 => b13824_12978
  | 7 => b13824_4274
  | 8 => b13824_8882
  | 9 => b41472_18610
  | 10 => b41472_9394
  | 11 => b41472_23218
  | _ => []
private theorem iC0 : ∀ i : Fin 12, receipts (iL0 i.val)=true := by decide +kernel

private def iL1 : ℕ → List Row314FootInterior.Receipt
  | 0 => b41472_37042
  | 1 => b41472_1714
  | 2 => b41472_15538
  | 3 => b41472_17074
  | 4 => b41472_7858
  | 5 => b41472_21682
  | 6 => b41472_35506
  | 7 => b41472_28338
  | 8 => b41472_16050
  | 9 => b41472_29874
  | 10 => b41472_6834
  | 11 => b41472_3762
  | _ => []
private theorem iC1 : ∀ i : Fin 12, receipts (iL1 i.val)=true := by decide +kernel

private def iL2 : ℕ → List Row314FootInterior.Receipt
  | 0 => b41472_17586
  | 1 => b41472_22194
  | 2 => b41472_13490
  | 3 => b41472_41138
  | 4 => b124416_46258
  | 5 => b124416_73906
  | 6 => b124416_115378
  | 7 => b124416_6322
  | 8 => b124416_89266
  | 9 => b124416_20146
  | 10 => b124416_103090
  | 11 => b124416_33970
  | _ => []
private theorem iC2 : ∀ i : Fin 12, receipts (iL2 i.val)=true := by decide +kernel

private def iL3 : ℕ → List Row314FootInterior.Receipt
  | 0 => b124416_44722
  | 1 => b124416_86194
  | 2 => b124416_113842
  | 3 => b124416_42162
  | 4 => b124416_60594
  | 5 => b124416_32946
  | 6 => b124416_9906
  | 7 => b124416_51378
  | 8 => b124416_23730
  | 9 => b124416_65202
  | 10 => b124416_106674
  | 11 => b124416_37554
  | _ => []
private theorem iC3 : ∀ i : Fin 12, receipts (iL3 i.val)=true := by decide +kernel

private def iL4 : ℕ → List Row314FootInterior.Receipt
  | 0 => b124416_79026
  | 1 => b124416_20658
  | 2 => b124416_103602
  | 3 => b124416_75954
  | 4 => b124416_31410
  | 5 => b124416_114354
  | 6 => b124416_8370
  | 7 => b124416_49842
  | 8 => b124416_77490
  | 9 => b124416_27314
  | 10 => b41472_100
  | 11 => b41472_9316
  | _ => []
private theorem iC4 : ∀ i : Fin 12, receipts (iL4 i.val)=true := by decide +kernel

private def iL5 : ℕ → List Row314FootInterior.Receipt
  | 0 => b41472_23140
  | 1 => b41472_2404
  | 2 => b41472_30052
  | 3 => b41472_34660
  | 4 => b41472_19684
  | 5 => b41472_33508
  | 6 => b41472_10468
  | 7 => b41472_31204
  | 8 => b41472_12772
  | 9 => b41472_26596
  | 10 => b41472_40420
  | _ => []
private theorem iC5 : ∀ i : Fin 11, receipts (iL5 i.val)=true := by decide +kernel

private theorem iAll {xs : List Row314FootInterior.Receipt} (h : Row314JointInterior.PathData xs) : receipts xs=true := by
  cases h with
  | b4608_1202Path => exact iC0 ⟨0, by decide⟩
  | b4608_2738Path => exact iC0 ⟨1, by decide⟩
  | b13824_178Path => exact iC0 ⟨2, by decide⟩
  | b13824_10930Path => exact iC0 ⟨3, by decide⟩
  | b13824_12466Path => exact iC0 ⟨4, by decide⟩
  | b13824_11442Path => exact iC0 ⟨5, by decide⟩
  | b13824_12978Path => exact iC0 ⟨6, by decide⟩
  | b13824_4274Path => exact iC0 ⟨7, by decide⟩
  | b13824_8882Path => exact iC0 ⟨8, by decide⟩
  | b41472_18610Path => exact iC0 ⟨9, by decide⟩
  | b41472_9394Path => exact iC0 ⟨10, by decide⟩
  | b41472_23218Path => exact iC0 ⟨11, by decide⟩
  | b41472_37042Path => exact iC1 ⟨0, by decide⟩
  | b41472_1714Path => exact iC1 ⟨1, by decide⟩
  | b41472_15538Path => exact iC1 ⟨2, by decide⟩
  | b41472_17074Path => exact iC1 ⟨3, by decide⟩
  | b41472_7858Path => exact iC1 ⟨4, by decide⟩
  | b41472_21682Path => exact iC1 ⟨5, by decide⟩
  | b41472_35506Path => exact iC1 ⟨6, by decide⟩
  | b41472_28338Path => exact iC1 ⟨7, by decide⟩
  | b41472_16050Path => exact iC1 ⟨8, by decide⟩
  | b41472_29874Path => exact iC1 ⟨9, by decide⟩
  | b41472_6834Path => exact iC1 ⟨10, by decide⟩
  | b41472_3762Path => exact iC1 ⟨11, by decide⟩
  | b41472_17586Path => exact iC2 ⟨0, by decide⟩
  | b41472_22194Path => exact iC2 ⟨1, by decide⟩
  | b41472_13490Path => exact iC2 ⟨2, by decide⟩
  | b41472_41138Path => exact iC2 ⟨3, by decide⟩
  | b124416_46258Path => exact iC2 ⟨4, by decide⟩
  | b124416_73906Path => exact iC2 ⟨5, by decide⟩
  | b124416_115378Path => exact iC2 ⟨6, by decide⟩
  | b124416_6322Path => exact iC2 ⟨7, by decide⟩
  | b124416_89266Path => exact iC2 ⟨8, by decide⟩
  | b124416_20146Path => exact iC2 ⟨9, by decide⟩
  | b124416_103090Path => exact iC2 ⟨10, by decide⟩
  | b124416_33970Path => exact iC2 ⟨11, by decide⟩
  | b124416_44722Path => exact iC3 ⟨0, by decide⟩
  | b124416_86194Path => exact iC3 ⟨1, by decide⟩
  | b124416_113842Path => exact iC3 ⟨2, by decide⟩
  | b124416_42162Path => exact iC3 ⟨3, by decide⟩
  | b124416_60594Path => exact iC3 ⟨4, by decide⟩
  | b124416_32946Path => exact iC3 ⟨5, by decide⟩
  | b124416_9906Path => exact iC3 ⟨6, by decide⟩
  | b124416_51378Path => exact iC3 ⟨7, by decide⟩
  | b124416_23730Path => exact iC3 ⟨8, by decide⟩
  | b124416_65202Path => exact iC3 ⟨9, by decide⟩
  | b124416_106674Path => exact iC3 ⟨10, by decide⟩
  | b124416_37554Path => exact iC3 ⟨11, by decide⟩
  | b124416_79026Path => exact iC4 ⟨0, by decide⟩
  | b124416_20658Path => exact iC4 ⟨1, by decide⟩
  | b124416_103602Path => exact iC4 ⟨2, by decide⟩
  | b124416_75954Path => exact iC4 ⟨3, by decide⟩
  | b124416_31410Path => exact iC4 ⟨4, by decide⟩
  | b124416_114354Path => exact iC4 ⟨5, by decide⟩
  | b124416_8370Path => exact iC4 ⟨6, by decide⟩
  | b124416_49842Path => exact iC4 ⟨7, by decide⟩
  | b124416_77490Path => exact iC4 ⟨8, by decide⟩
  | b124416_27314Path => exact iC4 ⟨9, by decide⟩
  | b41472_100Path => exact iC4 ⟨10, by decide⟩
  | b41472_9316Path => exact iC4 ⟨11, by decide⟩
  | b41472_23140Path => exact iC5 ⟨0, by decide⟩
  | b41472_2404Path => exact iC5 ⟨1, by decide⟩
  | b41472_30052Path => exact iC5 ⟨2, by decide⟩
  | b41472_34660Path => exact iC5 ⟨3, by decide⟩
  | b41472_19684Path => exact iC5 ⟨4, by decide⟩
  | b41472_33508Path => exact iC5 ⟨5, by decide⟩
  | b41472_10468Path => exact iC5 ⟨6, by decide⟩
  | b41472_31204Path => exact iC5 ⟨7, by decide⟩
  | b41472_12772Path => exact iC5 ⟨8, by decide⟩
  | b41472_26596Path => exact iC5 ⟨9, by decide⟩
  | b41472_40420Path => exact iC5 ⟨10, by decide⟩
end

private theorem not_foot {x : ℕ} (hx : member x screen) : ¬Foot x := by
  rintro ⟨gs,known,g,mem,hit⟩
  exact excludes screen (List.all_eq_true.mp (fAll known) g mem) hx hit

private theorem not_low {x : ℕ} (hx : member x screen) : ¬Row314LocalizedFootprints.LowDonors x := by
  intro donor
  rcases Row314LocalizedFootprints.lowDonors_subset donor with cheap | interior
  · obtain ⟨gs,known,g,mem,hit⟩ := cheap
    exact excludes screen (List.all_eq_true.mp (cAll known) g mem) hx hit
  · obtain ⟨rs,known,g,mem,hit⟩ := interior
    exact excludes screen (List.all_eq_true.mp (iAll known) g mem) hx hit

private theorem cover_all : sourceRays.all (fun p => covers p.1 p.2 screen)=true := by decide +kernel

private theorem image_gaps : sourceRays.all (fun p =>
    separated 290098 497664 p.1 p.2)=true := by decide +kernel

private theorem legacy_gaps : sourceRays.all (fun p =>
    decide (p=(34933063474,36691771392)) || separated 36658 82944 p.1 p.2)=true := by decide +kernel

private theorem gap_ne {p : ℕ × ℕ} {a d : ℕ}
    (g : separated a d p.1 p.2=true) (k v : ℕ) :
    p.1+p.2*k ≠ a+d*v := by
  intro eq
  have hm : (p.1+p.2*k)%p.2=p.1%p.2 := by simp
  have hd : (p.1+p.2*k)%d=a%d := by rw [eq]; simp
  have hk : p.1%Nat.gcd p.2 d ≠ a%Nat.gcd p.2 d := of_decide_eq_true g
  have hk' : (p.1%p.2)%Nat.gcd p.2 d ≠ a%Nat.gcd p.2 d := by
    rwa [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left p.2 d)]
  exact hull_apart hk' hm hd

private theorem outside_image {p : ℕ × ℕ} (hp : p∈sourceRays) (k v : ℕ) :
    p.1+p.2*k ≠ 82+288*(1007+1728*v) := by
  intro eq
  exact gap_ne (p:=p) (a:=290098) (d:=497664) (List.all_eq_true.mp image_gaps p hp) k v (by omega)

private theorem legacy_not_foot {p : ℕ × ℕ} (mem : p∈sourceRays) (k v : ℕ)
    (eq : p.1+p.2*k = 82+288*(127+288*v)) :
    ¬Foot (82+288*(226+512*v)) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp legacy_gaps p mem) with same | sep
  · have id : p=(34933063474,36691771392) := of_decide_eq_true same
    subst p
    have vi : v=421164+442368*k := by simp only [Prod.fst,Prod.snd] at eq; omega
    have member := covers_at k screen (a:=62103223954) (d:=65229815808) (by decide +kernel)
    rw [show 82+288*(226+512*v)=62103223954+65229815808*k by omega]
    exact not_foot member
  · exact False.elim (gap_ne (p:=p) (a:=36658) (d:=82944) sep k v (by omega))

/-- Every listed companion-five source fails the original Keep predicate. -/
theorem source_not_keep {p : ℕ × ℕ} (mem : p∈Row314RunFive16Origins.sourceRays)
    (k : ℕ) : ¬Row314TwoFamilyIndependentPointed.Keep (p.1+p.2*k) := by
  have h := covers_at k screen (List.all_eq_true.mp cover_all p mem)
  intro kept
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp kept with floor | middle
  · rcases floor with low | legacy | image
    · exact not_low h low
    · obtain ⟨v,eq,ft⟩ := legacy
      exact legacy_not_foot mem k v eq ft
    · obtain ⟨v,eq,_⟩ := image
      exact outside_image mem k v eq
  · rcases middle with foot | image
    · exact not_foot h foot
    · obtain ⟨v,eq,_⟩ := image
      exact outside_image mem k v eq

#print axioms source_not_keep
end CollatzConjecture.Row314RunFive16Keep
