import Collatz.Community.Ledger.Row314Shared54Grants21B00
import Collatz.Community.Ledger.Row314Shared54Grants21B01
import Collatz.Community.Ledger.Row314Shared54Grants21B02
import Collatz.Community.Ledger.Row314Shared54Grants21B03
import Collatz.Community.Ledger.Row314Shared54Grants21B04
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_4395_6561 : Span 4395 6561 := trits (r:=4395) (m:=6561) grant3427 grant3425 grant3426

theorem part_21_2187 : Span 21 2187 := trits (r:=21) (m:=2187) grant3423 grant3424 part_4395_6561

theorem part_21_729 : Span 21 729 := trits (r:=21) (m:=729) part_21_2187 grant5463 grant3422

theorem part_264_2187 : Span 264 2187 := trits (r:=264) (m:=2187) grant5565 grant3429 grant3428

theorem part_264_729 : Span 264 729 := trits (r:=264) (m:=729) part_264_2187 grant5521 grant5498

theorem part_21_243 : Span 21 243 := trits (r:=21) (m:=243) part_21_729 part_264_729 grant3430

theorem part_345_6561 : Span 345 6561 := trits (r:=345) (m:=6561) grant3443 grant3441 grant3442

theorem part_345_2187 : Span 345 2187 := trits (r:=345) (m:=2187) part_345_6561 grant3444 grant3440

theorem part_345_729 : Span 345 729 := trits (r:=345) (m:=729) part_345_2187 grant3445 grant5515

theorem part_2046_6561 : Span 2046 6561 := trits (r:=2046) (m:=6561) grant3436 grant3437 grant3435

theorem part_6420_6561 : Span 6420 6561 := trits (r:=6420) (m:=6561) grant3433 grant3434 grant3432

theorem part_2046_2187 : Span 2046 2187 := trits (r:=2046) (m:=2187) part_2046_6561 grant5553 part_6420_6561

theorem part_588_729 : Span 588 729 := trits (r:=588) (m:=729) grant3438 grant3431 part_2046_2187

theorem part_102_243 : Span 102 243 := trits (r:=102) (m:=243) grant3439 part_345_729 part_588_729

theorem part_1641_6561 : Span 1641 6561 := trits (r:=1641) (m:=6561) grant3404 grant3402 grant3403

theorem part_6015_6561 : Span 6015 6561 := trits (r:=6015) (m:=6561) grant3401 grant3399 grant3400

theorem part_1641_2187 : Span 1641 2187 := trits (r:=1641) (m:=2187) part_1641_6561 grant3398 part_6015_6561

theorem part_183_729 : Span 183 729 := trits (r:=183) (m:=729) grant3405 grant3406 part_1641_2187

theorem part_426_19683 : Span 426 19683 := trits (r:=426) (m:=19683) grant3418 grant3416 grant3417

theorem part_6987_19683 : Span 6987 19683 := trits (r:=6987) (m:=19683) grant3413 grant3414 grant3412

theorem part_426_6561 : Span 426 6561 := trits (r:=426) (m:=6561) part_426_19683 part_6987_19683 grant3415

theorem part_426_2187 : Span 426 2187 := trits (r:=426) (m:=2187) part_426_6561 grant3419 grant3420

theorem part_1155_6561 : Span 1155 6561 := trits (r:=1155) (m:=6561) grant3408 grant3409 grant3410

theorem part_1155_2187 : Span 1155 2187 := trits (r:=1155) (m:=2187) part_1155_6561 grant5573 grant3407

theorem part_426_729 : Span 426 729 := trits (r:=426) (m:=729) part_426_2187 part_1155_2187 grant3411

theorem part_183_243 : Span 183 243 := trits (r:=183) (m:=243) part_183_729 part_426_729 grant3421

theorem part_21_81 : Span 21 81 := trits (r:=21) (m:=81) part_21_243 part_102_243 part_183_243

theorem part_7581_19683 : Span 7581 19683 := trits (r:=7581) (m:=19683) grant3499 grant3500 grant3501

theorem part_1020_6561 : Span 1020 6561 := trits (r:=1020) (m:=6561) grant3503 part_7581_19683 grant3502

theorem part_1020_2187 : Span 1020 2187 := trits (r:=1020) (m:=2187) part_1020_6561 grant5661 grant5624

theorem part_17058_19683 : Span 17058 19683 := trits (r:=17058) (m:=19683) grant3496 grant3494 grant3495

theorem part_3936_6561 : Span 3936 6561 := trits (r:=3936) (m:=6561) grant3497 grant3493 part_17058_19683

theorem part_1749_2187 : Span 1749 2187 := trits (r:=1749) (m:=2187) grant3492 part_3936_6561 grant5603

theorem part_291_729 : Span 291 729 := trits (r:=291) (m:=729) grant3498 part_1020_2187 part_1749_2187

theorem part_534_2187 : Span 534 2187 := trits (r:=534) (m:=2187) grant3483 grant3484 grant3485

theorem part_4179_6561 : Span 4179 6561 := trits (r:=4179) (m:=6561) grant3489 grant3487 grant3488

theorem part_1992_2187 : Span 1992 2187 := trits (r:=1992) (m:=2187) grant3490 part_4179_6561 grant5701

theorem part_534_729 : Span 534 729 := trits (r:=534) (m:=729) part_534_2187 grant3486 part_1992_2187

theorem part_48_243 : Span 48 243 := trits (r:=48) (m:=243) grant3491 part_291_729 part_534_729

theorem part_1668_19683 : Span 1668 19683 := trits (r:=1668) (m:=19683) grant3468 grant3466 grant3467

theorem part_1668_6561 : Span 1668 6561 := trits (r:=1668) (m:=6561) part_1668_19683 grant3469 grant3465

theorem part_6042_19683 : Span 6042 19683 := trits (r:=6042) (m:=19683) grant3463 grant3461 grant3462

theorem part_19164_19683 : Span 19164 19683 := trits (r:=19164) (m:=19683) grant3460 grant3458 grant3459

theorem part_6042_6561 : Span 6042 6561 := trits (r:=6042) (m:=6561) part_6042_19683 grant3464 part_19164_19683

theorem part_1668_2187 : Span 1668 2187 := trits (r:=1668) (m:=2187) part_1668_6561 grant3470 part_6042_6561

theorem part_210_729 : Span 210 729 := trits (r:=210) (m:=729) grant3456 grant3457 part_1668_2187

theorem part_21594_59049 : Span 21594 59049 := trits (r:=21594) (m:=59049) grant5274 grant3472 grant3473

theorem part_1911_19683 : Span 1911 19683 := trits (r:=1911) (m:=19683) grant3475 part_21594_59049 grant3474

theorem part_1911_6561 : Span 1911 6561 := trits (r:=1911) (m:=6561) part_1911_19683 grant3476 grant3471

theorem part_6285_6561 : Span 6285 6561 := trits (r:=6285) (m:=6561) grant3478 grant3479 grant3480

theorem part_1911_2187 : Span 1911 2187 := trits (r:=1911) (m:=2187) part_1911_6561 grant3477 part_6285_6561

theorem part_453_729 : Span 453 729 := trits (r:=453) (m:=729) grant3481 grant3482 part_1911_2187

theorem part_5799_6561 : Span 5799 6561 := trits (r:=5799) (m:=6561) grant3451 grant3452 grant3450

theorem part_1425_2187 : Span 1425 2187 := trits (r:=1425) (m:=2187) grant3448 grant3449 part_5799_6561

theorem part_2154_2187 : Span 2154 2187 := trits (r:=2154) (m:=2187) grant3454 grant3455 grant3453

theorem part_696_729 : Span 696 729 := trits (r:=696) (m:=729) grant3447 part_1425_2187 part_2154_2187

theorem part_210_243 : Span 210 243 := trits (r:=210) (m:=243) part_210_729 part_453_729 part_696_729

theorem part_48_81 : Span 48 81 := trits (r:=48) (m:=81) part_48_243 grant3446 part_210_243

theorem part_75_243 : Span 75 243 := trits (r:=75) (m:=243) grant3504 grant5446 grant5452

theorem part_156_2187 : Span 156 2187 := trits (r:=156) (m:=2187) grant3518 grant3517 grant5576

theorem part_3072_6561 : Span 3072 6561 := trits (r:=3072) (m:=6561) grant3520 grant3521 grant3522

theorem part_885_2187 : Span 885 2187 := trits (r:=885) (m:=2187) grant3519 part_3072_6561 grant5660

theorem part_3801_6561 : Span 3801 6561 := trits (r:=3801) (m:=6561) grant3514 grant3512 grant3513

theorem part_1614_2187 : Span 1614 2187 := trits (r:=1614) (m:=2187) grant3516 part_3801_6561 grant3515

theorem part_156_729 : Span 156 729 := trits (r:=156) (m:=729) part_156_2187 part_885_2187 part_1614_2187

theorem part_4044_6561 : Span 4044 6561 := trits (r:=4044) (m:=6561) grant3525 grant3526 grant3524

theorem part_1857_2187 : Span 1857 2187 := trits (r:=1857) (m:=2187) grant5619 part_4044_6561 grant3527

theorem part_399_729 : Span 399 729 := trits (r:=399) (m:=729) grant3528 grant3523 part_1857_2187

theorem part_15951_19683 : Span 15951 19683 := trits (r:=15951) (m:=19683) grant3506 grant3507 grant3508

theorem part_2829_6561 : Span 2829 6561 := trits (r:=2829) (m:=6561) grant3509 grant3510 part_15951_19683

theorem part_642_2187 : Span 642 2187 := trits (r:=642) (m:=2187) grant3511 part_2829_6561 grant5584

theorem part_642_729 : Span 642 729 := trits (r:=642) (m:=729) part_642_2187 grant5529 grant3505

theorem part_156_243 : Span 156 243 := trits (r:=156) (m:=243) part_156_729 part_399_729 part_642_729

theorem part_8985_19683 : Span 8985 19683 := trits (r:=8985) (m:=19683) grant5395 grant5396 grant5397

theorem part_15546_19683 : Span 15546 19683 := trits (r:=15546) (m:=19683) grant5393 grant5391 grant5392

theorem part_2424_6561 : Span 2424 6561 := trits (r:=2424) (m:=6561) grant5394 part_8985_19683 part_15546_19683

theorem part_24294_59049 : Span 24294 59049 := trits (r:=24294) (m:=59049) grant5388 grant5989 grant5988

theorem part_4611_19683 : Span 4611 19683 := trits (r:=4611) (m:=19683) grant5387 part_24294_59049 grant5386

theorem part_4611_6561 : Span 4611 6561 := trits (r:=4611) (m:=6561) part_4611_19683 grant5888 grant5389

theorem part_237_2187 : Span 237 2187 := trits (r:=237) (m:=2187) grant5390 part_2424_6561 part_4611_6561

theorem part_966_6561 : Span 966 6561 := trits (r:=966) (m:=6561) grant5380 grant5901 grant5874

theorem part_3153_6561 : Span 3153 6561 := trits (r:=3153) (m:=6561) grant5381 grant5382 grant5383

theorem part_966_2187 : Span 966 2187 := trits (r:=966) (m:=2187) part_966_6561 part_3153_6561 grant5384

theorem part_1695_6561 : Span 1695 6561 := trits (r:=1695) (m:=6561) grant5277 grant5795 grant5385

theorem part_1695_2187 : Span 1695 2187 := trits (r:=1695) (m:=2187) part_1695_6561 grant5278 grant5722

theorem part_237_729 : Span 237 729 := trits (r:=237) (m:=729) part_237_2187 part_966_2187 part_1695_2187

theorem part_237_243 : Span 237 243 := trits (r:=237) (m:=243) part_237_729 grant5379 grant5459

theorem part_75_81 : Span 75 81 := trits (r:=75) (m:=81) part_75_243 part_156_243 part_237_243

theorem part_21_27 : Span 21 27 := trits (r:=21) (m:=27) part_21_81 part_48_81 part_75_81

end CollatzConjecture.Row314Shared54Coupons
