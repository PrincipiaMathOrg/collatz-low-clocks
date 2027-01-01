import Collatz.Community.Ledger.Row314Shared54Grants25B00
import Collatz.Community.Ledger.Row314Shared54Grants25B01
import Collatz.Community.Ledger.Row314Shared54Grants25B02
import Collatz.Community.Ledger.Row314Shared54Grants25B03
import Collatz.Community.Ledger.Row314Shared54Grants25B04
import Collatz.Community.Ledger.Row314Shared54Grants25B05
import Collatz.Community.Ledger.Row314Shared54Grants25B06
import Collatz.Community.Ledger.Row314Shared54Grants25B07
import Collatz.Community.Ledger.Row314Shared54Grants25B08
import Collatz.Community.Ledger.Row314Shared54Grants25B09
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_25_729 : Span 25 729 := trits (r:=25) (m:=729) grant4423 grant4424 grant4425

theorem part_268_6561 : Span 268 6561 := trits (r:=268) (m:=6561) grant4402 grant4403 grant4404

theorem part_2455_19683 : Span 2455 19683 := trits (r:=2455) (m:=19683) grant4406 grant4407 grant4405

theorem part_2455_6561 : Span 2455 6561 := trits (r:=2455) (m:=6561) part_2455_19683 grant4408 grant5735

theorem part_4642_19683 : Span 4642 19683 := trits (r:=4642) (m:=19683) grant4417 grant4415 grant4416

theorem part_11203_19683 : Span 11203 19683 := trits (r:=11203) (m:=19683) grant4410 grant4411 grant4409

theorem part_17764_19683 : Span 17764 19683 := trits (r:=17764) (m:=19683) grant4414 grant4412 grant4413

theorem part_4642_6561 : Span 4642 6561 := trits (r:=4642) (m:=6561) part_4642_19683 part_11203_19683 part_17764_19683

theorem part_268_2187 : Span 268 2187 := trits (r:=268) (m:=2187) part_268_6561 part_2455_6561 part_4642_6561

theorem part_1726_6561 : Span 1726 6561 := trits (r:=1726) (m:=6561) grant4395 grant4396 grant4397

theorem part_3913_6561 : Span 3913 6561 := trits (r:=3913) (m:=6561) grant4399 grant4400 grant4398

theorem part_1726_2187 : Span 1726 2187 := trits (r:=1726) (m:=2187) part_1726_6561 part_3913_6561 grant4401

theorem part_268_729 : Span 268 729 := trits (r:=268) (m:=729) part_268_2187 grant4394 part_1726_2187

theorem part_1240_2187 : Span 1240 2187 := trits (r:=1240) (m:=2187) grant4419 grant4420 grant4421

theorem part_511_729 : Span 511 729 := trits (r:=511) (m:=729) grant4418 part_1240_2187 grant4422

theorem part_25_243 : Span 25 243 := trits (r:=25) (m:=243) part_25_729 part_268_729 part_511_729

theorem part_106_19683 : Span 106 19683 := trits (r:=106) (m:=19683) grant4448 grant4446 grant4447

theorem part_106_6561 : Span 106 6561 := trits (r:=106) (m:=6561) part_106_19683 grant4449 grant4450

theorem part_2293_6561 : Span 2293 6561 := trits (r:=2293) (m:=6561) grant4452 grant4453 grant4451

theorem part_106_2187 : Span 106 2187 := trits (r:=106) (m:=2187) part_106_6561 part_2293_6561 grant4445

theorem part_835_6561 : Span 835 6561 := trits (r:=835) (m:=6561) grant5832 grant4426 grant4427

theorem part_835_2187 : Span 835 2187 := trits (r:=835) (m:=2187) part_835_6561 grant4428 grant4429

theorem part_1564_19683 : Span 1564 19683 := trits (r:=1564) (m:=19683) grant4434 grant4435 grant4433

theorem part_8125_19683 : Span 8125 19683 := trits (r:=8125) (m:=19683) grant4438 grant4436 grant4437

theorem part_14686_19683 : Span 14686 19683 := trits (r:=14686) (m:=19683) grant4439 grant4440 grant4441

theorem part_1564_6561 : Span 1564 6561 := trits (r:=1564) (m:=6561) part_1564_19683 part_8125_19683 part_14686_19683

theorem part_3751_6561 : Span 3751 6561 := trits (r:=3751) (m:=6561) grant4443 grant4444 grant4442

theorem part_5938_6561 : Span 5938 6561 := trits (r:=5938) (m:=6561) grant4430 grant4431 grant4432

theorem part_1564_2187 : Span 1564 2187 := trits (r:=1564) (m:=2187) part_1564_6561 part_3751_6561 part_5938_6561

theorem part_106_729 : Span 106 729 := trits (r:=106) (m:=729) part_106_2187 part_835_2187 part_1564_2187

theorem part_349_19683 : Span 349 19683 := trits (r:=349) (m:=19683) grant4456 grant4454 grant4455

theorem part_349_6561 : Span 349 6561 := trits (r:=349) (m:=6561) part_349_19683 grant4457 grant4458

theorem part_349_2187 : Span 349 2187 := trits (r:=349) (m:=2187) part_349_6561 grant4459 grant4460

theorem part_349_729 : Span 349 729 := trits (r:=349) (m:=729) part_349_2187 grant5477 grant4461

theorem part_592_6561 : Span 592 6561 := trits (r:=592) (m:=6561) grant4473 grant4471 grant4472

theorem part_592_2187 : Span 592 2187 := trits (r:=592) (m:=2187) part_592_6561 grant4474 grant4470

theorem part_5695_6561 : Span 5695 6561 := trits (r:=5695) (m:=6561) grant4476 grant4477 grant4478

theorem part_1321_2187 : Span 1321 2187 := trits (r:=1321) (m:=2187) grant4479 grant4475 part_5695_6561

theorem part_2050_6561 : Span 2050 6561 := trits (r:=2050) (m:=6561) grant4464 grant4463 grant5866

theorem part_10798_19683 : Span 10798 19683 := trits (r:=10798) (m:=19683) grant4466 grant4467 grant4468

theorem part_4237_6561 : Span 4237 6561 := trits (r:=4237) (m:=6561) grant4465 part_10798_19683 grant4469

theorem part_2050_2187 : Span 2050 2187 := trits (r:=2050) (m:=2187) part_2050_6561 part_4237_6561 grant4462

theorem part_592_729 : Span 592 729 := trits (r:=592) (m:=729) part_592_2187 part_1321_2187 part_2050_2187

theorem part_106_243 : Span 106 243 := trits (r:=106) (m:=243) part_106_729 part_349_729 part_592_729

theorem part_10393_19683 : Span 10393 19683 := trits (r:=10393) (m:=19683) grant4485 grant4483 grant4484

theorem part_3832_6561 : Span 3832 6561 := trits (r:=3832) (m:=6561) grant4482 part_10393_19683 grant4481

theorem part_1645_2187 : Span 1645 2187 := trits (r:=1645) (m:=2187) grant5604 part_3832_6561 grant4486

theorem part_187_729 : Span 187 729 := trits (r:=187) (m:=729) grant4480 grant5461 part_1645_2187

theorem part_187_243 : Span 187 243 := trits (r:=187) (m:=243) part_187_729 grant4487 grant5398

theorem part_25_81 : Span 25 81 := trits (r:=25) (m:=81) part_25_243 part_106_243 part_187_243

theorem part_2968_19683 : Span 2968 19683 := trits (r:=2968) (m:=19683) grant5440 grant5428 grant5430

theorem part_9529_19683 : Span 9529 19683 := trits (r:=9529) (m:=19683) grant5441 grant5916 grant5920

theorem part_2968_6561 : Span 2968 6561 := trits (r:=2968) (m:=6561) part_2968_19683 part_9529_19683 grant5868

theorem part_781_2187 : Span 781 2187 := trits (r:=781) (m:=2187) grant5633 part_2968_6561 grant5715

theorem part_1510_6561 : Span 1510 6561 := trits (r:=1510) (m:=6561) grant4524 grant4522 grant4523

theorem part_1510_2187 : Span 1510 2187 := trits (r:=1510) (m:=2187) part_1510_6561 grant5636 grant4521

theorem part_52_729 : Span 52 729 := trits (r:=52) (m:=729) grant5465 part_781_2187 part_1510_2187

theorem part_4669_6561 : Span 4669 6561 := trits (r:=4669) (m:=6561) grant4530 grant4531 grant4529

theorem part_295_2187 : Span 295 2187 := trits (r:=295) (m:=2187) grant4527 grant4528 part_4669_6561

theorem part_1024_19683 : Span 1024 19683 := trits (r:=1024) (m:=19683) grant4535 grant4536 grant4537

theorem part_1024_6561 : Span 1024 6561 := trits (r:=1024) (m:=6561) part_1024_19683 grant4538 grant4539

theorem part_5398_6561 : Span 5398 6561 := trits (r:=5398) (m:=6561) grant4532 grant4533 grant4534

theorem part_1024_2187 : Span 1024 2187 := trits (r:=1024) (m:=2187) part_1024_6561 grant4540 part_5398_6561

theorem part_1753_2187 : Span 1753 2187 := trits (r:=1753) (m:=2187) grant4525 grant5628 grant4526

theorem part_295_729 : Span 295 729 := trits (r:=295) (m:=729) part_295_2187 part_1024_2187 part_1753_2187

theorem part_538_6561 : Span 538 6561 := trits (r:=538) (m:=6561) grant4551 grant4552 grant4550

theorem part_15847_19683 : Span 15847 19683 := trits (r:=15847) (m:=19683) grant4555 grant4556 grant4554

theorem part_2725_6561 : Span 2725 6561 := trits (r:=2725) (m:=6561) grant4557 grant4553 part_15847_19683

theorem part_538_2187 : Span 538 2187 := trits (r:=538) (m:=2187) part_538_6561 part_2725_6561 grant4549

theorem part_1996_19683 : Span 1996 19683 := trits (r:=1996) (m:=19683) grant4546 grant4544 grant4545

theorem part_1996_6561 : Span 1996 6561 := trits (r:=1996) (m:=6561) part_1996_19683 grant4547 grant4543

theorem part_1996_2187 : Span 1996 2187 := trits (r:=1996) (m:=2187) part_1996_6561 grant4548 grant4542

theorem part_538_729 : Span 538 729 := trits (r:=538) (m:=729) part_538_2187 grant4541 part_1996_2187

theorem part_52_243 : Span 52 243 := trits (r:=52) (m:=243) part_52_729 part_295_729 part_538_729

theorem part_133_2187 : Span 133 2187 := trits (r:=133) (m:=2187) grant4574 grant4575 grant4573

theorem part_3049_19683 : Span 3049 19683 := trits (r:=3049) (m:=19683) grant4580 grant4581 grant4582

theorem part_9610_19683 : Span 9610 19683 := trits (r:=9610) (m:=19683) grant4578 grant4576 grant4577

theorem part_3049_6561 : Span 3049 6561 := trits (r:=3049) (m:=6561) part_3049_19683 part_9610_19683 grant4579

theorem part_5236_6561 : Span 5236 6561 := trits (r:=5236) (m:=6561) grant4583 grant4584 grant4585

theorem part_862_2187 : Span 862 2187 := trits (r:=862) (m:=2187) grant4586 part_3049_6561 part_5236_6561

theorem part_133_729 : Span 133 729 := trits (r:=133) (m:=729) part_133_2187 part_862_2187 grant4572

theorem part_376_6561 : Span 376 6561 := trits (r:=376) (m:=6561) grant4611 grant4612 grant4610

theorem part_376_2187 : Span 376 2187 := trits (r:=376) (m:=2187) part_376_6561 grant4608 grant4609

theorem part_1105_6561 : Span 1105 6561 := trits (r:=1105) (m:=6561) grant4588 grant4589 grant4590

theorem part_3292_6561 : Span 3292 6561 := trits (r:=3292) (m:=6561) grant4592 grant4593 grant4591

theorem part_1105_2187 : Span 1105 2187 := trits (r:=1105) (m:=2187) part_1105_6561 part_3292_6561 grant4587

theorem part_1834_19683 : Span 1834 19683 := trits (r:=1834) (m:=19683) grant4605 grant4606 grant4604

theorem part_1834_6561 : Span 1834 6561 := trits (r:=1834) (m:=6561) part_1834_19683 grant4607 grant4603

theorem part_17143_19683 : Span 17143 19683 := trits (r:=17143) (m:=19683) grant4597 grant4595 grant4596

theorem part_4021_6561 : Span 4021 6561 := trits (r:=4021) (m:=6561) grant5747 grant4594 part_17143_19683

theorem part_12769_19683 : Span 12769 19683 := trits (r:=12769) (m:=19683) grant4602 grant4600 grant4601

theorem part_6208_6561 : Span 6208 6561 := trits (r:=6208) (m:=6561) grant4599 part_12769_19683 grant4598

theorem part_1834_2187 : Span 1834 2187 := trits (r:=1834) (m:=2187) part_1834_6561 part_4021_6561 part_6208_6561

theorem part_376_729 : Span 376 729 := trits (r:=376) (m:=729) part_376_2187 part_1105_2187 part_1834_2187

theorem part_619_19683 : Span 619 19683 := trits (r:=619) (m:=19683) grant4565 grant4563 grant4564

theorem part_619_6561 : Span 619 6561 := trits (r:=619) (m:=6561) part_619_19683 grant4566 grant4562

theorem part_4993_6561 : Span 4993 6561 := trits (r:=4993) (m:=6561) grant4560 grant4561 grant4559

theorem part_619_2187 : Span 619 2187 := trits (r:=619) (m:=2187) part_619_6561 grant4567 part_4993_6561

theorem part_7909_19683 : Span 7909 19683 := trits (r:=7909) (m:=19683) grant6000 grant6001 grant5926

theorem part_14470_19683 : Span 14470 19683 := trits (r:=14470) (m:=19683) grant5923 grant5927 grant5915

theorem part_1348_6561 : Span 1348 6561 := trits (r:=1348) (m:=6561) grant5999 part_7909_19683 part_14470_19683

theorem part_5722_6561 : Span 5722 6561 := trits (r:=5722) (m:=6561) grant4571 grant4569 grant4570

theorem part_1348_2187 : Span 1348 2187 := trits (r:=1348) (m:=2187) part_1348_6561 grant4568 part_5722_6561

theorem part_619_729 : Span 619 729 := trits (r:=619) (m:=729) part_619_2187 part_1348_2187 grant4558

theorem part_133_243 : Span 133 243 := trits (r:=133) (m:=243) part_133_729 part_376_729 part_619_729

theorem part_214_729 : Span 214 729 := trits (r:=214) (m:=729) grant4488 grant4489 grant4490

theorem part_2644_6561 : Span 2644 6561 := trits (r:=2644) (m:=6561) grant4494 grant4495 grant4496

theorem part_457_2187 : Span 457 2187 := trits (r:=457) (m:=2187) grant4498 part_2644_6561 grant4497

theorem part_1186_2187 : Span 1186 2187 := trits (r:=1186) (m:=2187) grant4499 grant4500 grant4501

theorem part_4102_6561 : Span 4102 6561 := trits (r:=4102) (m:=6561) grant4491 grant5819 grant4492

theorem part_1915_2187 : Span 1915 2187 := trits (r:=1915) (m:=2187) grant4493 part_4102_6561 grant5679

theorem part_457_729 : Span 457 729 := trits (r:=457) (m:=729) part_457_2187 part_1186_2187 part_1915_2187

theorem part_7261_19683 : Span 7261 19683 := trits (r:=7261) (m:=19683) grant4516 grant4514 grant4515

theorem part_700_6561 : Span 700 6561 := trits (r:=700) (m:=6561) grant4513 part_7261_19683 grant4512

theorem part_5074_6561 : Span 5074 6561 := trits (r:=5074) (m:=6561) grant4518 grant4519 grant4520

theorem part_700_2187 : Span 700 2187 := trits (r:=700) (m:=2187) part_700_6561 grant4517 part_5074_6561

theorem part_1429_6561 : Span 1429 6561 := trits (r:=1429) (m:=6561) grant4510 grant4508 grant4509

theorem part_3616_6561 : Span 3616 6561 := trits (r:=3616) (m:=6561) grant4503 grant4504 grant4502

theorem part_5803_6561 : Span 5803 6561 := trits (r:=5803) (m:=6561) grant4507 grant4505 grant4506

theorem part_1429_2187 : Span 1429 2187 := trits (r:=1429) (m:=2187) part_1429_6561 part_3616_6561 part_5803_6561

theorem part_700_729 : Span 700 729 := trits (r:=700) (m:=729) part_700_2187 part_1429_2187 grant4511

theorem part_214_243 : Span 214 243 := trits (r:=214) (m:=243) part_214_729 part_457_729 part_700_729

theorem part_52_81 : Span 52 81 := trits (r:=52) (m:=81) part_52_243 part_133_243 part_214_243

theorem part_2509_6561 : Span 2509 6561 := trits (r:=2509) (m:=6561) grant4289 grant4287 grant4288

theorem part_322_2187 : Span 322 2187 := trits (r:=322) (m:=2187) grant4286 part_2509_6561 grant4290

theorem part_1780_2187 : Span 1780 2187 := trits (r:=1780) (m:=2187) grant4283 grant4284 grant4285

theorem part_322_729 : Span 322 729 := trits (r:=322) (m:=729) part_322_2187 grant4291 part_1780_2187

theorem part_565_2187 : Span 565 2187 := trits (r:=565) (m:=2187) grant5716 grant4305 grant4304

theorem part_3481_19683 : Span 3481 19683 := trits (r:=3481) (m:=19683) grant4295 grant4293 grant4294

theorem part_3481_6561 : Span 3481 6561 := trits (r:=3481) (m:=6561) part_3481_19683 grant4296 grant4297

theorem part_1294_2187 : Span 1294 2187 := trits (r:=1294) (m:=2187) grant4292 part_3481_6561 grant4298

theorem part_2023_6561 : Span 2023 6561 := trits (r:=2023) (m:=6561) grant4300 grant4301 grant4302

theorem part_2023_2187 : Span 2023 2187 := trits (r:=2023) (m:=2187) part_2023_6561 grant4303 grant4299

theorem part_565_729 : Span 565 729 := trits (r:=565) (m:=729) part_565_2187 part_1294_2187 part_2023_2187

theorem part_79_243 : Span 79 243 := trits (r:=79) (m:=243) grant4306 part_322_729 part_565_729

theorem part_13282_19683 : Span 13282 19683 := trits (r:=13282) (m:=19683) grant4318 grant4319 grant4320

theorem part_160_6561 : Span 160 6561 := trits (r:=160) (m:=6561) grant5787 grant4321 part_13282_19683

theorem part_17656_19683 : Span 17656 19683 := trits (r:=17656) (m:=19683) grant4313 grant4314 grant4315

theorem part_4534_6561 : Span 4534 6561 := trits (r:=4534) (m:=6561) grant4316 grant4317 part_17656_19683

theorem part_160_2187 : Span 160 2187 := trits (r:=160) (m:=2187) part_160_6561 grant4322 part_4534_6561

theorem part_889_6561 : Span 889 6561 := trits (r:=889) (m:=6561) grant4328 grant5814 grant4327

theorem part_3076_6561 : Span 3076 6561 := trits (r:=3076) (m:=6561) grant4324 grant4325 grant4323

theorem part_889_2187 : Span 889 2187 := trits (r:=889) (m:=2187) part_889_6561 part_3076_6561 grant4326

theorem part_10366_19683 : Span 10366 19683 := trits (r:=10366) (m:=19683) grant4310 grant4308 grant4309

theorem part_3805_6561 : Span 3805 6561 := trits (r:=3805) (m:=6561) grant4312 part_10366_19683 grant4311

theorem part_1618_2187 : Span 1618 2187 := trits (r:=1618) (m:=2187) grant4307 part_3805_6561 grant5699

theorem part_160_729 : Span 160 729 := trits (r:=160) (m:=729) part_160_2187 part_889_2187 part_1618_2187

theorem part_403_6561 : Span 403 6561 := trits (r:=403) (m:=6561) grant4359 grant4360 grant4361

theorem part_2590_19683 : Span 2590 19683 := trits (r:=2590) (m:=19683) grant4350 grant4351 grant4349

theorem part_2590_6561 : Span 2590 6561 := trits (r:=2590) (m:=6561) part_2590_19683 grant4348 grant5871

theorem part_11338_19683 : Span 11338 19683 := trits (r:=11338) (m:=19683) grant4354 grant4355 grant4353

theorem part_17899_19683 : Span 17899 19683 := trits (r:=17899) (m:=19683) grant4358 grant4356 grant4357

theorem part_4777_6561 : Span 4777 6561 := trits (r:=4777) (m:=6561) grant4352 part_11338_19683 part_17899_19683

theorem part_403_2187 : Span 403 2187 := trits (r:=403) (m:=2187) part_403_6561 part_2590_6561 part_4777_6561

theorem part_7693_19683 : Span 7693 19683 := trits (r:=7693) (m:=19683) grant4335 grant4336 grant4334

theorem part_1132_6561 : Span 1132 6561 := trits (r:=1132) (m:=6561) grant4338 part_7693_19683 grant4337

theorem part_18628_19683 : Span 18628 19683 := trits (r:=18628) (m:=19683) grant4332 grant4330 grant4331

theorem part_5506_6561 : Span 5506 6561 := trits (r:=5506) (m:=6561) grant4333 grant4329 part_18628_19683

theorem part_1132_2187 : Span 1132 2187 := trits (r:=1132) (m:=2187) part_1132_6561 grant4339 part_5506_6561

theorem part_14983_19683 : Span 14983 19683 := trits (r:=14983) (m:=19683) grant4346 grant4347 grant4345

theorem part_1861_6561 : Span 1861 6561 := trits (r:=1861) (m:=6561) grant4343 grant4344 part_14983_19683

theorem part_4048_6561 : Span 4048 6561 := trits (r:=4048) (m:=6561) grant5791 grant4340 grant4341

theorem part_1861_2187 : Span 1861 2187 := trits (r:=1861) (m:=2187) part_1861_6561 part_4048_6561 grant4342

theorem part_403_729 : Span 403 729 := trits (r:=403) (m:=729) part_403_2187 part_1132_2187 part_1861_2187

theorem part_160_243 : Span 160 243 := trits (r:=160) (m:=243) part_160_729 part_403_729 grant4362

theorem part_3157_6561 : Span 3157 6561 := trits (r:=3157) (m:=6561) grant4383 grant4384 grant4382

theorem part_970_2187 : Span 970 2187 := trits (r:=970) (m:=2187) grant4385 part_3157_6561 grant5547

theorem part_241_729 : Span 241 729 := trits (r:=241) (m:=729) grant4387 part_970_2187 grant4386

theorem part_4129_6561 : Span 4129 6561 := trits (r:=4129) (m:=6561) grant5824 grant4393 grant4392

theorem part_1942_2187 : Span 1942 2187 := trits (r:=1942) (m:=2187) grant4391 part_4129_6561 grant4390

theorem part_484_729 : Span 484 729 := trits (r:=484) (m:=729) grant4388 grant4389 part_1942_2187

theorem part_727_19683 : Span 727 19683 := trits (r:=727) (m:=19683) grant4366 grant4364 grant4365

theorem part_727_6561 : Span 727 6561 := trits (r:=727) (m:=6561) part_727_19683 grant4367 grant5823

theorem part_16036_19683 : Span 16036 19683 := trits (r:=16036) (m:=19683) grant4368 grant4369 grant4370

theorem part_2914_6561 : Span 2914 6561 := trits (r:=2914) (m:=6561) grant4371 grant4372 part_16036_19683

theorem part_5101_19683 : Span 5101 19683 := trits (r:=5101) (m:=19683) grant4380 grant4381 grant4379

theorem part_11662_19683 : Span 11662 19683 := trits (r:=11662) (m:=19683) grant4373 grant4374 grant4375

theorem part_18223_19683 : Span 18223 19683 := trits (r:=18223) (m:=19683) grant4377 grant4378 grant4376

theorem part_5101_6561 : Span 5101 6561 := trits (r:=5101) (m:=6561) part_5101_19683 part_11662_19683 part_18223_19683

theorem part_727_2187 : Span 727 2187 := trits (r:=727) (m:=2187) part_727_6561 part_2914_6561 part_5101_6561

theorem part_727_729 : Span 727 729 := trits (r:=727) (m:=729) part_727_2187 grant5475 grant4363

theorem part_241_243 : Span 241 243 := trits (r:=241) (m:=243) part_241_729 part_484_729 part_727_729

theorem part_79_81 : Span 79 81 := trits (r:=79) (m:=81) part_79_243 part_160_243 part_241_243

theorem part_25_27 : Span 25 27 := trits (r:=25) (m:=27) part_25_81 part_52_81 part_79_81

end CollatzConjecture.Row314Shared54Coupons
